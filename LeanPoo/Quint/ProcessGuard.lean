import LeanPoo.Quint.Cache

/-!
  Bounded POSIX process-group supervisor and RSS memory watchdog for
  `LeanPoo.Quint` (native Lean 4 counterpart to `tools/process_guard.py` and
  concrete runtime realization of `LeanPoo.Quint.jobGuardProtocol`).

  Guarantees:
  1. Dedicated POSIX session & process group (`setsid := true`, `pgid = child.pid`)
     so every descendant (`quint_evaluator`, `java`, subshells) stays bound to
     one killable process group.
  2. Bounded child resource environment (`NODE_OPTIONS`, `RAYON_NUM_THREADS`,
     `JAVA_TOOL_OPTIONS`) preventing V8/JVM heap blowup and rayon oversubscription.
  3. Concurrent `stdout`/`stderr` pipe drain tasks preventing pipe-buffer deadlock.
  4. Hard wall-clock deadline (`timeoutMs`) and aggregate process-group RSS ceiling
     (`maxRssMb` via `ps -g <pgid> -o rss=`), reaping the entire process group
     with `kill -KILL -<pgid>` on timeout, OOM breach, normal exit, or exception.
-/

namespace LeanPoo.Quint

structure GuardPolicy where
  timeoutMs : Nat := 45000
  maxRssMb : Nat := 1024
  nodeHeapMb : Nat := 768
  jvmHeapMb : Nat := 1024
  rayonThreads : Nat := 1
  deriving Repr

structure GuardedOutput where
  exitCode : UInt32
  stdout : String
  stderr : String
  timedOut : Bool := false
  oomKilled : Bool := false
  peakRssMb : Nat := 0
  elapsedMs : Nat := 0
  deriving Repr

private def runHelperOutput (cmd : String) (args : Array String) : IO IO.Process.Output :=
  IO.Process.output { cmd := cmd, args := args }

/-- Terminate every process in isolated POSIX process group `pgid` (`SIGKILL`). -/
def killProcessGroup (pgid : UInt32) : IO Unit := do
  if pgid == 0 then return
  try
    let _ ← runHelperOutput "kill" #["-KILL", s!"-{pgid}"]
  catch _ => pure ()

/-- Sample aggregate RSS (in KiB) of every process inside the isolated POSIX
process group `pgid` (leader `node` + descendant `quint_evaluator` / `java`). -/
def sampleGroupRssKb (pgid : UInt32) : IO Nat := do
  if pgid == 0 then return 0
  try
    let out ← runHelperOutput "ps" #["-g", toString pgid, "-o", "rss="]
    if out.exitCode != 0 then return 0
    let lines := out.stdout.splitOn "\n"
    pure (lines.foldl (fun acc ln =>
      match ln.trimAscii.toString.toNat? with
      | some kb => acc + kb
      | none => acc) 0)
  catch _ => pure 0

/-- Execute `cmd args` under strict POSIX process-group supervision, wall-clock
timeout, aggregate RSS watchdog, and heap/thread caps. -/
def runGuardedProcess (policy : GuardPolicy) (cmd : String) (args : Array String)
    (cwd? : Option System.FilePath := none)
    (extraEnv : Array (String × Option String) := #[]) : IO GuardedOutput := do
  let envVars : Array (String × Option String) :=
    #[ ("NODE_OPTIONS", some s!"--max-old-space-size={policy.nodeHeapMb}"),
       ("RAYON_NUM_THREADS", some (toString (max 1 policy.rayonThreads))),
       ("JAVA_TOOL_OPTIONS", some s!"-Xmx{policy.jvmHeapMb}m") ] ++ extraEnv
  let t0 ← IO.monoMsNow
  let child ← IO.Process.spawn
    { cmd := cmd
      args := args
      cwd := cwd?
      env := envVars
      stdin := .null
      stdout := .piped
      stderr := .piped
      setsid := true }
  let pgid := child.pid
  let outTask ← IO.asTask (prio := .dedicated) child.stdout.readToEnd
  let errTask ← IO.asTask (prio := .dedicated) child.stderr.readToEnd
  let pollMs : Nat := 100
  let maxRssKb : Nat := policy.maxRssMb * 1024
  let mut exitCode? : Option UInt32 := none
  let mut timedOut := false
  let mut oomKilled := false
  let mut peakRssKb : Nat := 0
  let mut tick : Nat := 0
  try
    while exitCode?.isNone do
      match ← child.tryWait with
      | some code =>
          exitCode? := some code
      | none =>
          let elapsed := (← IO.monoMsNow) - t0
          if policy.timeoutMs > 0 && elapsed >= policy.timeoutMs then
            timedOut := true
            killProcessGroup pgid
            let code ← child.wait
            exitCode? := some code
          else
            if policy.maxRssMb > 0 && tick % 5 == 0 then
              let rssKb ← sampleGroupRssKb pgid
              if rssKb > peakRssKb then
                peakRssKb := rssKb
              if rssKb > maxRssKb then
                oomKilled := true
                killProcessGroup pgid
                let code ← child.wait
                exitCode? := some code
            if exitCode?.isNone then
              tick := tick + 1
              IO.sleep (UInt32.ofNat pollMs)
  finally
    -- Always reap any lingering descendants holding stdout/stderr pipes open.
    killProcessGroup pgid
    if exitCode?.isNone then
      try let _ ← child.wait catch _ => pure ()
  let stdoutStr ←
    match ← IO.wait outTask with
    | .ok s => pure s
    | .error _ => pure ""
  let stderrStr ←
    match ← IO.wait errTask with
    | .ok s => pure s
    | .error _ => pure ""
  let elapsedMs := (← IO.monoMsNow) - t0
  let finalCode :=
    if timedOut then 124
    else if oomKilled then 137
    else exitCode?.getD 1
  pure {
    exitCode := finalCode
    stdout := stdoutStr
    stderr := stderrStr
    timedOut := timedOut
    oomKilled := oomKilled
    peakRssMb := peakRssKb / 1024
    elapsedMs := elapsedMs
  }

end LeanPoo.Quint
