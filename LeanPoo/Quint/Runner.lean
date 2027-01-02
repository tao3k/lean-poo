import LeanPoo.Quint.Cache
import LeanPoo.Quint.Emit
import LeanPoo.Quint.Loader
import LeanPoo.Verification.ProcessGuard
import Std.Data.HashMap

/-!
  Reusable bounded Apalache server-pool runner and incremental verifier for
  `LeanPoo.Quint`.

  Concrete runtime realization of `LeanPoo.Quint.serverPoolProtocol` and
  `LeanPoo.Functional.ConstructionCache`:
  1. **Zero-server warm fast path**: checks content-addressed receipts before
     acquiring any slot or launching any JVM; 100% cache hits spawn 0 servers.
  2. **Host-bounded exclusive slot leases**: caps concurrent Apalache servers
     per user at `maxHostSlots` (default 4) via atomic OS directory locks under
     `<TMPDIR>/.leanpoo-quint-pool-<user>/slot-<k>.lock`, with automatic stale
     owner-PID detection and verified orphan-JVM reclamation on crash.
  3. **Bracketed `try ... finally` lifecycle**: servers are strictly scoped to
     the verification invocation (`apalache-mc --out-dir=<tmp> server --port=<p>
     --server-type=checker`), killed and reaped (`exec java`), with `<tmp>`
     removed on normal exit, verification failure, or exception (zero
     `_apalache-out/` workspace pollution).
  4. **Parallel multi-port sharding**: distributes cache misses across acquired
     server endpoints via `quint verify --server-endpoint=localhost:<port>`
     using `IO.asTask`.
-/

namespace LeanPoo.Quint

open LeanPoo.Verification

/-! ## 1. Configuration & Result Structures -/

set_option genSizeOf false in
set_option genInjectivity false in
structure RunnerConfig where
  quintBin : String := "quint"
  rootDir : String := "."
  cacheDir : String := ".cache/quint-verify"
  useCache : Bool := true
  workers : Nat := 4
  maxHostSlots : Nat := 4
  basePort : Nat := 18822
  serverReadyTimeoutMs : Nat := 20000
  slotAcquireTimeoutMs : Nat := 60000
  jobTimeoutMs : Nat := 45000
  maxJobRssMb : Nat := 1024
  nodeHeapMb : Nat := 768
  jvmHeapMb : Nat := 1024
  rayonThreads : Nat := 1
  progressEvery : Nat := 25
  deriving Repr

set_option genSizeOf false in
set_option genInjectivity false in
structure JobOutcome where
  label : String
  passed : Bool
  cached : Bool
  timedOut : Bool := false
  oomKilled : Bool := false
  peakRssMb : Nat := 0
  elapsedMs : Nat := 0
  detail : String := ""
  deriving Repr

set_option genSizeOf false in
set_option genInjectivity false in
structure RunnerSummary where
  total : Nat
  cached : Nat
  executed : Nat
  failed : Nat
  timedOut : Nat := 0
  oomKilled : Nat := 0
  peakRssMb : Nat := 0
  outcomes : List JobOutcome
  deriving Repr

/-! ## 2. Dynamic Host Discovery (Zero Hardcoded Paths) -/

private def runCmdOutput (cmd : String) (args : Array String)
    (cwd? : Option System.FilePath := none) : IO IO.Process.Output :=
  IO.Process.output { cmd := cmd, args := args, cwd := cwd? }

/-- Discover `apalache-mc` under `$HOME/.quint/apalache-dist-*/apalache/bin/apalache-mc`
or on `PATH`. Returns `(executablePath, versionTag)`. -/
def discoverApalacheBin : IO (Option (System.FilePath × String)) := do
  if let some home ← IO.getEnv "HOME" then
    let quintDir := System.FilePath.mk home / ".quint"
    if ← quintDir.pathExists then
      let entries ← quintDir.readDir
      let dists := entries.toList
        |>.filter (fun e => e.fileName.startsWith "apalache-dist-")
        |>.mergeSort (fun a b => a.fileName <= b.fileName)
      for d in dists.reverse do
        let bin := d.path / "apalache" / "bin" / "apalache-mc"
        if ← bin.pathExists then
          return some (bin, d.fileName)
  try
    let out ← runCmdOutput "which" #["apalache-mc"]
    if out.exitCode == 0 then
      let p := out.stdout.trimAscii.toString
      if !p.isEmpty then
        return some (System.FilePath.mk p, "path-apalache-mc")
  catch _ => pure ()
  pure none

/-- Probe `quint --version` and discovered Apalache distribution once per run. -/
def probeToolchain (quintBin : String) : IO QuintToolchainIdentity := do
  let qVer ←
    try
      let out ← runCmdOutput quintBin #["--version"]
      if out.exitCode == 0 then pure out.stdout.trimAscii.toString
      else pure "quint-unknown"
    catch _ => pure "quint-unknown"
  let aVer ←
    match ← discoverApalacheBin with
    | some (_, tag) => pure tag
    | none => pure "apalache-bundled"
  pure { quintVersion := qVer, apalacheVersion := aVer }

private def poolLockRoot : IO System.FilePath := do
  let tmpBase := (← IO.getEnv "TMPDIR").getD "/tmp"
  let userRaw := (← IO.getEnv "USER").getD ((← IO.getEnv "LOGNAME").getD "default")
  let userSafe := String.ofList (userRaw.toList.map fun c =>
    if c.isAlphanum || c == '_' || c == '-' then c else '_')
  pure (System.FilePath.mk tmpBase / s!".leanpoo-quint-pool-{userSafe}")

private def pidIsAlive (pid : Nat) : IO Bool := do
  if pid == 0 then return false
  try
    let out ← runCmdOutput "kill" #["-0", toString pid]
    pure (out.exitCode == 0)
  catch _ => pure false

private def isApalacheProcess (pid : Nat) : IO Bool := do
  if pid == 0 then return false
  try
    let out ← runCmdOutput "ps" #["-p", toString pid, "-o", "args="]
    if out.exitCode != 0 then return false
    let cmd := out.stdout.toLower
    pure ((cmd.splitOn "apalache").length > 1)
  catch _ => pure false

private def parseLeasePids (content : String) : (Nat × Nat) :=
  let lines := content.splitOn "\n"
  let ownerPid := (lines[0]?.bind (fun s => s.trimAscii.toString.toNat?)).getD 0
  let serverPid := (lines[1]?.bind (fun s => s.trimAscii.toString.toNat?)).getD 0
  (ownerPid, serverPid)

/-! ## 3. Host-Bounded Exclusive Slot Lease & Scoped Server Lifecycle -/

set_option genSizeOf false in
set_option genInjectivity false in
private structure SlotLease where
  slotIdx : Nat
  port : Nat
  lockDir : System.FilePath
  outDir : System.FilePath
  child : IO.Process.Child { stdin := .null, stdout := .piped, stderr := .piped }

private def tryReclaimStaleLock (poolRoot : System.FilePath) (slotIdx : Nat)
    (lockDir : System.FilePath) : IO Bool := do
  let ownerFile := lockDir / "owner"
  if !(← ownerFile.pathExists) then
    return false
  let content ←
    try IO.FS.readFile ownerFile
    catch _ => return false
  let (ownerPid, fallbackServerPid) := parseLeasePids content
  let serverPidFile := lockDir / "server.pid"
  let serverPid ←
    if ← serverPidFile.pathExists then
      try
        let raw ← IO.FS.readFile serverPidFile
        pure ((raw.trimAscii.toString.toNat?).getD fallbackServerPid)
      catch _ => pure fallbackServerPid
    else
      pure fallbackServerPid
  if ← pidIsAlive ownerPid then
    return false
  -- Owner died (e.g. SIGKILL): safely reap verified orphan Apalache JVM if still running.
  if serverPid != 0 && (← isApalacheProcess serverPid) then
    try
      let _ ← runCmdOutput "kill" #["-TERM", toString serverPid]
      IO.sleep 200
      if ← isApalacheProcess serverPid then
        let _ ← runCmdOutput "kill" #["-KILL", toString serverPid]
    catch _ => pure ()
  if ownerPid != 0 then
    try IO.FS.removeDirAll (poolRoot / s!"out-{slotIdx}-{ownerPid}") catch _ => pure ()
  try
    IO.FS.removeDirAll lockDir
    pure true
  catch _ => pure false

private def tryAcquireSlotLock (poolRoot : System.FilePath) (slotIdx : Nat) :
    IO (Option System.FilePath) := do
  IO.FS.createDirAll poolRoot
  let lockDir := poolRoot / s!"slot-{slotIdx}.lock"
  let tryMkdir : IO Bool := do
    try
      IO.FS.createDir lockDir
      pure true
    catch _ => pure false
  if ← tryMkdir then
    return some lockDir
  if ← tryReclaimStaleLock poolRoot slotIdx lockDir then
    if ← tryMkdir then
      return some lockDir
  pure none

private def releaseLockDir (lockDir : System.FilePath) : IO Unit := do
  try IO.FS.removeDirAll lockDir catch _ => pure ()

private def releaseSlotLease (lease : SlotLease) : IO Unit := do
  try
    lease.child.kill
  catch _ => pure ()
  try
    let _ ← lease.child.wait
  catch _ => pure ()
  try
    IO.FS.removeDirAll lease.outDir
  catch _ => pure ()
  releaseLockDir lease.lockDir

private def waitForServerReady (outFile : System.FilePath) (errFile : System.FilePath)
    (child : IO.Process.Child { stdin := .null, stdout := .piped, stderr := .piped })
    (timeoutMs : Nat) : IO Bool := do
  let stepMs : Nat := 150
  let maxIters := max 1 (timeoutMs / stepMs)
  let rec loop (rem : Nat) : IO Bool := do
    match rem with
    | 0 => pure false
    | k + 1 =>
        let alive ←
          match ← child.tryWait with
          | some _ => pure false
          | none => pure true
        if !alive then
          return false
        let checkFile (p : System.FilePath) : IO Bool := do
          if !(← p.pathExists) then return false
          try
            let s ← IO.FS.readFile p
            pure ((s.splitOn "running on port").length > 1)
          catch _ => pure false
        if (← checkFile outFile) || (← checkFile errFile) then
          return true
        IO.sleep (UInt32.ofNat stepMs)
        loop k
  loop maxIters

private def spawnServerOnSlot (apalacheBin : System.FilePath) (poolRoot : System.FilePath)
    (slotIdx port timeoutMs jvmHeapMb : Nat) (lockDir : System.FilePath) : IO (Option SlotLease) := do
  let ownerPid ← IO.Process.getPID
  let outDir := poolRoot / s!"out-{slotIdx}-{ownerPid}"
  IO.FS.createDirAll outDir
  let outLog := outDir / "server.out"
  let errLog := outDir / "server.err"
  let serverPidFile := lockDir / "server.pid"
  -- Record owner PID before spawning so crash recovery always sees our liveness.
  IO.FS.writeFile (lockDir / "owner") s!"{ownerPid}\n0\n{port}\n"
  -- Launch via sh -c recording `$$` before `exec` (which `apalache-mc` chains via `exec java`)
  -- so `server.pid` holds the exact Apalache JVM PID for crash-safe orphan reclamation.
  let shCmd :=
    s!"echo $$ >\"{serverPidFile}\" && exec \"{apalacheBin}\" \"--out-dir={outDir}\" server --port={port} --server-type=checker >\"{outLog}\" 2>\"{errLog}\""
  let child ← IO.Process.spawn
    { cmd := "sh",
      args := #["-c", shCmd],
      stdin := .null,
      stdout := .piped,
      stderr := .piped,
      env := #[("JAVA_TOOL_OPTIONS", some s!"-Xmx{jvmHeapMb}m")],
      setsid := true }
  let ready ← waitForServerReady outLog errLog child timeoutMs
  if ready then
    pure (some { slotIdx, port, lockDir, outDir, child })
  else
    try child.kill catch _ => pure ()
    try let _ ← child.wait catch _ => pure ()
    try IO.FS.removeDirAll outDir catch _ => pure ()
    releaseLockDir lockDir
    pure none

private def acquireServerPool (cfg : RunnerConfig) (desired : Nat) :
    IO (List SlotLease) := do
  if desired == 0 || cfg.maxHostSlots == 0 then
    return []
  let some (apalacheBin, _) ← discoverApalacheBin | return []
  let poolRoot ← poolLockRoot
  let cap := min desired cfg.maxHostSlots
  let mut acquired : List SlotLease := []
  try
    for slotIdx in List.range cfg.maxHostSlots do
      if acquired.length >= cap then
        break
      if let some lockDir ← tryAcquireSlotLock poolRoot slotIdx then
        let port := cfg.basePort + slotIdx
        match ← spawnServerOnSlot apalacheBin poolRoot slotIdx port cfg.serverReadyTimeoutMs cfg.jvmHeapMb lockDir with
        | some lease => acquired := acquired ++ [lease]
        | none => pure ()
    pure acquired
  catch e =>
    for lease in acquired do
      releaseSlotLease lease
    throw e

private def withServerPool (cfg : RunnerConfig) (desired : Nat)
    (k : List SlotLease → IO α) : IO α := do
  let leases ← acquireServerPool cfg desired
  try
    k leases
  finally
    for lease in leases do
      releaseSlotLease lease

/-- Acquire a single bounded host-pooled Apalache checker server endpoint
(`some "localhost:<port>"`) for the duration of `k`, or `none` if no local
`apalache-mc` distribution is available. Guarantees crash-safe slot lock
cleanup and JVM process-group reclamation in `finally`. -/
def withApalacheEndpoint (cfg : RunnerConfig := {})
    (k : Option String → IO α) : IO α :=
  withServerPool cfg 1 fun leases =>
    match leases.head? with
    | some lease => k (some s!"localhost:{lease.port}")
    | none => k none

/-! ## 4. Atomic Job Execution & Parallel Sharded Runner -/

/-- Soundness guard for red-team negative mutants (`expect = .fail`):
a passing mutant refutation MUST fail due to a genuine invariant violation
(e.g. `[violation]` / `Found an issue`), NEVER due to a parse, typecheck, or
CLI configuration error. -/
def isGenuineQuintViolation (exitCode : UInt32) (stdout stderr : String) : Bool :=
  if exitCode == 0 then false
  else
    let combined := stdout ++ "\n" ++ stderr
    let hasSub (needle : String) : Bool := (combined.splitOn needle).length > 1
    let hasBuildErr :=
      hasSub "error: parsing failed" ||
      hasSub "error: typechecking failed" ||
      hasSub "Error [QNT"
    let hasViolation :=
      hasSub "[violation]" ||
      hasSub "Found an issue" ||
      hasSub "violated"
    !hasBuildErr && hasViolation

/-- Detect when a Quint Rust-evaluator job (`.test` or `.sim`) needs a single
guarded retry on `--backend=typescript` (arbitrary-precision `BigInt`):
- `Error [QNT601]`: Rust fixed-`i64` integer overflow on a valid mathematical `int` spec, or
- wall-clock timeout (`timedOut && !oomKilled`): Rust evaluator hang on specs that
  complete cleanly under the TypeScript BigInt backend.
Never retries on OOM kills, parse/type errors, or genuine invariant violations. -/
def needsBigIntBackendFallback (backend : QuintBackend) (timedOut oomKilled : Bool)
    (exitCode : UInt32) (stdout stderr : String) : Bool :=
  let supportsTs := match backend with | .test | .sim _ => true | _ => false
  if !supportsTs || oomKilled then false
  else if timedOut then true
  else if exitCode == 0 then false
  else
    let combined := stdout ++ "\n" ++ stderr
    (combined.splitOn "Error [QNT601]").length > 1

private def RunnerConfig.guardPolicy (cfg : RunnerConfig) : GuardPolicy where
  timeoutMs := cfg.jobTimeoutMs
  maxRssMb := cfg.maxJobRssMb
  nodeHeapMb := cfg.nodeHeapMb
  jvmHeapMb := cfg.jvmHeapMb
  rayonThreads := cfg.rayonThreads

private def runSingleQuintJob (cfg : RunnerConfig) (endpoint? : Option String)
    (job : QuintCheckJob) (id : QuintCheckIdentity) (cacheKey : String)
    (cacheDir : System.FilePath) : IO JobOutcome := do
  let optMain : Array String :=
    match job.mainModule? with
    | some m => #[s!"--main={m}"]
    | none => #[]
  let optStepAction : Array String :=
    match job.stepAction? with
    | some s => #[s!"--step={s}"]
    | none => #[]
  let optEp : Array String :=
    match endpoint? with
    | some ep => #[s!"--server-endpoint={ep}"]
    | none => #[]
  let optSteps : Array String :=
    match job.maxSteps? with
    | some steps => #[s!"--max-steps={steps}"]
    | none => #[]
  let (effectiveSpecPath, workDir, scratchDir?) ←
    if job.backend.needsApalacheServer then
      let rootAbs ← IO.FS.realPath (System.FilePath.mk cfg.rootDir)
      let sp := System.FilePath.mk job.specPath
      let specAbs := if sp.isAbsolute then sp else rootAbs / sp
      let pid ← IO.Process.getPID
      let sDir := cacheDir / "scratch" / s!"{cacheKey}-{pid}"
      IO.FS.createDirAll sDir
      pure (specAbs.toString, some sDir, some sDir)
    else
      pure (job.specPath, some (System.FilePath.mk cfg.rootDir), none)
  let mkArgs (useTsBackend : Bool) : Array String :=
    let optTs : Array String := if useTsBackend then #["--backend=typescript"] else #[]
    match job.backend with
    | .typecheck =>
        #["typecheck", effectiveSpecPath]
    | .test =>
        #["test"] ++ optTs ++ optMain ++ #[effectiveSpecPath]
    | .sim maxSamples =>
        #["run"] ++ optTs ++ optMain ++ optStepAction ++ #[s!"--invariant={job.invariant}"] ++ optSteps ++
          #[s!"--max-samples={maxSamples}", effectiveSpecPath]
    | .tlc =>
        #["verify", "--backend=tlc"] ++ optEp ++ optMain ++ optStepAction ++
          #[s!"--invariant={job.invariant}", effectiveSpecPath]
    | .apalache =>
        #["verify"] ++ optEp ++ optMain ++ optStepAction ++ #[s!"--invariant={job.invariant}"] ++
          optSteps ++ #[effectiveSpecPath]
  let out ←
    try
      let out0 ← runGuardedProcess cfg.guardPolicy cfg.quintBin (mkArgs false) workDir
      if needsBigIntBackendFallback job.backend out0.timedOut out0.oomKilled
          out0.exitCode out0.stdout out0.stderr then
        let out1 ← runGuardedProcess cfg.guardPolicy cfg.quintBin (mkArgs true) workDir
        pure {
          out1 with
          peakRssMb := max out0.peakRssMb out1.peakRssMb
          elapsedMs := out0.elapsedMs + out1.elapsedMs
        }
      else
        pure out0
    finally
      if let some sDir := scratchDir? then
        try IO.FS.removeDirAll sDir catch _ => pure ()
  if out.timedOut then
    pure {
      label := job.label
      passed := false
      cached := false
      timedOut := true
      peakRssMb := out.peakRssMb
      elapsedMs := out.elapsedMs
      detail := s!"[TIMEOUT-GUARD] exceeded {cfg.jobTimeoutMs}ms (elapsed={out.elapsedMs}ms, peak_rss={out.peakRssMb}MiB, process group reaped)"
    }
  else if out.oomKilled then
    pure {
      label := job.label
      passed := false
      cached := false
      oomKilled := true
      peakRssMb := out.peakRssMb
      elapsedMs := out.elapsedMs
      detail := s!"[OOM-GUARD] aggregate group RSS {out.peakRssMb}MiB exceeded limit {cfg.maxJobRssMb}MiB (elapsed={out.elapsedMs}ms, process group reaped)"
    }
  else
    let ok :=
      match job.expect with
      | .pass => out.exitCode == 0
      | .fail => isGenuineQuintViolation out.exitCode out.stdout out.stderr
    if ok then
      if cfg.useCache then
        writeCacheReceipt cacheDir cacheKey id job.label
      pure {
        label := job.label
        passed := true
        cached := false
        peakRssMb := out.peakRssMb
        elapsedMs := out.elapsedMs
      }
    else
      let detail :=
        if !out.stderr.trimAscii.toString.isEmpty then out.stderr.trimAscii.toString
        else out.stdout.trimAscii.toString
      pure {
        label := job.label
        passed := false
        cached := false
        peakRssMb := out.peakRssMb
        elapsedMs := out.elapsedMs
        detail := detail
      }

/-- Dynamic atomic work-stealing executor across `workerCount` dedicated tasks,
eliminating static shard tail-latency while emitting periodic progress telemetry. -/
private def runWorkStealing (cfg : RunnerConfig) (workerCount : Nat)
    (endpoints : Array (Option String))
    (work : Array (QuintCheckJob × QuintCheckIdentity × String))
    (cacheDir : System.FilePath) (totalJobs cachedCount : Nat) (t0 : Nat) :
    IO (List JobOutcome) := do
  if work.isEmpty then return []
  let wCount := max 1 (min workerCount work.size)
  let nextIdx ← IO.mkRef (0 : Nat)
  -- (doneCount, failCount, maxRssMb)
  let progressRef ← IO.mkRef ((0, 0, 0) : Nat × Nat × Nat)
  let tasks ← (List.range wCount).mapM fun wid =>
    let ep? := endpoints[wid % max 1 endpoints.size]?.getD none
    IO.asTask (prio := .dedicated) do
      let mut res : Array JobOutcome := #[]
      let mut running := true
      while running do
        let idx ← nextIdx.modifyGet fun i => (i, i + 1)
        if h : idx < work.size then
          let (job, id, key) := work[idx]'h
          let o ← runSingleQuintJob cfg ep? job id key cacheDir
          res := res.push o
          let (doneNow, failsNow, peakNow) ← progressRef.modifyGet fun (d, f, p) =>
            let d' := d + 1
            let f' := if o.passed then f else f + 1
            let p' := max p o.peakRssMb
            ((d', f', p'), (d', f', p'))
          if cfg.progressEvery > 0 &&
              (doneNow % cfg.progressEvery == 0 || doneNow == work.size) then
            let elapsedS := ((← IO.monoMsNow) - t0) / 1000
            IO.eprintln s!"[PROGRESS] executed={doneNow}/{work.size} cached={cachedCount} total={totalJobs} failed={failsNow} peak_rss={peakNow}MiB elapsed={elapsedS}s"
            (← IO.getStderr).flush
        else
          running := false
      pure res.toList
  let mut allRes : List JobOutcome := []
  for t in tasks do
    match ← IO.wait t with
    | .ok chunk => allRes := allRes ++ chunk
    | .error err => throw err
  pure allRes

/-- Execute a list of atomic Quint verification jobs with:
1. Content-addressed cache lookup (`LeanPoo.Functional.ConstructionCache` semantics),
2. Zero servers spawned when all jobs hit cache,
3. Guarded POSIX process-group supervision (`jobGuardProtocol`) with wall-clock
   timeout, aggregate RSS watchdog, and `NODE_OPTIONS`/`RAYON_NUM_THREADS`/`JAVA_TOOL_OPTIONS` caps,
4. Dynamic atomic work-stealing across parallel workers / bounded Apalache server pool. -/
def runQuintJobs (cfg : RunnerConfig) (jobs : List QuintCheckJob) : IO RunnerSummary := do
  let t0 ← IO.monoMsNow
  let toolchain ← probeToolchain cfg.quintBin
  let cacheDir :=
    let p := System.FilePath.mk cfg.cacheDir
    if p.isAbsolute then p else System.FilePath.mk cfg.rootDir / p
  let mut cachedOutcomes : Array JobOutcome := #[]
  let mut misses : Array (QuintCheckJob × QuintCheckIdentity × String) := #[]
  let mut hashMemo : Std.HashMap String (String × String) := {}
  for job in jobs do
    let resolvedPath :=
      let sp := System.FilePath.mk job.specPath
      if sp.isAbsolute then sp else System.FilePath.mk cfg.rootDir / sp
    let keyStr := resolvedPath.toString
    let (specHash, importsHash) ←
      match hashMemo[keyStr]? with
      | some pair => pure pair
      | none =>
          let specBody ← IO.FS.readFile resolvedPath
          let sh := hashString128 specBody
          let ih ← collectTransitiveImportHashes resolvedPath
          hashMemo := hashMemo.insert keyStr (sh, ih)
          pure (sh, ih)
    let id : QuintCheckIdentity :=
      { toolchain := toolchain
        specHash := specHash
        importsHash := importsHash
        backend := job.backend
        mainModule? := job.mainModule?
        stepAction? := job.stepAction?
        invariant := job.invariant
        maxSteps? := job.maxSteps?
        expect := job.expect }
    let cacheKey := hashString128 id.canonicalString
    if cfg.useCache && (← hasCacheReceipt cacheDir cacheKey) then
      cachedOutcomes := cachedOutcomes.push { label := job.label, passed := true, cached := true }
    else
      misses := misses.push (job, id, cacheKey)
  if misses.isEmpty then
    return {
      total := jobs.length
      cached := cachedOutcomes.size
      executed := 0
      failed := 0
      outcomes := cachedOutcomes.toList
    }
  let directMisses := misses.filter (fun (j, _, _) => !j.backend.needsApalacheServer)
  let serverMisses := misses.filter (fun (j, _, _) => j.backend.needsApalacheServer)
  let directOutcomes ←
    if directMisses.isEmpty then
      pure []
    else
      runWorkStealing cfg cfg.workers #[none] directMisses cacheDir jobs.length cachedOutcomes.size t0
  let serverOutcomes ←
    if serverMisses.isEmpty then
      pure []
    else
      let desiredWorkers := max 1 (min cfg.workers serverMisses.size)
      withServerPool cfg desiredWorkers fun leases => do
        if leases.isEmpty then
          runWorkStealing cfg 1 #[none] serverMisses cacheDir jobs.length cachedOutcomes.size t0
        else
          let eps := leases.toArray.map fun l => some s!"localhost:{l.port}"
          runWorkStealing cfg leases.length eps serverMisses cacheDir jobs.length cachedOutcomes.size t0
  let missOutcomes := directOutcomes ++ serverOutcomes
  let allOutcomes := cachedOutcomes.toList ++ missOutcomes
  let failedCount := allOutcomes.foldl (fun n o => if o.passed then n else n + 1) 0
  let timedOutCount := allOutcomes.foldl (fun n o => if o.timedOut then n + 1 else n) 0
  let oomCount := allOutcomes.foldl (fun n o => if o.oomKilled then n + 1 else n) 0
  let peakRss := allOutcomes.foldl (fun m o => max m o.peakRssMb) 0
  pure {
    total := jobs.length
    cached := cachedOutcomes.size
    executed := missOutcomes.length
    failed := failedCount
    timedOut := timedOutCount
    oomKilled := oomCount
    peakRssMb := peakRss
    outcomes := allOutcomes
  }

/-! ## 5. Single-Source-of-Truth Job Derivation from `QntArtifact` & Reusable CLI -/

private def positiveCheckJobsFor (relPath : String) (spec : QntSpec) (maxSteps : Nat)
    (includeTlc includeApalache includeTest includeSim : Bool)
    (simSteps simSamples : Nat) (invariant : String) : List QuintCheckJob :=
  match spec.moduleKind with
  | .library =>
      [ { label := s!"[TYPECHECK] {spec.moduleName}"
          specPath := relPath
          backend := .typecheck
          mainModule? := none
          invariant := ""
          maxSteps? := none
          expect := .pass } ]
  | .extension _ =>
      if includeTest && (!spec.runs.isEmpty || !spec.smokeRuns.isEmpty) then
        [ { label := s!"[POS-TEST] {spec.moduleName}"
            specPath := relPath
            backend := .test
            mainModule? := some spec.moduleName
            invariant := invariant
            maxSteps? := none
            expect := .pass } ]
      else
        [ { label := s!"[TYPECHECK] {spec.moduleName}"
            specPath := relPath
            backend := .typecheck
            mainModule? := none
            invariant := ""
            maxSteps? := none
            expect := .pass } ]
  | .stateMachine =>
      let testJobs :=
        if includeTest && (!spec.runs.isEmpty || !spec.smokeRuns.isEmpty) then
          [ { label := s!"[POS-TEST] {spec.moduleName}"
              specPath := relPath
              backend := .test
              mainModule? := some spec.moduleName
              invariant := invariant
              maxSteps? := none
              expect := .pass } ]
        else []
      let simJobs :=
        if includeSim then
          [ { label := s!"[POS-SIM] {spec.moduleName} ({simSamples}x{simSteps})"
              specPath := relPath
              backend := .sim simSamples
              mainModule? := some spec.moduleName
              invariant := invariant
              maxSteps? := some simSteps
              expect := .pass } ]
        else []
      let tlcJobs :=
        if includeTlc then
          [ { label := s!"[POS-TLC] {spec.moduleName}"
              specPath := relPath
              backend := .tlc
              mainModule? := some spec.moduleName
              invariant := invariant
              maxSteps? := none
              expect := .pass } ]
        else []
      let bmcJobs :=
        if includeApalache then
          [ { label := s!"[POS-BMC] {spec.moduleName} (max-steps={maxSteps})"
              specPath := relPath
              backend := .apalache
              mainModule? := some spec.moduleName
              invariant := invariant
              maxSteps? := some maxSteps
              expect := .pass } ]
        else []
      testJobs ++ simJobs ++ tlcJobs ++ bmcJobs

/-- Derive atomic `quint test`, Rust `quint run` simulation, TLC, Apalache BMC,
and zero-`sed` POO mutant jobs directly from a `QntArtifact` (Single Source of
Truth — zero duplicated mutant lists, including any `companionModules`). -/
def QntArtifact.toCheckJobs (a : QntArtifact) (maxSteps : Nat := 10)
    (includeTlc includeApalache includeMutants : Bool := true)
    (includeTest includeSim : Bool := false)
    (simSteps : Nat := 25) (simSamples : Nat := 2000)
    (mutantSimSteps : Nat := 20) (mutantSimSamples : Nat := 500)
    (mutantBackend : QuintBackend := .tlc)
    (invariant : String := "invAll") : List QuintCheckJob :=
  let posJobs :=
    positiveCheckJobsFor a.relPath a.positive maxSteps
      includeTlc includeApalache includeTest includeSim simSteps simSamples invariant
  let compJobs :=
    a.companionModules.flatMap fun c =>
      positiveCheckJobsFor a.relPath c maxSteps
        includeTlc includeApalache includeTest includeSim simSteps simSamples invariant
  let mutJobs :=
    match a.positive.moduleKind with
    | .stateMachine =>
        if includeMutants then
          let mSteps :=
            match mutantBackend with
            | .sim _ => some mutantSimSteps
            | .apalache => some maxSteps
            | _ => none
          let mBackend :=
            match mutantBackend with
            | .sim _ => .sim mutantSimSamples
            | other => other
          let tag :=
            match mBackend with
            | .sim _ => "NEG-SIM"
            | .apalache => "NEG-BMC"
            | _ => "NEG-POO"
          a.mutants.map fun m =>
            { label := s!"[{tag}] {a.positive.moduleName}::{m.moduleName}"
              specPath := a.relPath
              backend := mBackend
              mainModule? := some m.moduleName
              invariant := invariant
              maxSteps? := mSteps
              expect := .fail }
        else []
    | _ => []
  posJobs ++ compJobs ++ mutJobs

/-- Every companion positive module in `a.companionModules` contributes its own
positive check jobs alongside `a.positive`. -/
theorem QntArtifact.toCheckJobs_extension_companions_len (relPath : String)
    (pos comp : QntSpec) (varsP varsC : List String)
    (hPos : pos.moduleKind = .extension varsP)
    (hComp : comp.moduleKind = .extension varsC)
    (hRunsP : pos.runs ≠ []) (hRunsC : comp.runs ≠ []) :
    ({ relPath := relPath, positive := pos, companionModules := [comp] : QntArtifact }.toCheckJobs
      (includeTlc := false) (includeApalache := false) (includeMutants := false)
      (includeTest := true) (includeSim := false)).length = 2 := by
  unfold QntArtifact.toCheckJobs positiveCheckJobsFor
  cases hRp : pos.runs with
  | nil => exact absurd hRp hRunsP
  | cons rP rsP =>
      cases hRc : comp.runs with
      | nil => exact absurd hRc hRunsC
      | cons rC rsC =>
          simp [hPos, hComp, hRc]

set_option genSizeOf false in
set_option genInjectivity false in
/-- Spec entry pairing a `Thunk QntArtifact` (lazy construction!) with its
verification profile (BMC step bound, TLC finiteness flag, Rust simulation
parameters, and target invariant). -/
structure LazyVerifyTarget where
  relPath : String
  moduleName : String
  maxSteps : Nat := 10
  invariant : String := "invAll"
  supportsTlc : Bool := true
  simSteps : Nat := 25
  simSamples : Nat := 2000
  mutantSimSteps : Nat := 20
  mutantSimSamples : Nat := 500
  artifact : Thunk QntArtifact

private def matchesFilter (filter? : Option String) (relPath moduleName : String) : Bool :=
  match filter? with
  | none => true
  | some needle =>
      (relPath.splitOn needle).length > 1 || (moduleName.splitOn needle).length > 1

set_option genSizeOf false in
set_option genInjectivity false in
private structure VerifySelection where
  runTest : Bool := false
  runSim : Bool := false
  runTlc : Bool := false
  runBmc : Bool := false
  runMut : Bool := false

private def buildTargetJobs (tgt : LazyVerifyTarget) (sel : VerifySelection) :
    List QuintCheckJob :=
  let anyExplicit := sel.runTest || sel.runSim || sel.runTlc || sel.runBmc || sel.runMut
  let (incTest, incSim, incTlc, incBmc, incMut) :=
    if !anyExplicit then (false, false, tgt.supportsTlc, true, true)
    else (sel.runTest, sel.runSim, sel.runTlc && tgt.supportsTlc, sel.runBmc, sel.runMut)
  let mutBackend : QuintBackend :=
    if sel.runSim && !sel.runTlc && !sel.runBmc then .sim tgt.mutantSimSamples
    else if !tgt.supportsTlc then
      if sel.runBmc then .apalache else .sim tgt.mutantSimSamples
    else .tlc
  tgt.artifact.get.toCheckJobs
    (maxSteps := tgt.maxSteps)
    (includeTlc := incTlc)
    (includeApalache := incBmc)
    (includeMutants := incMut)
    (includeTest := incTest)
    (includeSim := incSim)
    (simSteps := tgt.simSteps)
    (simSamples := tgt.simSamples)
    (mutantSimSteps := tgt.mutantSimSteps)
    (mutantSimSamples := tgt.mutantSimSamples)
    (mutantBackend := mutBackend)
    (invariant := tgt.invariant)

private def selectionToDiscoveryProfile (sel : VerifySelection) : DiscoveryProfile :=
  let anyExplicit := sel.runTest || sel.runSim || sel.runTlc || sel.runBmc || sel.runMut
  let (incTest, incSim, incTlc, incBmc, incMut) :=
    if !anyExplicit then (true, true, false, false, true)
    else (sel.runTest, sel.runSim, sel.runTlc, sel.runBmc, sel.runMut)
  let mutBackend : QuintBackend :=
    if incSim && !incTlc && !incBmc then .sim 500
    else if incBmc then .apalache
    else if incTlc then .tlc
    else .sim 500
  { includeTest := incTest
    includeSim := incSim
    includeTlc := incTlc
    includeApalache := incBmc
    includeMutants := incMut
    mutantBackend := mutBackend }

private def normalizeTargetRelPath (p : String) : String :=
  if p.startsWith "./" then (p.drop 2).toString else p

/-- Reusable CLI verifier unifying projected Lean POO `LazyVerifyTarget`s and
direct path/directory-loaded `.qnt` files via `LeanPoo.Quint.Loader`.
Flags:
- `--test`: native Rust `quint test` on positive modules with `runs` (0 JVM)
- `--sim`: native Rust `quint run` randomized simulation (0 JVM)
- `--fast`: shorthand for `--test --sim --mutants` (pure Rust evaluator, 0 JVM, parallel + cached)
- `--tlc` / `--apalache` / `--mutants` / `--all`
- `--scan <dir>`: recursively load and verify all `.qnt` files under `<dir>` directly
  by path (deduplicated against projected `targets`, repeatable)
- `--file <relPath>`: directly load and verify one `.qnt` file by path (repeatable)
- `--only <substr>`: atomic filter matching spec path, module name, or mutant name
- `--workers <N>`: parallel workers / bounded Apalache server slots, capped by `maxHostSlots`
- `--no-cache`: bypass content-addressed cache for cold verification
- `--quiet`: print only failures and final summary (recommended for large suites)
- `--cache-dir <dir>` (default `.cache/quint-verify`)
- `--root <dir>` (repository root, default `.`) -/
def runVerifyWithDirsCli (targets : List LazyVerifyTarget)
    (defaultScanDirs : List String) (args : List String) : IO UInt32 := do
  let rec parse (sel : VerifySelection) (filter? : Option String)
      (scanDirs explicitFiles : List String) (quiet : Bool) (cfg : RunnerConfig) :
      List String → IO (VerifySelection × Option String × List String × List String × Bool × RunnerConfig)
    | [] => pure (sel, filter?, scanDirs, explicitFiles, quiet, cfg)
    | "--test" :: rest => parse { sel with runTest := true } filter? scanDirs explicitFiles quiet cfg rest
    | "--sim" :: rest => parse { sel with runSim := true } filter? scanDirs explicitFiles quiet cfg rest
    | "--fast" :: rest =>
        parse { sel with runTest := true, runSim := true, runMut := true }
          filter? scanDirs explicitFiles quiet cfg rest
    | "--tlc" :: rest => parse { sel with runTlc := true } filter? scanDirs explicitFiles quiet cfg rest
    | "--apalache" :: rest => parse { sel with runBmc := true } filter? scanDirs explicitFiles quiet cfg rest
    | "--mutants" :: rest => parse { sel with runMut := true } filter? scanDirs explicitFiles quiet cfg rest
    | "--all" :: rest =>
        parse { runTest := true, runSim := true, runTlc := true, runBmc := true, runMut := true }
          filter? scanDirs explicitFiles quiet cfg rest
    | "--no-cache" :: rest =>
        parse sel filter? scanDirs explicitFiles quiet { cfg with useCache := false } rest
    | "--quiet" :: rest =>
        parse sel filter? scanDirs explicitFiles true cfg rest
    | "--scan" :: v :: rest =>
        parse sel filter? (scanDirs ++ [v]) explicitFiles quiet cfg rest
    | "--file" :: v :: rest =>
        parse sel filter? scanDirs (explicitFiles ++ [v]) quiet cfg rest
    | "--only" :: v :: rest => parse sel (some v) scanDirs explicitFiles quiet cfg rest
    | "--root" :: v :: rest =>
        parse sel filter? scanDirs explicitFiles quiet { cfg with rootDir := v } rest
    | "--cache-dir" :: v :: rest =>
        parse sel filter? scanDirs explicitFiles quiet { cfg with cacheDir := v } rest
    | "--workers" :: v :: rest =>
        let nextCfg := match v.toNat? with | some n => { cfg with workers := max 1 n } | none => cfg
        parse sel filter? scanDirs explicitFiles quiet nextCfg rest
    | "--max-slots" :: v :: rest =>
        let nextCfg := match v.toNat? with | some n => { cfg with maxHostSlots := max 1 n } | none => cfg
        parse sel filter? scanDirs explicitFiles quiet nextCfg rest
    | "--timeout-ms" :: v :: rest =>
        let nextCfg := match v.toNat? with | some n => { cfg with jobTimeoutMs := n } | none => cfg
        parse sel filter? scanDirs explicitFiles quiet nextCfg rest
    | "--max-rss-mb" :: v :: rest =>
        let nextCfg := match v.toNat? with | some n => { cfg with maxJobRssMb := n } | none => cfg
        parse sel filter? scanDirs explicitFiles quiet nextCfg rest
    | "--node-heap-mb" :: v :: rest =>
        let nextCfg := match v.toNat? with | some n => { cfg with nodeHeapMb := max 128 n } | none => cfg
        parse sel filter? scanDirs explicitFiles quiet nextCfg rest
    | "--rayon-threads" :: v :: rest =>
        let nextCfg := match v.toNat? with | some n => { cfg with rayonThreads := max 1 n } | none => cfg
        parse sel filter? scanDirs explicitFiles quiet nextCfg rest
    | other :: _ =>
        throw (IO.userError s!"Unknown verify CLI flag: {other}")
  let (sel, filt, cliScanDirs, explicitFiles, quiet, finalCfg) ← parse {} none [] [] false {} args
  let effectiveScanDirs := if cliScanDirs.isEmpty && explicitFiles.isEmpty then defaultScanDirs else cliScanDirs
  let mut jobs : Array QuintCheckJob := #[]
  let mut projectedPathSet : Std.HashSet String := {}
  for tgt in targets do
    projectedPathSet := projectedPathSet.insert (normalizeTargetRelPath tgt.relPath)
    if explicitFiles.isEmpty && matchesFilter filt tgt.relPath tgt.moduleName then
      for j in buildTargetJobs tgt sel do
        jobs := jobs.push j
  let discProf := selectionToDiscoveryProfile sel
  let mut directPaths : Array String := #[]
  let mut seenDirect : Std.HashSet String := {}
  for f in explicitFiles do
    let nf := normalizeTargetRelPath f
    if !seenDirect.contains nf then
      seenDirect := seenDirect.insert nf
      directPaths := directPaths.push nf
  for dir in effectiveScanDirs do
    let found ← discoverQuintPaths finalCfg.rootDir dir
    for p in found do
      let np := normalizeTargetRelPath p
      if !projectedPathSet.contains np && !seenDirect.contains np then
        seenDirect := seenDirect.insert np
        directPaths := directPaths.push np
  let mut pathMatchedDirect : Array String := #[]
  for p in directPaths do
    if matchesFilter filt p p then
      pathMatchedDirect := pathMatchedDirect.push p
  for p in pathMatchedDirect do
    let analysis ← loadQuintFileResolved finalCfg.rootDir p
    for j in analysis.toCheckJobs discProf do
      jobs := jobs.push j
  if jobs.isEmpty then
    if let some needle := filt then
      -- Fallback: search module/mutant labels across projected targets & direct paths.
      for tgt in targets do
        for j in buildTargetJobs tgt sel do
          if (j.label.splitOn needle).length > 1 then
            jobs := jobs.push j
      for p in directPaths do
        let analysis ← loadQuintFileResolved finalCfg.rootDir p
        for j in analysis.toCheckJobs discProf do
          if (j.label.splitOn needle).length > 1 then
            jobs := jobs.push j
  let jobList := jobs.toList
  if jobList.isEmpty then
    IO.eprintln s!"LEANPOO_QUINT_VERIFY_EMPTY (no matching jobs for filter={filt.getD "<all>"})"
    return 1
  let t0 ← IO.monoMsNow
  let summary ← runQuintJobs finalCfg jobList
  let elapsed := (← IO.monoMsNow) - t0
  for o in summary.outcomes do
    if o.passed then
      if !quiet then
        let tag := if o.cached then "CACHE-HIT" else "PASS"
        IO.println s!"[{tag}] {o.label}"
    else
      IO.eprintln s!"[FAIL] {o.label}"
      if !o.detail.isEmpty then
        IO.eprintln o.detail
  IO.println s!"LEANPOO_QUINT_VERIFY_SUMMARY total={summary.total} cached={summary.cached} executed={summary.executed} failed={summary.failed} timed_out={summary.timedOut} oom_killed={summary.oomKilled} peak_rss_mb={summary.peakRssMb} elapsed_ms={elapsed}"
  pure (if summary.failed == 0 then 0 else 1)

/-- Reusable CLI verifier for projected `LazyVerifyTarget` suites (also supports
`--scan <dir>` and `--file <relPath>` for ad-hoc direct `.qnt` verification). -/
def runVerifyCli (targets : List LazyVerifyTarget) (args : List String) : IO UInt32 :=
  runVerifyWithDirsCli targets [] args

end LeanPoo.Quint
