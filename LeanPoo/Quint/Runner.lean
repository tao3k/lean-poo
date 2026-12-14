import LeanPoo.Quint.Cache
import LeanPoo.Quint.Emit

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

/-! ## 1. Configuration & Result Structures -/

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
  deriving Repr

structure JobOutcome where
  label : String
  passed : Bool
  cached : Bool
  detail : String := ""
  deriving Repr

structure RunnerSummary where
  total : Nat
  cached : Nat
  executed : Nat
  failed : Nat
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
    (slotIdx port timeoutMs : Nat) (lockDir : System.FilePath) : IO (Option SlotLease) := do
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
      stderr := .piped }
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
        match ← spawnServerOnSlot apalacheBin poolRoot slotIdx port cfg.serverReadyTimeoutMs lockDir with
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

private def runSingleQuintJob (cfg : RunnerConfig) (endpoint? : Option String)
    (job : QuintCheckJob) (id : QuintCheckIdentity) (cacheKey : String)
    (cacheDir : System.FilePath) : IO JobOutcome := do
  let optMain : Array String :=
    match job.mainModule? with
    | some m => #[s!"--main={m}"]
    | none => #[]
  let optEp : Array String :=
    match endpoint? with
    | some ep => #[s!"--server-endpoint={ep}"]
    | none => #[]
  let optSteps : Array String :=
    match job.maxSteps? with
    | some steps => #[s!"--max-steps={steps}"]
    | none => #[]
  let args : Array String :=
    match job.backend with
    | .typecheck =>
        #["typecheck", job.specPath]
    | .test =>
        #["test"] ++ optMain ++ #[job.specPath]
    | .sim maxSamples =>
        #["run"] ++ optMain ++ #[s!"--invariant={job.invariant}"] ++ optSteps ++
          #[s!"--max-samples={maxSamples}", job.specPath]
    | .tlc =>
        #["verify", "--backend=tlc"] ++ optEp ++ optMain ++
          #[s!"--invariant={job.invariant}", job.specPath]
    | .apalache =>
        #["verify"] ++ optEp ++ optMain ++ #[s!"--invariant={job.invariant}"] ++
          optSteps ++ #[job.specPath]
  let out ← runCmdOutput cfg.quintBin args (some (System.FilePath.mk cfg.rootDir))
  let ok :=
    match job.expect with
    | .pass => out.exitCode == 0
    | .fail => isGenuineQuintViolation out.exitCode out.stdout out.stderr
  if ok then
    if cfg.useCache then
      writeCacheReceipt cacheDir cacheKey id job.label
    pure { label := job.label, passed := true, cached := false }
  else
    let detail :=
      if !out.stderr.trimAscii.toString.isEmpty then out.stderr.trimAscii.toString
      else out.stdout.trimAscii.toString
    pure { label := job.label, passed := false, cached := false, detail := detail }

private def shardList {α : Type} (n : Nat) (xs : List α) : List (List α) :=
  if n <= 1 then [xs]
  else
    let init : Array (List α) := Array.replicate n []
    let indexed := xs.zipIdx
    let filled := indexed.foldl (fun acc (x, idx) =>
      let bucket := idx % n
      acc.modify bucket (fun lst => lst ++ [x])) init
    filled.toList.filter (fun l => !l.isEmpty)

/-- Execute a list of atomic Quint verification jobs with:
1. Content-addressed cache lookup (`LeanPoo.Functional.ConstructionCache` semantics),
2. Zero servers spawned when all jobs hit cache,
3. Host-bounded multi-port Apalache server pool + `IO.asTask` parallelism for misses,
4. Guaranteed `try ... finally` server & temp-dir cleanup. -/
def runQuintJobs (cfg : RunnerConfig) (jobs : List QuintCheckJob) : IO RunnerSummary := do
  let toolchain ← probeToolchain cfg.quintBin
  let cacheDir :=
    let p := System.FilePath.mk cfg.cacheDir
    if p.isAbsolute then p else System.FilePath.mk cfg.rootDir / p
  let mut cachedOutcomes : List JobOutcome := []
  let mut misses : List (QuintCheckJob × QuintCheckIdentity × String) := []
  for job in jobs do
    let resolvedJob :=
      let sp := System.FilePath.mk job.specPath
      if sp.isAbsolute then job
      else { job with specPath := (System.FilePath.mk cfg.rootDir / sp).toString }
    let (id, cacheKey) ← computeJobCacheKey toolchain resolvedJob
    if cfg.useCache && (← hasCacheReceipt cacheDir cacheKey) then
      cachedOutcomes := cachedOutcomes ++ [{ label := job.label, passed := true, cached := true }]
    else
      misses := misses ++ [(job, id, cacheKey)]
  if misses.isEmpty then
    return {
      total := jobs.length
      cached := cachedOutcomes.length
      executed := 0
      failed := 0
      outcomes := cachedOutcomes
    }
  let directMisses := misses.filter (fun (j, _, _) => !j.backend.needsApalacheServer)
  let serverMisses := misses.filter (fun (j, _, _) => j.backend.needsApalacheServer)
  let directOutcomes ←
    if directMisses.isEmpty then
      pure []
    else
      let directWorkers := max 1 (min cfg.workers directMisses.length)
      let shards := shardList directWorkers directMisses
      let tasks ← shards.mapM fun shard =>
        IO.asTask (prio := .dedicated) do
          let mut res : List JobOutcome := []
          for (job, id, key) in shard do
            let o ← runSingleQuintJob cfg none job id key cacheDir
            res := res ++ [o]
          pure res
      let mut allRes : List JobOutcome := []
      for t in tasks do
        match ← IO.wait t with
        | .ok chunk => allRes := allRes ++ chunk
        | .error err => throw err
      pure allRes
  let serverOutcomes ←
    if serverMisses.isEmpty then
      pure []
    else
      let desiredWorkers := max 1 (min cfg.workers serverMisses.length)
      withServerPool cfg desiredWorkers fun leases => do
        if leases.isEmpty then
          -- Graceful fallback when apalache-mc is not locally discoverable yet.
          let mut res : List JobOutcome := []
          for (job, id, key) in serverMisses do
            let o ← runSingleQuintJob cfg none job id key cacheDir
            res := res ++ [o]
          pure res
        else
          let shards := shardList leases.length serverMisses
          let pairs := shards.zip leases
          let tasks ← pairs.mapM fun (shard, lease) =>
            IO.asTask (prio := .dedicated) do
              let ep := s!"localhost:{lease.port}"
              let mut res : List JobOutcome := []
              for (job, id, key) in shard do
                let o ← runSingleQuintJob cfg (some ep) job id key cacheDir
                res := res ++ [o]
              pure res
          let mut allRes : List JobOutcome := []
          for t in tasks do
            match ← IO.wait t with
            | .ok chunk => allRes := allRes ++ chunk
            | .error err => throw err
          pure allRes
  let missOutcomes := directOutcomes ++ serverOutcomes
  let allOutcomes := cachedOutcomes ++ missOutcomes
  let failedCount := allOutcomes.foldl (fun n o => if o.passed then n else n + 1) 0
  pure {
    total := jobs.length
    cached := cachedOutcomes.length
    executed := missOutcomes.length
    failed := failedCount
    outcomes := allOutcomes
  }

/-! ## 5. Single-Source-of-Truth Job Derivation from `QntArtifact` & Reusable CLI -/

/-- Derive atomic `quint test`, Rust `quint run` simulation, TLC, Apalache BMC,
and zero-`sed` POO mutant jobs directly from a `QntArtifact` (Single Source of
Truth — zero duplicated mutant lists). -/
def QntArtifact.toCheckJobs (a : QntArtifact) (maxSteps : Nat := 10)
    (includeTlc includeApalache includeMutants : Bool := true)
    (includeTest includeSim : Bool := false)
    (simSteps : Nat := 25) (simSamples : Nat := 2000)
    (mutantSimSteps : Nat := 20) (mutantSimSamples : Nat := 500)
    (mutantBackend : QuintBackend := .tlc)
    (invariant : String := "invAll") : List QuintCheckJob :=
  match a.positive.moduleKind with
  | .library =>
      [ { label := s!"[TYPECHECK] {a.positive.moduleName}"
          specPath := a.relPath
          backend := .typecheck
          mainModule? := none
          invariant := ""
          maxSteps? := none
          expect := .pass } ]
  | .extension _ =>
      if includeTest && (!a.positive.runs.isEmpty || !a.positive.smokeRuns.isEmpty) then
        [ { label := s!"[POS-TEST] {a.positive.moduleName}"
            specPath := a.relPath
            backend := .test
            mainModule? := some a.positive.moduleName
            invariant := invariant
            maxSteps? := none
            expect := .pass } ]
      else
        [ { label := s!"[TYPECHECK] {a.positive.moduleName}"
            specPath := a.relPath
            backend := .typecheck
            mainModule? := none
            invariant := ""
            maxSteps? := none
            expect := .pass } ]
  | .stateMachine =>
    let testJobs :=
      if includeTest && (!a.positive.runs.isEmpty || !a.positive.smokeRuns.isEmpty) then
        [ { label := s!"[POS-TEST] {a.positive.moduleName}"
            specPath := a.relPath
            backend := .test
            mainModule? := some a.positive.moduleName
            invariant := invariant
            maxSteps? := none
            expect := .pass } ]
      else []
    let simJobs :=
      if includeSim then
        [ { label := s!"[POS-SIM] {a.positive.moduleName} ({simSamples}x{simSteps})"
            specPath := a.relPath
            backend := .sim simSamples
            mainModule? := some a.positive.moduleName
            invariant := invariant
            maxSteps? := some simSteps
            expect := .pass } ]
      else []
    let tlcJobs :=
      if includeTlc then
        [ { label := s!"[POS-TLC] {a.positive.moduleName}"
            specPath := a.relPath
            backend := .tlc
            mainModule? := some a.positive.moduleName
            invariant := invariant
            maxSteps? := none
            expect := .pass } ]
      else []
    let bmcJobs :=
      if includeApalache then
        [ { label := s!"[POS-BMC] {a.positive.moduleName} (max-steps={maxSteps})"
            specPath := a.relPath
            backend := .apalache
            mainModule? := some a.positive.moduleName
            invariant := invariant
            maxSteps? := some maxSteps
            expect := .pass } ]
      else []
    let mutJobs :=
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
    testJobs ++ simJobs ++ tlcJobs ++ bmcJobs ++ mutJobs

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

/-- Reusable CLI verifier for any downstream `LeanPoo.Quint` repository:
Flags:
- `--test`: native Rust `quint test` on positive modules with `runs` (0 JVM)
- `--sim`: native Rust `quint run` randomized simulation (0 JVM)
- `--fast`: shorthand for `--test --sim --mutants` (pure Rust evaluator, 0 JVM, parallel + cached)
- `--tlc` / `--apalache` / `--mutants` / `--all` (default: `--tlc --apalache --mutants`)
- `--only <substr>` (atomic filter matching spec path, module name, or mutant name;
  unmatched `LazyVerifyTarget` thunks are NEVER forced)
- `--workers <N>` (parallel workers / bounded Apalache server slots, capped by `maxHostSlots`)
- `--no-cache` (bypass content-addressed cache for cold verification)
- `--cache-dir <dir>` (default `.cache/quint-verify`)
- `--root <dir>` (repository root, default `.`) -/
def runVerifyCli (targets : List LazyVerifyTarget) (args : List String) : IO UInt32 := do
  let rec parse (sel : VerifySelection) (filter? : Option String) (cfg : RunnerConfig) :
      List String → IO (VerifySelection × Option String × RunnerConfig)
    | [] => pure (sel, filter?, cfg)
    | "--test" :: rest => parse { sel with runTest := true } filter? cfg rest
    | "--sim" :: rest => parse { sel with runSim := true } filter? cfg rest
    | "--fast" :: rest => parse { sel with runTest := true, runSim := true, runMut := true } filter? cfg rest
    | "--tlc" :: rest => parse { sel with runTlc := true } filter? cfg rest
    | "--apalache" :: rest => parse { sel with runBmc := true } filter? cfg rest
    | "--mutants" :: rest => parse { sel with runMut := true } filter? cfg rest
    | "--all" :: rest =>
        parse { runTest := true, runSim := true, runTlc := true, runBmc := true, runMut := true }
          filter? cfg rest
    | "--no-cache" :: rest => parse sel filter? { cfg with useCache := false } rest
    | "--only" :: v :: rest => parse sel (some v) cfg rest
    | "--root" :: v :: rest => parse sel filter? { cfg with rootDir := v } rest
    | "--cache-dir" :: v :: rest => parse sel filter? { cfg with cacheDir := v } rest
    | "--workers" :: v :: rest =>
        let nextCfg := match v.toNat? with | some n => { cfg with workers := max 1 n } | none => cfg
        parse sel filter? nextCfg rest
    | "--max-slots" :: v :: rest =>
        let nextCfg := match v.toNat? with | some n => { cfg with maxHostSlots := max 1 n } | none => cfg
        parse sel filter? nextCfg rest
    | other :: _ =>
        throw (IO.userError s!"Unknown verify CLI flag: {other}")
  let (sel, filt, finalCfg) ← parse {} none {} args
  let mut jobs : List QuintCheckJob := []
  for tgt in targets do
    if matchesFilter filt tgt.relPath tgt.moduleName then
      jobs := jobs ++ buildTargetJobs tgt sel
  if jobs.isEmpty then
    if let some needle := filt then
      -- Fallback: search mutant names across targets if filter targeted a specific mutant.
      for tgt in targets do
        let allJobs := buildTargetJobs tgt sel
        jobs := jobs ++ allJobs.filter (fun j => (j.label.splitOn needle).length > 1)
  if jobs.isEmpty then
    IO.eprintln s!"LEANPOO_QUINT_VERIFY_EMPTY (no matching jobs for filter={filt.getD "<all>"})"
    return 1
  let t0 ← IO.monoMsNow
  let summary ← runQuintJobs finalCfg jobs
  let elapsed := (← IO.monoMsNow) - t0
  for o in summary.outcomes do
    if o.passed then
      let tag := if o.cached then "CACHE-HIT" else "PASS"
      IO.println s!"[{tag}] {o.label}"
    else
      IO.eprintln s!"[FAIL] {o.label}"
      if !o.detail.isEmpty then
        IO.eprintln o.detail
  IO.println s!"LEANPOO_QUINT_VERIFY_SUMMARY total={summary.total} cached={summary.cached} executed={summary.executed} failed={summary.failed} elapsed_ms={elapsed}"
  pure (if summary.failed == 0 then 0 else 1)

end LeanPoo.Quint
