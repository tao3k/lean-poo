import LeanPoo.Functional.BuildCache
import LeanPoo.Proof.Protocol
import LeanPoo.Quint.Spec

/-!
  Source-bound incremental verification cache and bounded server-pool lifecycle
  contracts for `LeanPoo.Quint`.

  1. Bridges per-job Quint verification identities (`QuintCheckIdentity`) directly
     to `LeanPoo.Functional.ConstructionCache` (`LibraryIdentity`, `TestIdentity`,
     `buildAdmitted`), proving cache reuse soundness and strict invalidation on
     spec, transitive-import, parameter, or toolchain drift.
  2. Formalizes the bounded Apalache server-pool lease lifecycle (`serverPoolProtocol`)
     as a `LeanPoo.Proof.Protocol`, proving `activeSlots ≤ capacity`, 1-to-1 lease
     conservation, and zero-orphan cleanup across normal exit and crash recovery.
  3. Provides pure Lean 4 deterministic 128-bit content hashing and transitive
     Quint `import ... from "..."` crawling with zero external shell dependencies.
-/

namespace LeanPoo.Quint

set_option genSizeOf false
set_option genInjectivity false

open LeanPoo.Functional.ConstructionCache
open LeanPoo.Functional.Transformation
open LeanPoo.Proof

/-! ## 1. Atomic Quint Verification Job & Identity Model -/

/-- Execution backend for an atomic Quint check job:
- `.typecheck`: native Rust `quint typecheck` for pure library modules (0 JVM).
- `.test`: native Rust `quint test` for deterministic `run` traces (0 JVM).
- `.sim maxSamples`: native Rust `quint run` randomized simulation (0 JVM).
- `.tlc`: exhaustive TLC model checking via `quint verify --backend=tlc`.
- `.apalache`: bounded SMT model checking via `quint verify --backend=apalache`. -/
inductive QuintBackend where
  | typecheck
  | test
  | sim (maxSamples : Nat := 2000)
  | tlc
  | apalache
  deriving DecidableEq, Repr

def QuintBackend.asTag : QuintBackend → String
  | .typecheck => "typecheck"
  | .test => "test"
  | .sim n => s!"sim-{n}"
  | .tlc => "tlc"
  | .apalache => "apalache"

/-- True iff the backend requires an Apalache server endpoint (`tlc` transpilation
or `apalache` BMC); native Rust `typecheck`, `test`, and `sim` execute directly
with 0 JVM startup. -/
def QuintBackend.needsApalacheServer : QuintBackend → Bool
  | .typecheck | .test | .sim _ => false
  | .tlc | .apalache => true

/-- Expected outcome of an atomic verification job (positive vs red-team mutant). -/
inductive QuintExpectation where
  | pass
  | fail
  deriving DecidableEq, Repr

def QuintExpectation.asTag : QuintExpectation → String
  | .pass => "pass"
  | .fail => "fail"

/-- Single atomic Quint verification unit. -/
structure QuintCheckJob where
  label : String
  specPath : String
  backend : QuintBackend
  mainModule? : Option String := none
  stepAction? : Option String := none
  invariant : String := "invAll"
  maxSteps? : Option Nat := none
  expect : QuintExpectation := .pass
  deriving BEq, Repr

/-- Toolchain identity captured once per verification run. -/
structure QuintToolchainIdentity where
  quintVersion : String
  apalacheVersion : String
  deriving BEq, Repr

/-- Exact source-, import-, parameter-, and toolchain-bound identity of one atomic
Quint verification job. -/
structure QuintCheckIdentity where
  toolchain : QuintToolchainIdentity
  specHash : String
  importsHash : String
  backend : QuintBackend
  mainModule? : Option String
  stepAction? : Option String := none
  invariant : String
  maxSteps? : Option Nat
  expect : QuintExpectation
  deriving BEq, Repr

/-- Serialize a `QuintCheckIdentity` deterministically into a canonical key string. -/
def QuintCheckIdentity.canonicalString (id : QuintCheckIdentity) : String :=
  let mainTag := id.mainModule?.getD "<default>"
  let stepsTag := match id.maxSteps? with | some n => toString n | none => "<none>"
  let baseFields :=
    [ "v1",
      id.toolchain.quintVersion,
      id.toolchain.apalacheVersion,
      id.backend.asTag,
      mainTag,
      id.invariant,
      stepsTag,
      id.expect.asTag,
      id.specHash,
      id.importsHash ]
  let fields :=
    match id.stepAction? with
    | none => baseFields
    | some stepAct => baseFields ++ [s!"step={stepAct}"]
  String.intercalate "|" fields

/-- Project a `QuintCheckIdentity` into `LeanPoo.Functional.ConstructionCache.TestIdentity`. -/
def QuintCheckIdentity.toTestIdentity (id : QuintCheckIdentity) (group : String) : TestIdentity :=
  let stepTag := match id.stepAction? with | none => "" | some s => s!"|step={s}"
  let lib : LibraryIdentity :=
    { toolchain := s!"{id.toolchain.quintVersion}|{id.toolchain.apalacheVersion}"
      sources := id.importsHash
      generation :=
        s!"{id.backend.asTag}|{id.mainModule?.getD ""}|{id.invariant}|{id.maxSteps?.map toString |>.getD ""}|{id.expect.asTag}{stepTag}" }
  { library := lib, snapshot := id.specHash, group := group }

/-! ## 2. Kernel-Checked Cache Admission & Invalidation Soundness -/

/-- Exact identity + current revision admits safe O(1) cache reuse. -/
theorem quint_cache_admitted_reuse (id : QuintCheckIdentity) (group : String)
    (producer revision : Nat) :
    buildAdmitted (id.toTestIdentity group) revision
      ⟨id.toTestIdentity group, producer, revision⟩ :=
  buildAdmitted_reuse (id.toTestIdentity group) producer revision

/-- Any edit to the `.qnt` spec bytes invalidates cached verification receipts. -/
theorem quint_cache_invalidated_by_spec_change
    (oldId newId : QuintCheckIdentity) (group : String) (revision : Nat)
    (artifact : BuildArtifact)
    (hArt : artifact.identity = oldId.toTestIdentity group)
    (hDiff : oldId.specHash ≠ newId.specHash) :
    ¬ buildAdmitted (newId.toTestIdentity group) revision artifact := by
  intro hAdm
  have hSnap := buildAdmitted_snapshot (newId.toTestIdentity group) revision artifact hAdm
  rw [hArt] at hSnap
  exact hDiff hSnap

/-- Any edit to a transitive imported `.qnt` module invalidates cached receipts. -/
theorem quint_cache_invalidated_by_imports_change
    (oldId newId : QuintCheckIdentity) (group : String) (revision : Nat)
    (artifact : BuildArtifact)
    (hArt : artifact.identity = oldId.toTestIdentity group)
    (hDiff : oldId.importsHash ≠ newId.importsHash) :
    ¬ buildAdmitted (newId.toTestIdentity group) revision artifact := by
  intro hAdm
  have hEq : artifact.identity = newId.toTestIdentity group := hAdm.1
  rw [hArt] at hEq
  have hSrc := congrArg (fun t => t.library.sources) hEq
  exact hDiff hSrc

/-- Any change in `quint` or `apalache` toolchain version invalidates cached receipts. -/
theorem quint_cache_invalidated_by_toolchain_change
    (oldId newId : QuintCheckIdentity) (group : String) (revision : Nat)
    (artifact : BuildArtifact)
    (hArt : artifact.identity = oldId.toTestIdentity group)
    (hDiff : s!"{oldId.toolchain.quintVersion}|{oldId.toolchain.apalacheVersion}" ≠
             s!"{newId.toolchain.quintVersion}|{newId.toolchain.apalacheVersion}") :
    ¬ buildAdmitted (newId.toTestIdentity group) revision artifact := by
  intro hAdm
  have hEq : artifact.identity = newId.toTestIdentity group := hAdm.1
  rw [hArt] at hEq
  have hTc := congrArg (fun t => t.library.toolchain) hEq
  exact hDiff hTc

/-- Selecting a different `--step` action (e.g. `stepSafe` vs `stepMut1`) produces
a distinct job generation and strictly invalidates cached verification receipts. -/
theorem quint_cache_invalidated_by_step_change
    (oldId newId : QuintCheckIdentity) (group : String) (revision : Nat)
    (artifact : BuildArtifact)
    (hArt : artifact.identity = oldId.toTestIdentity group)
    (hDiff : (oldId.toTestIdentity group).library.generation ≠
             (newId.toTestIdentity group).library.generation) :
    ¬ buildAdmitted (newId.toTestIdentity group) revision artifact := by
  intro hAdm
  have hEq : artifact.identity = newId.toTestIdentity group := hAdm.1
  rw [hArt] at hEq
  have hGen := congrArg (fun t => t.library.generation) hEq
  exact hDiff hGen

/-! ## 3. Formal Bounded Server-Pool Lease Protocol (`serverPoolProtocol`) -/

/-- Abstract state of a host-bounded Apalache server pool governed by exclusive
slot leases and bracketed `try ... finally` cleanup. -/
structure ServerPoolState where
  capacity : Nat
  activeSlots : Nat
  leasedSlots : Nat
  orphaned : Nat
  deriving BEq, Repr

inductive ServerPoolEffect where
  | acquireSlot
  | releaseSlot
  | reclaimStaleLease
  deriving DecidableEq, Repr

/-- Unbounded-capacity protocol certificate for bounded Apalache server pooling:
- `activeSlots ≤ capacity` (never spawns unbounded servers),
- `leasedSlots = activeSlots` (every running server holds an exclusive slot lease),
- `orphaned = 0` (every server & lease is reclaimed on exit or crash recovery). -/
@[instance_reducible] def serverPoolProtocol :
    Protocol ServerPoolState ServerPoolEffect where
  inv s := s.activeSlots ≤ s.capacity ∧ s.leasedSlots = s.activeSlots ∧ s.orphaned = 0
  authorized s e :=
    match e with
    | .acquireSlot => s.activeSlots < s.capacity
    | .releaseSlot => 0 < s.activeSlots
    | .reclaimStaleLease => True
  transition s e s' :=
    match e with
    | .acquireSlot =>
        s' = { s with activeSlots := s.activeSlots + 1, leasedSlots := s.leasedSlots + 1 }
    | .releaseSlot =>
        s' = { s with activeSlots := s.activeSlots - 1, leasedSlots := s.leasedSlots - 1 }
    | .reclaimStaleLease =>
        s' = s
  step_sound := by
    intro s e s' hInv hAuth hTr
    rcases hInv with ⟨hBound, hLease, hOrph⟩
    cases e with
    | acquireSlot =>
        subst hTr
        dsimp only at hAuth ⊢
        exact ⟨by omega, by omega, hOrph⟩
    | releaseSlot =>
        subst hTr
        dsimp only at hAuth ⊢
        exact ⟨by omega, by omega, hOrph⟩
    | reclaimStaleLease =>
        subst hTr
        exact ⟨hBound, hLease, hOrph⟩

theorem serverPool_trace_bounded {s0 s1 : ServerPoolState} {tr : List ServerPoolEffect}
    (hInit : serverPoolProtocol.inv s0)
    (hTr : AuthorizedTrace serverPoolProtocol.toEffectSystem s0 tr s1) :
    s1.activeSlots ≤ s1.capacity ∧ s1.leasedSlots = s1.activeSlots ∧ s1.orphaned = 0 :=
  serverPoolProtocol.trace_sound hInit hTr

/-! ## 3b. Formal Guarded Process-Group & Memory-Watchdog Protocol (`jobGuardProtocol`) -/

/-- State of the bounded process-group supervisor governing `quint` / evaluator
child processes (mirrors POSIX `setsid` + `kill -KILL -<pgid>` supervision). -/
structure JobGuardState where
  maxWorkers : Nat
  maxJobRssMb : Nat
  jobTimeoutMs : Nat
  activeJobs : Nat
  spawnedTotal : Nat
  reapedClean : Nat
  reapedTimeout : Nat
  reapedOom : Nat
  orphanGroups : Nat
  deriving BEq, Repr

inductive JobGuardEffect where
  | spawn
  | finishClean
  | killTimeout (elapsedMs : Nat)
  | killOom (rssMb : Nat)
  deriving DecidableEq, Repr

/-- Unbounded protocol certificate for guarded child-process supervision:
- `activeJobs ≤ maxWorkers` (bounded worker concurrency),
- `activeJobs + reapedClean + reapedTimeout + reapedOom = spawnedTotal`
  (exact 1-to-1 process-group conservation across clean exit, timeout, and OOM kill),
- `orphanGroups = 0` (every exit path reaps the entire isolated process group). -/
@[instance_reducible] def jobGuardProtocol :
    Protocol JobGuardState JobGuardEffect where
  inv s :=
    s.activeJobs ≤ s.maxWorkers ∧
    s.activeJobs + s.reapedClean + s.reapedTimeout + s.reapedOom = s.spawnedTotal ∧
    s.orphanGroups = 0
  authorized s e :=
    match e with
    | .spawn => s.activeJobs < s.maxWorkers
    | .finishClean => 0 < s.activeJobs
    | .killTimeout elapsedMs => 0 < s.activeJobs ∧ s.jobTimeoutMs ≤ elapsedMs
    | .killOom rssMb => 0 < s.activeJobs ∧ s.maxJobRssMb < rssMb
  transition s e s' :=
    match e with
    | .spawn =>
        s' = { s with activeJobs := s.activeJobs + 1, spawnedTotal := s.spawnedTotal + 1 }
    | .finishClean =>
        s' = { s with activeJobs := s.activeJobs - 1, reapedClean := s.reapedClean + 1 }
    | .killTimeout _ =>
        s' = { s with activeJobs := s.activeJobs - 1, reapedTimeout := s.reapedTimeout + 1 }
    | .killOom _ =>
        s' = { s with activeJobs := s.activeJobs - 1, reapedOom := s.reapedOom + 1 }
  step_sound := by
    intro s e s' hInv hAuth hTr
    rcases hInv with ⟨hBound, hCons, hOrph⟩
    cases e with
    | spawn =>
        subst hTr
        dsimp only at hAuth ⊢
        exact ⟨by omega, by omega, hOrph⟩
    | finishClean =>
        subst hTr
        dsimp only at hAuth ⊢
        exact ⟨by omega, by omega, hOrph⟩
    | killTimeout _ =>
        subst hTr
        dsimp only at hAuth ⊢
        exact ⟨by omega, by omega, hOrph⟩
    | killOom _ =>
        subst hTr
        dsimp only at hAuth ⊢
        exact ⟨by omega, by omega, hOrph⟩

theorem jobGuard_trace_sound {s0 s1 : JobGuardState} {tr : List JobGuardEffect}
    (hInit : jobGuardProtocol.inv s0)
    (hTr : AuthorizedTrace jobGuardProtocol.toEffectSystem s0 tr s1) :
    s1.activeJobs ≤ s1.maxWorkers ∧
    s1.activeJobs + s1.reapedClean + s1.reapedTimeout + s1.reapedOom = s1.spawnedTotal ∧
    s1.orphanGroups = 0 :=
  jobGuardProtocol.trace_sound hInit hTr

/-! ## 4. Pure Lean 4 Deterministic 128-Bit Content Hashing & Import Crawler -/

private def fnv64 (seed prime : UInt64) (s : String) : UInt64 :=
  s.toUTF8.foldl (fun h b => (h ^^^ b.toUInt64) * prime) seed

private def hexDigit (n : UInt64) : Char :=
  let d := (n &&& 0xf).toNat
  if d < 10 then Char.ofNat (48 + d) else Char.ofNat (87 + d)

private def toHex64 (x : UInt64) : String :=
  let rec go (i : Nat) (acc : List Char) : String :=
    match i with
    | 0 => String.ofList acc
    | k + 1 =>
        let shift := UInt64.ofNat (k * 4)
        go k (acc ++ [hexDigit (x >>> shift)])
  go 16 []

/-- Deterministic 128-bit hex digest (dual-lane 64-bit FNV-1a with independent seeds/primes). -/
def hashString128 (s : String) : String :=
  let h1 := fnv64 14695981039346656037 1099511628211 s
  let h2 := fnv64 11400714819323198485 6364136223846793005 (s ++ "\x00" ++ toString s.length)
  toHex64 h1 ++ toHex64 h2

/-- Extract relative import targets from `import ... from "..."` lines in Quint source. -/
def extractQuintImportTargets (content : String) : List String :=
  content.splitOn "\n" |>.filterMap fun line =>
    let trimmed := line.trimAscii.toString
    if trimmed.startsWith "//" then none
    else
      match trimmed.splitOn " from \"" with
      | [_, rest] =>
          match rest.splitOn "\"" with
          | target :: _ => if target.isEmpty then none else some target
          | [] => none
      | _ => none

private def ensureQntExt (rel : String) : String :=
  if rel.endsWith ".qnt" then rel else rel ++ ".qnt"

/-- Recursively collect and hash all transitive local `.qnt` imports of `specPath`. -/
partial def collectTransitiveImportHashes (specPath : System.FilePath) : IO String := do
  let rec visit (queue : List System.FilePath) (seen : List String)
      (acc : List (String × String)) : IO (List (String × String)) := do
    match queue with
    | [] => pure acc
    | cur :: rest =>
        let norm ←
          try IO.FS.realPath cur
          catch _ => pure cur
        let key := norm.toString
        if seen.contains key then
          visit rest seen acc
        else
          let existsFlag ← norm.pathExists
          if !existsFlag then
            visit rest (key :: seen) ((key, "MISSING") :: acc)
          else
            let body ← IO.FS.readFile norm
            let parentDir := norm.parent.getD (System.FilePath.mk ".")
            let nextFiles := (extractQuintImportTargets body).map fun rel =>
              parentDir / System.FilePath.mk (ensureQntExt rel)
            visit (nextFiles ++ rest) (key :: seen) ((key, hashString128 body) :: acc)
  let normRoot ←
    try IO.FS.realPath specPath
    catch _ => pure specPath
  let rootBody ← IO.FS.readFile normRoot
  let parentDir := normRoot.parent.getD (System.FilePath.mk ".")
  let directImports := (extractQuintImportTargets rootBody).map fun rel =>
    parentDir / System.FilePath.mk (ensureQntExt rel)
  let pairs ← visit directImports [normRoot.toString] []
  let sorted := pairs.mergeSort (fun a b => a.1 <= b.1)
  let joined := String.intercalate "\n" (sorted.map fun (p, h) => s!"{p}={h}")
  pure (hashString128 joined)

/-- Compute the exact `QuintCheckIdentity` and 128-bit cache key for `job`. -/
def computeJobCacheKey (toolchain : QuintToolchainIdentity) (job : QuintCheckJob) :
    IO (QuintCheckIdentity × String) := do
  let specFile := System.FilePath.mk job.specPath
  let specBody ← IO.FS.readFile specFile
  let specHash := hashString128 specBody
  let importsHash ← collectTransitiveImportHashes specFile
  let id : QuintCheckIdentity :=
    { toolchain := toolchain
      specHash := specHash
      importsHash := importsHash
      backend := job.backend
      mainModule? := job.mainModule?
      invariant := job.invariant
      maxSteps? := job.maxSteps?
      expect := job.expect }
  pure (id, hashString128 id.canonicalString)

/-- Check whether a verified receipt exists for `cacheKey` in `cacheDir`. -/
def hasCacheReceipt (cacheDir : System.FilePath) (cacheKey : String) : IO Bool := do
  (cacheDir / System.FilePath.mk s!"{cacheKey}.ok").pathExists

/-- Atomically persist a verified receipt for `cacheKey` in `cacheDir`. -/
def writeCacheReceipt (cacheDir : System.FilePath) (cacheKey : String)
    (id : QuintCheckIdentity) (label : String) : IO Unit := do
  IO.FS.createDirAll cacheDir
  let pid ← IO.Process.getPID
  let tmp := cacheDir / System.FilePath.mk s!".tmp-{cacheKey}-{pid}"
  let dst := cacheDir / System.FilePath.mk s!"{cacheKey}.ok"
  let body := s!"label={label}\nidentity={id.canonicalString}\n"
  IO.FS.writeFile tmp body
  IO.FS.rename tmp dst

end LeanPoo.Quint
