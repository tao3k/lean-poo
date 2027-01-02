-- SPDX-FileCopyrightText: 2026 tao3k team and Contributors
--
-- SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

import LeanPoo.Proof.Gerbil.RuntimeCacheAlignment.SlotAndLayout
import LeanPoo.Proof.Gerbil.RuntimeCacheAlignment.IteratorsAndGraph
import LeanPoo.Proof.Gerbil.RuntimeCacheAlignment.TemplatesAndRuntime
import LeanPoo.Proof.Gerbil.RuntimeCacheAlignment.StagedTypesAndOptics
import LeanPoo.Proof.Gerbil.RuntimeCacheAlignment.MethodCombinationAlignment
import LeanPoo.Proof.Gerbil.RuntimeCacheAlignment.SubjectiveAndEpochAlignment
import LeanPoo.Proof.Gerbil.RuntimeCacheAlignment.SpecializersAndCallNextAlignment

/-!
Kernel-verified runtime cache, layout guard, dispatch, template, staged type,
optics, and method-combination alignment models for `gerbil-poo`.

Organized into seven focused submodules (every module < 500 lines, `0 sorryAx`,
`0 native_decide`):
- `SlotAndLayout`: slot cache-miss revocation, detached layout & weak-values
  sentinel guards, CLOS pure dispatch cache, and O(1) recursive active-set parity.
- `IteratorsAndGraph`: sealed property iterators & delay-allowance relay,
  single-lookup sentinel overrides, and packed-graph direction bitmask invariants.
- `TemplatesAndRuntime`: nominal template preservation, `defspecializer`
  agreement, SMP-locked caches, sentinel tables/tries/SCC scan, and 3-phase certification.
- `StagedTypesAndOptics`: staged `StructRecord.` & `StructSum.` isomorphism and
  zero-copy validation, `defrecord` contract projection, `struct-copy` lens laws,
  `Prism` laws, LTUO Ch. 9 `SkewLens` category laws, exhaustive `match-sum`, and
  canonical row/sum projections.
- `MethodCombinationAlignment`: single-pass standard qualifier partitioning,
  empty-layer core specialization, O(n) linear `append-policy`, `product`/`progn`/
  `most-specific-last`/`identity-with-one-argument?`, first-match multi-group
  partitioning, pure monadic (`Option`/`StateM`) effective methods, revision-verified
  weak-keyed prepared combiner soundness, and `shape-equal?` decidability.
- `SubjectiveAndEpochAlignment`: subjective dispatch axis priority & `ReaderT`/`StateT`
  nested cache threading, delimited-control `FirstYield`/`AllYield` duality & abort/nondet
  laws, `:std/monad` bridge laws, orthogonal protocol extension/composition/conformance,
  curried accepter/invoker roundtrip, single-pass CLOS short partitioning, global POO
  mutation epoch invalidation, post-body `pure-dispatch-cache` soundness, single-parent
  constant slot assembly, and revision-checked validator cache soundness.
- `SpecializersAndCallNextAlignment`: generalized specializer rank hierarchy,
  antisymmetry, base-order inheritance, conjunctive predicate specificity & sparse
  base-key narrowing soundness; direct-style algebraic `CallNext` / `NextMethod?`
  scoping & tail-equivalence validation; optional/keyword/curried-required calling
  conventions; arbitrary-depth plain-chain single-pass slot assembly; revision-checked
  weak descriptor evidence & warm `protocol-call` identity preservation.
-/
