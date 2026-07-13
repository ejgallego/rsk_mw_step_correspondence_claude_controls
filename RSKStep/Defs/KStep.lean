import RSKStep.Defs.Depth

/-!
# Definitions: one step of the RSK algorithm — the map 𝒦 (§2.2.2, (2.3))

**This file contains only definitions.**  It is part of the trusted statement
base: check them against (2.3) of the paper.

Fix a multisegment `m` with admissible fiber enumerations
`fiberList m k = [Δ_{i^k_1}, …, Δ_{i^k_l}]` (biggest first).  Following
`(2.3)` of the paper (with `i ↦ i∨` the cyclic shift along each fiber):

* the *highest ladder* `ℓ(m)` consists of the segments
  `Λ_k = [b(Δ_{i^k_l}), e(Δ_{i^k_1})]`, one for each `k ≤ d(m)`
  (`ladderSeg m k`, `ellList m`, `ell m`);
* the *derived multisegment* `∂m` consists of the segments
  `Δ'_{i^k_r} = [b(Δ_{i^k_r}), e(Δ_{i^k_{r+1}})]` for `r < l`
  (`derList m k`, `der m`).

`Kmap m = (ℓ(m), ∂m)` is the map `𝒦` of the paper.
-/

open Segment
open scoped Segment

/-- `Λ_k`, the depth-`k` segment of the highest ladder of `m`:
begin of the last fiber entry, end of the first. -/
def ladderSeg (m : Multiset Segment) (k : ℕ) : Segment :=
  glue ((fiberList m k).getLastD default) ((fiberList m k).headD default)

/-- The derived segments produced by the fiber at depth `k`:
`Δ'_{i^k_r} = [b(Δ_{i^k_r}), e(Δ_{i^k_{r+1}})]`, `1 ≤ r < l`. -/
def derList (m : Multiset Segment) (k : ℕ) : List Segment :=
  List.zipWith glue (fiberList m k) (fiberList m k).tail

/-- The highest ladder `ℓ(m)` as a list in standard form: `Λ_0` first. -/
def ellList (m : Multiset Segment) : List Segment :=
  (List.range (maxDepth m + 1)).map (ladderSeg m)

/-- The highest ladder `ℓ(m)` of `m`. -/
def ell (m : Multiset Segment) : Multiset Segment := (ellList m : Multiset Segment)

/-- The derived multisegment `∂m` of `m`. -/
def der (m : Multiset Segment) : Multiset Segment :=
  (Finset.range (maxDepth m + 1)).sum (fun k => (derList m k : Multiset Segment))

/-- One step `𝒦` of the RSK algorithm: `m ↦ (ℓ(m), ∂m)`. -/
def Kmap (m : Multiset Segment) : Multiset Segment × Multiset Segment :=
  (ell m, der m)
