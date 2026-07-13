import RSKStep.Defs.Segment

/-!
# Definitions: `min 𝔪`, leading segments, non-degeneracy (§3.1)

**This file contains only definitions.**  It is part of the trusted statement
base: check them against §3.1 of the paper (`sec: MW`, `sec: leading`,
`sec: ndgnrt`).

Following §3.1 of the paper, for a nonzero multisegment `m` the *leading
segments* `Δ_{i_1}, …, Δ_{i_k}` are chosen greedily: `Δ_{i_1}` begins at
`min 𝔪 = min_{i} b(Δᵢ)` with minimal end, and given `Δ_{i_j}`, the segment
`Δ_{i_{j+1}}` satisfies `Δ_{i_j} ≪ Δ_{i_{j+1}}`, `b(Δ_{i_{j+1}}) = b(Δ_{i_j}) + 1`
and has minimal end with respect to these properties, the process stopping when
no such segment exists.  A *set of leading indices* `I*` is any set of indices
realizing this list; the multiset of leading segments depends only on `m`
(each greedy choice is unique as a segment), so we work with the index-free
predicate `IsLeading m s` — "`s` is one of the leading segments of `m`".

`m` is *non-degenerate* if no segment of `m` equals `[min 𝔪, min 𝔪]`.
-/

open Segment
open scoped Segment

/-- `min 𝔪 = min_{i ∈ I} b(Δᵢ)` (junk value `0` for `𝔪 = 0`). -/
def minB (m : Multiset Segment) : ℤ :=
  if h : m = 0 then 0
  else (m.map Segment.b).toFinset.min' (by
    obtain ⟨s, hs⟩ := Multiset.exists_mem_of_ne_zero h
    exact ⟨s.b, Multiset.mem_toFinset.mpr (Multiset.mem_map_of_mem _ hs)⟩)

/-- `IsLeading m s`: `s` is one of the leading segments `Δ_{i_1}, …, Δ_{i_k}`
of `m` (§3.1, `sec: leading`): `Δ_{i_1}` begins at `min 𝔪` with minimal end,
and `Δ_{i_{j+1}}` is chosen greedily with `Δ_{i_j} ≪ Δ_{i_{j+1}}`,
`b(Δ_{i_{j+1}}) = b(Δ_{i_j}) + 1` and minimal end. -/
inductive IsLeading (m : Multiset Segment) : Segment → Prop
  | base {s : Segment} (hs : s ∈ m) (hb : s.b = minB m)
      (hmin : ∀ t ∈ m, t.b = minB m → s.e ≤ t.e) : IsLeading m s
  | step {s t : Segment} (hs : IsLeading m s) (ht : t ∈ m) (hll : s ≪ t)
      (hb : t.b = s.b + 1)
      (hmin : ∀ u ∈ m, s ≪ u → u.b = s.b + 1 → t.e ≤ u.e) : IsLeading m t

/-- `m` is *non-degenerate* if no segment of `m` equals `[min 𝔪, min 𝔪]`
(§3.1, `sec: ndgnrt`). -/
def Nondegenerate (m : Multiset Segment) : Prop :=
  (⟨minB m, minB m, le_refl _⟩ : Segment) ∉ m
