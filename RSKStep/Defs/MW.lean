import RSKStep.Defs.Depth

/-!
# Definitions: `min 𝔪`, leading segments, non-degeneracy (§3.1)

**This file contains only definitions.**  It is part of the trusted statement
base: check them against §3.1 of the paper (`sec: MW`, `sec: leading`,
`sec: ndgnrt`).  (The recursive definition `leadingListFrom` carries an inline
termination argument in its `decreasing_by` block; a termination proof cannot
change what it computes and need not be read.)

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

/-!
## The greedy leading list

`leadingList m` is the *list* `[Δ_{i_1}, …, Δ_{i_k}]` of leading segments of
§3.1, so that the successor `i ↦ i⁺` and predecessor `i ↦ i⁻` along a set of
leading indices `I*` become list successors/predecessors.  Each greedy choice
picks, among the candidate segments (which all share one begin), the one with
minimal end; since the canonical linear order on `Segment` breaks ties in `b`
by `e` *descending*, that choice is the `Finset.max` of the candidate set —
`none` exactly when there is no candidate.
-/

/-- The greedy successor of `s` in `m` (§3.1, `sec: leading`): the segment
`t ∈ m` with `s ≪ t`, `b(t) = b(s) + 1` and `e(t)` minimal, if any.  All
candidates begin at `b(s) + 1`, so "minimal end" = `Finset.max` in the
canonical linear order. -/
def nextLeading? (m : Multiset Segment) (s : Segment) : Option Segment :=
  (m.toFinset.filter (fun t => s ≪ t ∧ t.b = s.b + 1)).max

/-- The first leading segment `Δ_{i_1}` of `m` (§3.1): the segment beginning
at `min 𝔪` with minimal end (`none` only for `m = 0`).  As in `nextLeading?`,
"minimal end" = `Finset.max` among segments of equal begin. -/
def firstLeading? (m : Multiset Segment) : Option Segment :=
  (m.toFinset.filter (fun t => t.b = minB m)).max

/-- The greedy recursion of §3.1 started at `s`: the list
`[s, s₁, s₂, …]` in which each entry is followed by its `nextLeading?`
successor, stopping when there is none. -/
def leadingListFrom (m : Multiset Segment) (s : Segment) : List Segment :=
  match _h : nextLeading? m s with
  | none => [s]
  | some t => s :: leadingListFrom m t
termination_by (above m s).card
decreasing_by
  -- Termination: the greedy successor `t` is `≪`-above `s`, so (as in the
  -- termination of `depth`) everything `≪`-above `t` is `≪`-above `s` by
  -- transitivity, while `t` itself is `≪`-above `s` but not `≪`-above `t`
  -- (irreflexivity); hence the set above `t` is a proper subset.
  apply Finset.card_lt_card
  have ht := Finset.mem_of_max _h
  rw [Finset.mem_filter, Multiset.mem_toFinset] at ht
  constructor
  · intro x hx
    simp only [above, Finset.mem_filter, Multiset.mem_toFinset] at hx ⊢
    exact ⟨hx.1, ht.2.1.1.trans hx.2.1, ht.2.1.2.trans hx.2.2⟩
  · intro hsub
    have h' := hsub (by
      simp only [above, Finset.mem_filter, Multiset.mem_toFinset]
      exact ⟨ht.1, ht.2.1⟩)
    simp only [above, Finset.mem_filter, Multiset.mem_toFinset] at h'
    exact lt_irrefl _ h'.2.1

/-- The list `[Δ_{i_1}, …, Δ_{i_k}]` of leading segments of `m` (§3.1,
`sec: leading`): the greedy recursion started at the first leading segment
(`[]` for `m = 0`). -/
def leadingList (m : Multiset Segment) : List Segment :=
  (firstLeading? m).elim [] (leadingListFrom m)

/-!
## Distinguished positions and the sharp index (§3.2)

Positions in the canonical admissible enumeration `fiberList m k` play the
role of the paper's indices (cf. `RSKStep/Defs/KStep.lean`).  Position `r` is
*distinguished* if it is the last position carrying its segment value.  For a
leading segment `s`, the paper's sharp index `i#` — the distinguished index
with the same begin and depth as `i` and minimal end — is realized by
`sharpPos m (𝔡(s)) (b(s))`, the *last* fiber position whose begin is `b(s)`
(within a fiber, begins ascend and ends descend, so the last position with a
given begin has minimal end and is the last of its value).  `sharpDer m s`
is the derived segment `Δ'_{i#}` that this position produces.
-/

/-- Position `r` of `fiberList m k` is *distinguished* (§3.2, before
`lem: main2`): it is in range and is the last position carrying its segment
value.  (Equal values are adjacent in the sorted enumeration, so "last of its
value" = "the entry at `r+1`, if any, differs"; if `r+1` is out of range the
second condition holds since `(fiberList m k)[r+1]? = none`.) -/
def DistinguishedPos (m : Multiset Segment) (k r : ℕ) : Prop :=
  (fiberList m k)[r]? ≠ none ∧ (fiberList m k)[r]? ≠ (fiberList m k)[r + 1]?

/-- The *sharp position* of the begin `a` in the depth-`k` fiber of `m`: the
largest position of `fiberList m k` whose entry begins at `a` (the paper's
`i ↦ i#` for `a = b(Δᵢ)`, `k = 𝔡(i)`).  Junk value `0` when no entry begins
at `a`. -/
def sharpPos (m : Multiset Segment) (k : ℕ) (a : ℤ) : ℕ :=
  (((Finset.range (fiberList m k).length).filter
    (fun r => ((fiberList m k)[r]?).map Segment.b = some a)).max).unbotD 0

/-- The derived segment `Δ'_{i#}` produced at the sharp position of the
leading segment `s`: the `glue` of the fiber entries at `sharpPos` and at the
following position (junk when out of range; for a leading `s` under the
standing hypothesis the following position exists, by Proposition 3.3(1)). -/
def sharpDer (m : Multiset Segment) (s : Segment) : Segment :=
  glue ((fiberList m (depth m s)).getD (sharpPos m (depth m s) s.b) default)
    ((fiberList m (depth m s)).getD (sharpPos m (depth m s) s.b + 1) default)
