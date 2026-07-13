import RSKStep.Defs.Segment

/-!
# Definitions: multisegments, depth, and fibers (§2.2.2)

**This file contains only definitions.**  It is part of the trusted statement
base.  (The recursive definition `depth` carries an inline termination
argument in its `decreasing_by` block; a termination proof cannot change what
`depth` computes and need not be read.)

A *multisegment* is a finite multiset of segments: `Multiset Segment`.

For a multisegment `m` and a segment `Δ`, `depth m Δ` is the maximal number of
segments in a ladder sub-multisegment of `m` *above* `Δ`; i.e. the maximal `j`
such that there are `Δ = Δ₀ ≪ Δ₁ ≪ ⋯ ≪ Δⱼ` with `Δ₁, …, Δⱼ ∈ m`.
(Since `≪` is a strict order, multiplicities are irrelevant and depth only
depends on the underlying set of `m`; the paper's depth of an index `i ∈ I` is
`depth m Δᵢ` — it only depends on the segment `Δᵢ`.)

`maxDepth m` is `d(m)`, the depth of the multisegment.

For `k ∈ ℕ`, the *fiber* of `m` at `k` is the sub-multiset of segments of
depth `k`.  Within a fiber all segments are nested (Lemma 2.1), so sorting the
fiber by the canonical linear order of `Segment` (begin ascending, end
descending) lists it as `Δ_{i^k_1} ⊇ Δ_{i^k_2} ⊇ ⋯ ⊇ Δ_{i^k_l}` — an
*admissible enumeration* in the sense of the paper.  `fiberList m k` is this
canonical admissible enumeration.
-/

open Segment
open scoped Segment

/-- The set of segments of `m` strictly `≪`-above `s`. -/
def above (m : Multiset Segment) (s : Segment) : Finset Segment :=
  m.toFinset.filter (fun t => s ≪ t)

/-- The depth function `𝔡 = 𝔡_𝔪` of §2.2.2: the maximal length of a
`≪`-ascending chain in `m` starting at `s` (not counting `s` itself). -/
def depth (m : Multiset Segment) (s : Segment) : ℕ :=
  (above m s).attach.sup (fun t => depth m t.1 + 1)
termination_by (above m s).card
decreasing_by
  -- Termination: everything `≪`-above `t` is `≪`-above `s` (transitivity),
  -- but `t` itself is not `≪`-above `t` (irreflexivity), so the set of
  -- segments above `t` is a proper subset of the set above `s`.
  apply Finset.card_lt_card
  have ht := t.2
  simp only [above, Finset.mem_filter, Multiset.mem_toFinset] at ht
  constructor
  · intro x hx
    simp only [above, Finset.mem_filter, Multiset.mem_toFinset] at hx ⊢
    exact ⟨hx.1, ht.2.1.trans hx.2.1, ht.2.2.trans hx.2.2⟩
  · intro hsub
    have h := hsub t.2
    simp only [above, Finset.mem_filter, Multiset.mem_toFinset] at h
    exact lt_irrefl _ h.2.1

/-- `d(m)`: the maximum depth of a segment of `m` (`0` for `m = 0`). -/
def maxDepth (m : Multiset Segment) : ℕ := m.toFinset.sup (depth m)

/-- The fiber of `m` at depth `k`, as a multiset. -/
def fiber (m : Multiset Segment) (k : ℕ) : Multiset Segment :=
  m.filter (fun s => depth m s = k)

/-- The canonical admissible enumeration of the fiber of `m` at depth `k`:
sorted with the biggest segment first. -/
def fiberList (m : Multiset Segment) (k : ℕ) : List Segment :=
  (fiber m k).sort (· ≤ ·)
