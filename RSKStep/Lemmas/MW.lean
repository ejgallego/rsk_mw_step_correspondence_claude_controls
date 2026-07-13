import RSKStep.Defs.MW
import RSKStep.Lemmas.KStep

/-!
# Lemmas: leading segments and Proposition 3.3(1) (§3.1–§3.2)

**This file contains only proved lemmas and theorems** about the definitions
in `RSKStep/Defs/MW.lean`.  Nothing here needs to be trusted.

This file proves **Proposition 3.3(1)** (`lem: main2`): if
`min 𝔪 < min λ(𝔪)`, then for every leading segment `s` there is `t ∈ m` with
`b(t) > b(s)` and `depth m t = depth m s`; in particular no leading segment is
special (`I* ∩ I♮ = ∅`, here: `b(s) < b(Λ_{𝔡(s)})`) and `m` is non-degenerate.
-/

open Segment
open scoped Segment

/-! ## `min 𝔪` -/

lemma minB_le {m : Multiset Segment} {s : Segment} (hs : s ∈ m) : minB m ≤ s.b := by
  have hm : m ≠ 0 := fun h => by simp [h] at hs
  rw [minB, dif_neg hm]
  exact Finset.min'_le _ _ (Multiset.mem_toFinset.mpr (Multiset.mem_map_of_mem _ hs))

lemma exists_b_eq_minB {m : Multiset Segment} (hm : m ≠ 0) :
    ∃ s ∈ m, s.b = minB m := by
  rw [minB, dif_neg hm]
  have hmem := Finset.min'_mem (m.map Segment.b).toFinset (by
    obtain ⟨s, hs⟩ := Multiset.exists_mem_of_ne_zero hm
    exact ⟨s.b, Multiset.mem_toFinset.mpr (Multiset.mem_map_of_mem _ hs)⟩)
  rw [Multiset.mem_toFinset, Multiset.mem_map] at hmem
  obtain ⟨s, hs, hsb⟩ := hmem
  exact ⟨s, hs, hsb⟩

/-! ## Leading segments (§3.1) -/

lemma IsLeading.mem {m : Multiset Segment} {s : Segment} (h : IsLeading m s) :
    s ∈ m := by
  cases h <;> assumption

/-- A nonzero multisegment has a leading segment (the first one, `Δ_{i_1}`). -/
lemma exists_isLeading {m : Multiset Segment} (hm : m ≠ 0) :
    ∃ s, IsLeading m s := by
  obtain ⟨s₀, hs₀, hb₀⟩ := exists_b_eq_minB hm
  obtain ⟨s, hs, hmin⟩ := Finset.exists_min_image
    (m.toFinset.filter (fun t => t.b = minB m)) Segment.e
    ⟨s₀, Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hs₀, hb₀⟩⟩
  rw [Finset.mem_filter, Multiset.mem_toFinset] at hs
  refine ⟨s, IsLeading.base hs.1 hs.2 fun t htm htb => ?_⟩
  exact hmin t (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr htm, htb⟩)

/-! ## Proposition 3.3(1) -/

/-- **Proposition 3.3(1)** (`lem: main2`), main statement: if
`min 𝔪 < min λ(𝔪)`, then for every leading segment `s` of `m` there exists
`t ∈ m` with `b(t) > b(s)` and `depth m t = depth m s`.

The proof follows the paper: a violating leading segment with minimal begin is
impossible — for `Δ_{i_1}` because the special segment of its fiber would begin
at `min 𝔪`, forcing `min λ(𝔪) = min 𝔪`; for a later `Δ_{i_j}` because Lemma
2.1(1) would transfer the violation to `Δ_{i_{j-1}}`.  Here the minimal
counterexample is replaced by induction along the leading chain. -/
theorem exists_b_gt_of_isLeading {m : Multiset Segment}
    (hmin : minB m < minB (ell m)) {s : Segment} (hs : IsLeading m s) :
    ∃ t ∈ m, s.b < t.b ∧ depth m t = depth m s := by
  induction hs with
  | base hsm hb hemin =>
    rename_i s
    by_contra hcon
    push_neg at hcon
    -- the last entry `w` of the fiber of `s` also begins at `min 𝔪` …
    have hne : fiberList m (depth m s) ≠ [] := by
      intro h
      have : s ∈ fiberList m (depth m s) := mem_fiberList.mpr ⟨hsm, rfl⟩
      rw [h] at this
      exact List.not_mem_nil this
    have hw := mem_fiberList.mp (List.getLast_mem hne)
    have hwb : ((fiberList m (depth m s)).getLast hne).b = minB m := by
      have h₁ := minB_le hw.1
      have h₂ : ¬ s.b < ((fiberList m (depth m s)).getLast hne).b :=
        fun hlt => hcon _ hw.1 hlt hw.2
      omega
    -- … so `Λ_{𝔡(s)}` begins at `min 𝔪`, contradicting `min 𝔪 < min λ(𝔪)`
    have hlb : (ladderSeg m (depth m s)).b = minB m := by
      rw [ladderSeg_b hne]; exact hwb
    have hmem : ladderSeg m (depth m s) ∈ ell m := by
      rw [ell, Multiset.mem_coe, ellList]
      exact List.mem_map.mpr ⟨depth m s,
        List.mem_range.mpr (by have := depth_le_maxDepth hsm; omega), rfl⟩
    have := minB_le hmem
    omega
  | step hs htm hll hb hemin ih =>
    rename_i s t
    by_contra hcon
    push_neg at hcon
    -- `w` given by the induction hypothesis has depth `> 𝔡(t)` …
    obtain ⟨w, hwm, hwb, hwd⟩ := ih
    have hdt : depth m t < depth m w := by
      rw [hwd]; exact depth_lt_of_ll htm hll
    -- … so by Lemma 2.1(1) some `u ≫ w` has depth `𝔡(t)`, whence `b(u) ≤ b(t)`
    obtain ⟨u, hum, hwu, hud⟩ := exists_ll_of_lt_depth hdt
    have hub : ¬ t.b < u.b := fun hlt => hcon u hum hlt hud
    have := hwu.1
    omega

/-- **Proposition 3.3(1)**, first consequence (`I* ∩ I♮ = ∅`): a leading
segment never attains the maximal begin of its depth fiber, i.e. it is not the
special segment of its fiber. -/
theorem isLeading_b_lt_ladderSeg_b {m : Multiset Segment}
    (hmin : minB m < minB (ell m)) {s : Segment} (hs : IsLeading m s) :
    s.b < (ladderSeg m (depth m s)).b := by
  obtain ⟨t, htm, htb, htd⟩ := exists_b_gt_of_isLeading hmin hs
  exact lt_of_lt_of_le htb (b_le_ladderSeg_b htm htd)

/-- **Proposition 3.3(1)**, second consequence: `m` is non-degenerate. -/
theorem nondegenerate_of_minB_lt {m : Multiset Segment}
    (hmin : minB m < minB (ell m)) : Nondegenerate m := by
  intro hmem
  set s : Segment := ⟨minB m, minB m, le_refl _⟩ with hs_def
  -- `[min 𝔪, min 𝔪]` is necessarily the first leading segment `Δ_{i_1}` …
  have hlead : IsLeading m s := by
    refine IsLeading.base hmem rfl fun t htm htb => ?_
    show minB m ≤ t.e
    have := t.isValid
    omega
  -- … but anything beginning later is `≫ s`, so it cannot have equal depth
  obtain ⟨t, htm, htb, htd⟩ := exists_b_gt_of_isLeading hmin hlead
  have hll : s ≪ t := ⟨htb, lt_of_lt_of_le htb t.isValid⟩
  exact absurd htd (ne_of_lt (depth_lt_of_ll htm hll))
