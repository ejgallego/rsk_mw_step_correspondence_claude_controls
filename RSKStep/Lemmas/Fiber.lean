import RSKStep.Lemmas.Depth

/-!
# Lemmas: depth fibers and their admissible enumerations (§2.2.2)

**This file contains only proved lemmas** about `fiber` and `fiberList`
(defined in `RSKStep/Defs/Depth.lean`).  Nothing here needs to be trusted.
-/

open Segment
open scoped Segment

lemma mem_fiber {m : Multiset Segment} {k : ℕ} {s : Segment} :
    s ∈ fiber m k ↔ s ∈ m ∧ depth m s = k := Multiset.mem_filter

lemma mem_fiberList {m : Multiset Segment} {k : ℕ} {s : Segment} :
    s ∈ fiberList m k ↔ s ∈ m ∧ depth m s = k := by
  rw [fiberList, Multiset.mem_sort, mem_fiber]

lemma fiberList_coe (m : Multiset Segment) (k : ℕ) :
    (fiberList m k : Multiset Segment) = fiber m k :=
  Multiset.sort_eq _ _

lemma fiberList_sorted (m : Multiset Segment) (k : ℕ) :
    (fiberList m k).SortedLE := by
  rw [fiberList]
  exact (Multiset.pairwise_sort _ _).sortedLE

lemma fiberList_nonempty {m : Multiset Segment} (hm : m ≠ 0) {k : ℕ}
    (hk : k ≤ maxDepth m) : fiberList m k ≠ [] := by
  obtain ⟨s, hsm, hsd⟩ := exists_depth_eq hm hk
  intro h
  have : s ∈ fiberList m k := mem_fiberList.mpr ⟨hsm, hsd⟩
  rw [h] at this
  exact List.not_mem_nil this

/-- Sortedness, in index form. -/
lemma fiberList_le_of_le {m : Multiset Segment} {k : ℕ} {p q : ℕ}
    (hq : q < (fiberList m k).length) (hpq : p ≤ q) :
    (fiberList m k)[p]'(lt_of_le_of_lt hpq hq) ≤ (fiberList m k)[q] := by
  rcases eq_or_lt_of_le hpq with rfl | hlt
  · exact le_refl _
  · exact List.pairwise_iff_getElem.mp (fiberList_sorted m k).pairwise p q _ hq hlt

/-- Along the admissible enumeration, later segments are contained in earlier
ones. -/
lemma fiberList_subset_of_le {m : Multiset Segment} {k : ℕ} {p q : ℕ}
    (hq : q < (fiberList m k).length) (hpq : p ≤ q) :
    (fiberList m k)[q] ⊆ (fiberList m k)[p]'(lt_of_le_of_lt hpq hq) := by
  have hp : p < (fiberList m k).length := lt_of_le_of_lt hpq hq
  have hmemp := mem_fiberList.mp (List.getElem_mem hp)
  have hmemq := mem_fiberList.mp (List.getElem_mem hq)
  exact subset_of_le_of_nested (fiberList_le_of_le hq hpq)
    (nested_of_depth_eq hmemp.1 hmemq.1 (by rw [hmemp.2, hmemq.2]))

lemma fiberList_b_mono {m : Multiset Segment} {k : ℕ} {p q : ℕ}
    (hq : q < (fiberList m k).length) (hpq : p ≤ q) :
    ((fiberList m k)[p]'(lt_of_le_of_lt hpq hq)).b ≤ (fiberList m k)[q].b :=
  (fiberList_subset_of_le hq hpq).1

lemma fiberList_e_anti {m : Multiset Segment} {k : ℕ} {p q : ℕ}
    (hq : q < (fiberList m k).length) (hpq : p ≤ q) :
    (fiberList m k)[q].e ≤ ((fiberList m k)[p]'(lt_of_le_of_lt hpq hq)).e :=
  (fiberList_subset_of_le hq hpq).2

/-- **Adjacency**: no segment of the fiber lies strictly between two
consecutive entries of the admissible enumeration. -/
lemma not_between_adjacent {m : Multiset Segment} {k r : ℕ}
    (hr : r + 1 < (fiberList m k).length) {w : Segment}
    (hw : w ∈ m) (hwd : depth m w = k)
    (h₁ : w ⊂ (fiberList m k)[r]'(by omega)) (h₂ : (fiberList m k)[r+1] ⊂ w) :
    False := by
  have hwmem : w ∈ fiberList m k := mem_fiberList.mpr ⟨hw, hwd⟩
  obtain ⟨p, hp, hpw⟩ := List.getElem_of_mem hwmem
  -- `L[r] < w` and `w < L[r+1]` in the linear order
  have hlt₁ : (fiberList m k)[r]'(by omega) < w := lt_of_ssubset h₁
  have hlt₂ : w < (fiberList m k)[r+1] := lt_of_ssubset h₂
  rw [← hpw] at hlt₁ hlt₂
  -- sortedness turns strict order inequalities into index inequalities
  have hrp : r < p := by
    by_contra hle
    exact absurd (fiberList_le_of_le (by omega) (not_lt.mp hle)) (not_le.mpr hlt₁)
  have hpr : p < r + 1 := by
    by_contra hle
    exact absurd (fiberList_le_of_le hp (not_lt.mp hle)) (not_le.mpr hlt₂)
  omega

/-- The begin of the *last* entry is the maximum of the begins over the fiber. -/
lemma b_le_b_getLast {m : Multiset Segment} {k : ℕ} {s : Segment}
    (hs : s ∈ m) (hsd : depth m s = k) (hne : fiberList m k ≠ []) :
    s.b ≤ ((fiberList m k).getLast hne).b := by
  obtain ⟨p, hp, hpw⟩ := List.getElem_of_mem (mem_fiberList.mpr ⟨hs, hsd⟩)
  rw [List.getLast_eq_getElem]
  rw [← hpw]
  exact fiberList_b_mono (by omega) (by omega)

/-- The end of the *first* entry is the maximum of the ends over the fiber. -/
lemma e_le_e_head {m : Multiset Segment} {k : ℕ} {s : Segment}
    (hs : s ∈ m) (hsd : depth m s = k) (hne : fiberList m k ≠ []) :
    s.e ≤ ((fiberList m k).head hne).e := by
  obtain ⟨p, hp, hpw⟩ := List.getElem_of_mem (mem_fiberList.mpr ⟨hs, hsd⟩)
  rw [List.head_eq_getElem]
  rw [← hpw]
  exact fiberList_e_anti hp (by omega)

/-- The multiset `m` is the sum of its fibers up to `d(m)`. -/
lemma sum_fiber_eq (m : Multiset Segment) :
    (Finset.range (maxDepth m + 1)).sum (fun k => fiber m k) = m := by
  ext s
  rw [Multiset.count_sum']
  simp only [fiber, Multiset.count_filter]
  rw [Finset.sum_ite_eq (Finset.range (maxDepth m + 1)) (depth m s)
    (fun _ => Multiset.count s m)]
  by_cases hs : s ∈ m
  · rw [if_pos (Finset.mem_range.mpr (by have := depth_le_maxDepth hs; omega))]
  · simp [Multiset.count_eq_zero.mpr hs]
