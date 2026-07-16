import RSKStep.Defs.KStep
import RSKStep.Lemmas.Fiber

/-!
# Lemmas: one step of the RSK algorithm

**This file contains only proved lemmas** about the definitions in
`RSKStep/Defs/KStep.lean`.  Nothing here needs to be trusted.

This file proves:
* equation (2.2): the endpoints of `Λ_k` are the maxima of the endpoints
  over the fiber;
* `Λ_{k+1} ≪ Λ_k`, so that `ℓ(m)` is a ladder (Lemma 2.1(1));
* equation (2.5) [displayed as `e(Δ'ᵢ) ≤ e(Δᵢ)` in the paper's (2.4)];
* the auxiliary estimate (2.7): `←Δ'ᵢ ≪ Λ_{𝔡(i)}`;
* Lemma 2.2(1),(2) and Corollary 2.3.
-/

open Segment
open scoped Segment

/-! ## Basic properties of `Λ_k` and equation (2.2) -/

section LadderSeg

variable {m : Multiset Segment} {k : ℕ}

lemma ladderSeg_b (hne : fiberList m k ≠ []) :
    (ladderSeg m k).b = ((fiberList m k).getLast hne).b := by
  rw [ladderSeg, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne]
  rfl

lemma getLast_b_le_head_e (hne : fiberList m k ≠ []) :
    ((fiberList m k).getLast hne).b ≤ ((fiberList m k).head hne).e := by
  calc ((fiberList m k).getLast hne).b
      ≤ ((fiberList m k).getLast hne).e := Segment.isValid _
    _ ≤ ((fiberList m k).head hne).e := by
        have h := mem_fiberList.mp (List.getLast_mem hne)
        exact e_le_e_head h.1 h.2 hne

lemma ladderSeg_e (hne : fiberList m k ≠ []) :
    (ladderSeg m k).e = ((fiberList m k).head hne).e := by
  rw [ladderSeg, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne,
    List.headD_eq_head?, List.head?_eq_some_head hne]
  exact glue_e (getLast_b_le_head_e hne)

/-- Equation (2.2), begin: `b(Λ_k) = max` of the begins over the fiber. -/
lemma b_le_ladderSeg_b {s : Segment} (hs : s ∈ m) (hsd : depth m s = k) :
    s.b ≤ (ladderSeg m k).b := by
  have hne : fiberList m k ≠ [] := by
    intro h
    have : s ∈ fiberList m k := mem_fiberList.mpr ⟨hs, hsd⟩
    rw [h] at this
    exact List.not_mem_nil this
  rw [ladderSeg_b hne]
  exact b_le_b_getLast hs hsd hne

/-- Equation (2.2), end: `e(Λ_k) = max` of the ends over the fiber. -/
lemma e_le_ladderSeg_e {s : Segment} (hs : s ∈ m) (hsd : depth m s = k) :
    s.e ≤ (ladderSeg m k).e := by
  have hne : fiberList m k ≠ [] := by
    intro h
    have : s ∈ fiberList m k := mem_fiberList.mpr ⟨hs, hsd⟩
    rw [h] at this
    exact List.not_mem_nil this
  rw [ladderSeg_e hne]
  exact e_le_e_head hs hsd hne

/-- The begin of `Λ_k` is attained by a fiber member. -/
lemma exists_ladderSeg_b (hne : fiberList m k ≠ []) :
    ∃ s ∈ m, depth m s = k ∧ s.b = (ladderSeg m k).b := by
  have h := mem_fiberList.mp (List.getLast_mem hne)
  exact ⟨_, h.1, h.2, (ladderSeg_b hne).symm⟩

/-- The end of `Λ_k` is attained by a fiber member. -/
lemma exists_ladderSeg_e (hne : fiberList m k ≠ []) :
    ∃ s ∈ m, depth m s = k ∧ s.e = (ladderSeg m k).e := by
  have h := mem_fiberList.mp (List.head_mem hne)
  exact ⟨_, h.1, h.2, (ladderSeg_e hne).symm⟩

/-- The steps of the highest ladder: `Λ_{k+1} ≪ Λ_k`. -/
lemma ladderSeg_ll {m : Multiset Segment} (hm : m ≠ 0) {k : ℕ}
    (hk : k + 1 ≤ maxDepth m) : ladderSeg m (k + 1) ≪ ladderSeg m k := by
  have hne : fiberList m (k + 1) ≠ [] := fiberList_nonempty hm hk
  constructor
  · -- begins: pick the fiber member attaining b(Λ_{k+1}), go one step up
    obtain ⟨s, hsm, hsd, hsb⟩ := exists_ladderSeg_b hne
    obtain ⟨t, htm, hll, htd⟩ := exists_ll_of_lt_depth (m := m) (s := s)
      (k := k) (by omega)
    calc (ladderSeg m (k+1)).b = s.b := hsb.symm
      _ < t.b := hll.1
      _ ≤ (ladderSeg m k).b := b_le_ladderSeg_b htm htd
  · obtain ⟨s, hsm, hsd, hse⟩ := exists_ladderSeg_e hne
    obtain ⟨t, htm, hll, htd⟩ := exists_ll_of_lt_depth (m := m) (s := s)
      (k := k) (by omega)
    calc (ladderSeg m (k+1)).e = s.e := hse.symm
      _ < t.e := hll.2
      _ ≤ (ladderSeg m k).e := e_le_ladderSeg_e htm htd

end LadderSeg

/-! ## Basic properties of the derived segments -/

section Derived

variable {m : Multiset Segment} {k : ℕ}

lemma derList_length : (derList m k).length = (fiberList m k).length - 1 := by
  rw [derList, List.length_zipWith, List.length_tail]
  omega

lemma derList_getElem {r : ℕ} (h : r < (derList m k).length) :
    have hr : r + 1 < (fiberList m k).length := by
      have := derList_length (m := m) (k := k); omega
    (derList m k)[r] = glue ((fiberList m k)[r]'(by omega)) ((fiberList m k)[r+1]) := by
  intro hr
  simp only [derList, List.getElem_zipWith, List.getElem_tail]

/-- Convenient description of the entries of `derList`. -/
lemma mem_derList_iff {s : Segment} :
    s ∈ derList m k ↔ ∃ r, ∃ (h : r + 1 < (fiberList m k).length),
      s = glue ((fiberList m k)[r]'(by omega)) ((fiberList m k)[r+1]) := by
  constructor
  · intro hs
    obtain ⟨r, hr, hrs⟩ := List.getElem_of_mem hs
    have hr' : r + 1 < (fiberList m k).length := by
      have := derList_length (m := m) (k := k); omega
    exact ⟨r, hr', by rw [← hrs, derList_getElem hr]⟩
  · rintro ⟨r, h, rfl⟩
    have hr : r < (derList m k).length := by
      have := derList_length (m := m) (k := k); omega
    rw [← derList_getElem hr]
    exact List.getElem_mem hr

lemma mem_der_iff {s : Segment} :
    s ∈ der m ↔ ∃ k, k ≤ maxDepth m ∧ s ∈ derList m k := by
  rw [der, Multiset.mem_sum]
  constructor
  · rintro ⟨k, hk, hs⟩
    rw [Finset.mem_range] at hk
    exact ⟨k, by omega, by simpa using hs⟩
  · rintro ⟨k, hk, hs⟩
    exact ⟨k, Finset.mem_range.mpr (by omega), by simpa using hs⟩

variable {r : ℕ}

/-- Endpoints of a derived segment. -/
lemma der_b (h : r + 1 < (fiberList m k).length) :
    (glue ((fiberList m k)[r]'(by omega)) ((fiberList m k)[r+1])).b
      = ((fiberList m k)[r]'(by omega)).b := glue_b _ _

lemma der_e (h : r + 1 < (fiberList m k).length) :
    (glue ((fiberList m k)[r]'(by omega)) ((fiberList m k)[r+1])).e
      = ((fiberList m k)[r+1]).e := by
  apply glue_e
  calc ((fiberList m k)[r]'(by omega)).b ≤ ((fiberList m k)[r+1]).b :=
        fiberList_b_mono h (by omega)
    _ ≤ ((fiberList m k)[r+1]).e := Segment.isValid _

/-- Equation (2.5) of the development [(2.4) in the paper]:
`e(Δ'ᵢ) ≤ e(Δᵢ)` — a derived segment ends no later than its source. -/
lemma der_e_le_source_e (h : r + 1 < (fiberList m k).length) :
    (glue ((fiberList m k)[r]'(by omega)) ((fiberList m k)[r+1])).e
      ≤ ((fiberList m k)[r]'(by omega)).e := by
  rw [der_e h]
  exact fiberList_e_anti h (by omega)

/-- The auxiliary estimate (2.7)/(eq: aux1): `←Δ'ᵢ ≪ Λ_{𝔡(i)}` — in fact already
`←Δᵢ ≪ Λ_{𝔡(i)}` together with `e(Δ'ᵢ) ≤ e(Δᵢ)`. -/
lemma lshift_der_ll_ladderSeg (h : r + 1 < (fiberList m k).length) :
    (glue ((fiberList m k)[r]'(by omega)) ((fiberList m k)[r+1])).lshift
      ≪ ladderSeg m k := by
  rw [lshift_ll_iff]
  have hsrc := mem_fiberList.mp (List.getElem_mem (by omega : r < (fiberList m k).length))
  have hnext := mem_fiberList.mp (List.getElem_mem h)
  constructor
  · rw [der_b h]
    exact b_le_ladderSeg_b hsrc.1 hsrc.2
  · rw [der_e h]
    exact e_le_ladderSeg_e hnext.1 hnext.2

/-! ## Lemma 2.2 and Corollary 2.3 -/

/-- **Lemma 2.2(1)** (`lem: id (1)`): nothing in `m` of depth `≥ k` lies strictly
between two consecutive entries of the depth-`k` fiber; in fact anything
strictly between has depth `< k`. -/
lemma depth_lt_of_between (h : r + 1 < (fiberList m k).length) {u : Segment}
    (hu : u ∈ m) (h₂ : (fiberList m k)[r+1] ⊂ u)
    (h₁ : u ⊂ (fiberList m k)[r]'(by omega)) :
    depth m u < k := by
  by_contra hge
  have hmem_r := mem_fiberList.mp (List.getElem_mem (by omega : r < (fiberList m k).length))
  have hmem_r1 := mem_fiberList.mp (List.getElem_mem h)
  obtain ⟨w, hwm, hw₂, hw₁, hwd⟩ := exists_between_of_depth_ge
    hmem_r.2 hmem_r1.2 hu h₂ h₁ (not_lt.mp hge)
  exact not_between_adjacent h hwm hwd hw₁ hw₂

/-- **Lemma 2.2(2)** (`lem: id (2)`): if `b(Δ_j) > b(Δᵢ)` and `e(Δ'ᵢ) < e(Δ_j)`
then `𝔡(j) < 𝔡(i)`. -/
lemma depth_lt_of_b_gt_of_der_e_lt (h : r + 1 < (fiberList m k).length) {u : Segment}
    (hu : u ∈ m)
    (hb : ((fiberList m k)[r]'(by omega)).b < u.b)
    (he : (glue ((fiberList m k)[r]'(by omega)) ((fiberList m k)[r+1])).e < u.e) :
    depth m u < k := by
  by_contra hge
  have hmem_r := mem_fiberList.mp (List.getElem_mem (by omega : r < (fiberList m k).length))
  have hmem_r1 := mem_fiberList.mp (List.getElem_mem h)
  rw [der_e h] at he
  -- `u ⊂ Δᵢ` by Lemma 2.1(2)
  have h₁ : u ⊂ (fiberList m k)[r]'(by omega) :=
    ssubset_of_b_lt_of_depth_le hu (by rw [hmem_r.2] at *; exact hb)
      (by rw [hmem_r.2]; exact not_lt.mp hge)
  -- `Δ_{i∨} ⊂ u` by Lemma 2.1(3)
  have h₂ : (fiberList m k)[r+1] ⊂ u :=
    ssubset_of_e_lt_of_depth_le hu (by exact he)
      (by rw [hmem_r1.2]; exact not_lt.mp hge)
  exact absurd (depth_lt_of_between h hu h₂ h₁) (by omega)

/-- **Lemma 2.2(3)** (`lem: id (3)`): if `b(Δ_j) ≥ b(Δᵢ)` and `e(Δ'ᵢ) ≤ e(Δ_j)`
then `𝔡(j) ≤ 𝔡(i)` — the weak-inequality companion of
`depth_lt_of_b_gt_of_der_e_lt`. -/
lemma depth_le_of_b_ge_of_der_e_le (h : r + 1 < (fiberList m k).length) {u : Segment}
    (hu : u ∈ m)
    (hb : ((fiberList m k)[r]'(by omega)).b ≤ u.b)
    (he : (glue ((fiberList m k)[r]'(by omega)) ((fiberList m k)[r+1])).e ≤ u.e) :
    depth m u ≤ k := by
  by_contra hgt
  have hmem_r := mem_fiberList.mp (List.getElem_mem (by omega : r < (fiberList m k).length))
  have hmem_r1 := mem_fiberList.mp (List.getElem_mem h)
  rw [der_e h] at he
  -- `u ⊂ Δᵢ` by Lemma 2.1(2a)
  have h₁ : u ⊂ (fiberList m k)[r]'(by omega) :=
    ssubset_of_b_le_of_depth_lt hu hb (by rw [hmem_r.2]; omega)
  -- `Δ_{i∨} ⊂ u` by Lemma 2.1(4)
  have h₂ : (fiberList m k)[r+1] ⊂ u :=
    ssubset_of_e_le_of_depth_lt hu he (by rw [hmem_r1.2]; omega)
  exact absurd (depth_lt_of_between h hu h₂ h₁) (by omega)

/-- **Corollary 2.3, second part** (`cor: ic`): if `Δ'ᵢ ≪ Δ'ⱼ` for two derived
segments, then the source depths satisfy `𝔡(j) < 𝔡(i)`.  Here: a derived
segment of the depth-`k` fiber `≪` a derived segment of the depth-`j` fiber
forces `j < k`. -/
lemma fiber_lt_of_der_ll {j t : ℕ} (hk : r + 1 < (fiberList m k).length)
    (hj : t + 1 < (fiberList m j).length)
    (hll : glue ((fiberList m k)[r]'(by omega)) ((fiberList m k)[r+1])
      ≪ glue ((fiberList m j)[t]'(by omega)) ((fiberList m j)[t+1])) :
    j < k := by
  have hmem_jt := mem_fiberList.mp (List.getElem_mem (by omega : t < (fiberList m j).length))
  have hb : ((fiberList m k)[r]'(by omega)).b < ((fiberList m j)[t]'(by omega)).b := by
    have := hll.1
    rwa [der_b hk, der_b hj] at this
  have he : (glue ((fiberList m k)[r]'(by omega)) ((fiberList m k)[r+1])).e
      < ((fiberList m j)[t]'(by omega)).e :=
    lt_of_lt_of_le hll.2 (der_e_le_source_e hj)
  have := depth_lt_of_b_gt_of_der_e_lt hk hmem_jt.1 hb he
  rw [hmem_jt.2] at this
  exact this

/-- **Corollary 2.3, first part**: `𝔡_{∂m} ≤ 𝔡_m` on derived segments: the
depth in `∂m` of a derived segment of the depth-`k` fiber is at most `k`. -/
lemma depth_der_le (hk : k ≤ maxDepth m) (h : r + 1 < (fiberList m k).length) :
    depth (der m) (glue ((fiberList m k)[r]'(by omega)) ((fiberList m k)[r+1])) ≤ k := by
  induction k using Nat.strong_induction_on generalizing r with
  | _ k ih =>
    rw [depth_eq]
    apply Finset.sup_le
    rintro ⟨u, hu⟩ -
    show depth (der m) u + 1 ≤ k
    rw [mem_above] at hu
    obtain ⟨hum, hull⟩ := hu
    obtain ⟨j, hjd, hjl⟩ := mem_der_iff.mp hum
    obtain ⟨t, ht, rfl⟩ := mem_derList_iff.mp hjl
    have hjk : j < k := fiber_lt_of_der_ll h ht hull
    have := ih j hjk (by omega) ht
    omega

end Derived
