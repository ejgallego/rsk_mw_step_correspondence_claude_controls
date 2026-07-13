import RSKStep.Defs.Ladder
import RSKStep.Lemmas.Depth

/-!
# Lemmas: ladders and domination

**This file contains only proved lemmas** about the definitions in
`RSKStep/Defs/Ladder.lean`.  Nothing here needs to be trusted.

The main result of this file is the characterization (2.5) of the paper:
`λ` dominates `m` iff for every `Δ ∈ m` (counted with its depth `r = 𝔡_m(Δ)`),
`r < |λ|` and `←Δ ≪ Δ_r`.
-/

open Segment
open scoped Segment

instance : IsTrans Segment (· ≪ ·) := ⟨fun _ _ _ => ll_trans⟩
instance : IsTrans Segment (fun a b => b ≪ a) := ⟨fun _ _ _ h₁ h₂ => ll_trans h₂ h₁⟩

/-! ## Standard form -/

lemma standardList_coe (l : Multiset Segment) :
    (standardList l : Multiset Segment) = l := by
  rw [standardList, Multiset.coe_reverse]
  exact Multiset.sort_eq l (· ≤ ·)

lemma standardList_length (l : Multiset Segment) :
    (standardList l).length = Multiset.card l := by
  rw [standardList, List.length_reverse, Multiset.length_sort]

lemma mem_standardList {l : Multiset Segment} {s : Segment} :
    s ∈ standardList l ↔ s ∈ l := by
  rw [standardList, List.mem_reverse, Multiset.mem_sort]

/-- `standardList` is antitone for the canonical linear order. -/
lemma standardList_anti {l : Multiset Segment} {i j : ℕ}
    (hj : j < (standardList l).length) (hij : i < j) :
    (standardList l)[j] ≤ (standardList l)[i]'(by omega) := by
  have hs : (l.sort (· ≤ ·)).Sorted (· ≤ ·) := Multiset.sort_sorted _ _
  have hlen : (standardList l).length = (l.sort (· ≤ ·)).length := by
    rw [standardList, List.length_reverse]
  simp only [standardList] at hj ⊢
  rw [List.getElem_reverse, List.getElem_reverse]
  apply List.pairwise_iff_getElem.mp hs
  rw [List.length_reverse] at hj
  omega

/-- If a list is sorted (ascending) for the canonical order, it is the sorted
enumeration of its own multiset. -/
lemma sort_coe_of_sorted {L : List Segment} (h : L.Sorted (· ≤ ·)) :
    (L : Multiset Segment).sort (· ≤ ·) = L := by
  apply List.eq_of_perm_of_sorted _ (Multiset.sort_sorted _ _) h
  rw [← Multiset.coe_eq_coe, Multiset.sort_eq]
  intro a b _ _ hab hba
  exact le_antisymm hab hba

/-- A `≪`-increasing list, reversed, is its multiset's `standardList`. -/
lemma standardList_of_chain {L : List Segment} (h : L.IsChain (· ≪ ·)) :
    standardList (L : Multiset Segment) = L.reverse := by
  rw [standardList, sort_coe_of_sorted]
  exact List.Pairwise.imp le_of_ll (List.isChain_iff_pairwise.mp h)

/-- A `≪`-decreasing list is its multiset's `standardList`. -/
lemma standardList_of_desc {L : List Segment} (h : L.IsChain (fun a b => b ≪ a)) :
    standardList (L : Multiset Segment) = L := by
  have h' : L.reverse.IsChain (· ≪ ·) := by
    rw [List.isChain_iff_pairwise] at h ⊢
    rw [List.pairwise_reverse]
    exact h
  have h'' := standardList_of_chain h'
  rw [List.reverse_reverse] at h''
  rwa [Multiset.coe_reverse] at h''

/-! ## Ladders -/

/-- A nonempty `≪`-increasing chain is a ladder. -/
lemma isLadder_of_chain {L : List Segment} (hne : L ≠ [])
    (h : L.IsChain (· ≪ ·)) : IsLadder (L : Multiset Segment) := by
  constructor
  · simpa using hne
  · rw [standardList_of_chain h, List.isChain_iff_pairwise, List.pairwise_reverse]
    exact List.isChain_iff_pairwise.mp h

/-- In a ladder, deeper standard-form entries are `≪`-smaller:
`Δ_j ≪ Δ_i` for `i < j`. -/
lemma standardList_ll {l : Multiset Segment} (hl : IsLadder l) {i j : ℕ}
    (hj : j < (standardList l).length) (hij : i < j) :
    (standardList l)[j] ≪ (standardList l)[i]'(by omega) := by
  have hp : (standardList l).Pairwise (fun a b => b ≪ a) :=
    List.isChain_iff_pairwise.mp hl.2
  exact List.pairwise_iff_getElem.mp hp i j _ hj hij

/-- The depth (within `l`) of the `i`-th standard-form entry of a ladder is at
least ... in fact for the (2.5) argument we only need: entries of any
`≪`-descending chain in `m` have depth at least their index. -/
lemma index_le_depth_of_desc {m : Multiset Segment} {L : List Segment}
    (hmem : ∀ s ∈ L, s ∈ m) (hchain : L.IsChain (fun a b => b ≪ a))
    {i : ℕ} (hi : i < L.length) : i ≤ depth m (L[i]) := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have hn : n < L.length := by omega
    have hll : L[n+1] ≪ L[n] :=
      List.pairwise_iff_getElem.mp (List.isChain_iff_pairwise.mp hchain) n (n+1) hn hi
        (by omega)
    have := depth_lt_of_ll (hmem _ (List.getElem_mem hn)) hll
    have := ih hn
    omega

/-- Extract from the depth function an `≪`-ascending chain in `m` above `s`
of length `depth m s`. -/
lemma exists_chain_of_depth (m : Multiset Segment) (s : Segment) :
    ∃ C : List Segment, (∀ t ∈ C, t ∈ m) ∧ (s :: C).IsChain (· ≪ ·) ∧
      C.length = depth m s := by
  induction hd : depth m s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    subst hd
    rcases Nat.eq_zero_or_pos (depth m s) with hz | hpos
    · exact ⟨[], by simp, by simp, by simp [hz]⟩
    · obtain ⟨t, htm, hll, htd⟩ := exists_above_of_depth_pos hpos
      obtain ⟨C, hCm, hCchain, hClen⟩ := ih (depth m t) (by omega) t rfl
      refine ⟨t :: C, ?_, ?_, by simp [hClen]; omega⟩
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact htm
        · exact hCm u hu
      · rw [List.isChain_cons_cons]
        exact ⟨hll, hCchain⟩

/-- A list of distinct elements of `m` gives a sub-multiset of `m`. -/
lemma coe_le_of_nodup_of_mem {m : Multiset Segment} {L : List Segment}
    (hnd : L.Nodup) (hmem : ∀ s ∈ L, s ∈ m) : (L : Multiset Segment) ≤ m := by
  rw [Multiset.le_iff_count]
  intro a
  rw [Multiset.coe_count]
  by_cases ha : a ∈ L
  · calc L.count a ≤ 1 := List.nodup_iff_count_le_one.mp hnd a
      _ ≤ m.count a := Multiset.one_le_count_iff_mem.mpr (hmem a ha)
  · rw [List.count_eq_zero_of_not_mem ha]
    exact Nat.zero_le _

/-! ## Domination -/

/-- **Characterization (2.5)**: a ladder `l` dominates `m` iff for every
segment `Δ` of `m`, with `r = 𝔡_m(Δ)`, we have `r < |l|` and `←Δ ≪ Δ_r` where
`Δ_r` is the depth-`r` entry of the standard form of `l`. -/
theorem dominates_iff {l m : Multiset Segment} (hl : IsLadder l) :
    Dominates l m ↔
      ∀ s ∈ m, ∃ h : depth m s < (standardList l).length,
        s.lshift ≪ (standardList l)[depth m s] := by
  constructor
  · -- extract a ladder sub-multisegment realizing the depth of `s`
    intro hdom s hs
    obtain ⟨C, hCm, hCchain, hClen⟩ := exists_chain_of_depth m s
    set L := s :: C with hL
    have hLchain : L.IsChain (· ≪ ·) := hCchain
    have hLpair : L.Pairwise (· ≪ ·) := List.isChain_iff_pairwise.mp hLchain
    have hLnd : L.Nodup := hLpair.imp (fun h => ne_of_ll h)
    have hLmem : ∀ t ∈ L, t ∈ m := by
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact hs
      · exact hCm t ht
    have hle : (L : Multiset Segment) ≤ m := coe_le_of_nodup_of_mem hLnd hLmem
    have hlad : IsLadder (L : Multiset Segment) :=
      isLadder_of_chain (by simp [hL]) hLchain
    obtain ⟨hcard, hij⟩ := hdom _ hle hlad
    have hstd : standardList (L : Multiset Segment) = L.reverse :=
      standardList_of_chain hLchain
    have hlenL : L.length = depth m s + 1 := by simp [hL, hClen]
    have hstdlen : (standardList (L : Multiset Segment)).length = depth m s + 1 := by
      rw [hstd, List.length_reverse, hlenL]
    have hcard' : depth m s < (standardList l).length := by
      rw [standardList_length]
      have : Multiset.card (L : Multiset Segment) = depth m s + 1 := by
        rw [Multiset.coe_card, hlenL]
      omega
    refine ⟨hcard', ?_⟩
    have hidx : depth m s < (standardList (L : Multiset Segment)).length := by omega
    have := hij (depth m s) hidx hcard'
    have hgetrev : (standardList (L : Multiset Segment))[depth m s]'hidx = s := by
      simp only [hstd, List.getElem_reverse]
      have h0 : L.length - 1 - depth m s = 0 := by omega
      simp only [h0]
      rfl
    rwa [hgetrev] at this
  · -- conversely, dominate an arbitrary ladder sub-multisegment
    intro hall l' hle hl'
    constructor
    · -- length: the deepest entry of `l'` has depth ≥ card l' - 1 in `m`
      rcases Nat.eq_zero_or_pos (Multiset.card l') with hz | hpos
      · omega
      · set q := Multiset.card l' - 1 with hq
        have hlen' : (standardList l').length = Multiset.card l' := standardList_length l'
        have hqlt : q < (standardList l').length := by omega
        have hmem : (standardList l')[q] ∈ m := by
          apply Multiset.subset_of_le hle
          exact mem_standardList.mp (List.getElem_mem hqlt)
        have hdge : q ≤ depth m ((standardList l')[q]) := by
          apply index_le_depth_of_desc (m := m) (L := standardList l')
          · intro t ht
            exact Multiset.subset_of_le hle ((standardList_coe l') ▸ Multiset.mem_coe.mpr ht)
          · exact hl'.2
        obtain ⟨hlt, -⟩ := hall _ hmem
        rw [standardList_length] at hlt
        omega
    · intro i h₂ h₁
      have hmem : (standardList l')[i] ∈ m := by
        apply Multiset.subset_of_le hle
        exact mem_standardList.mp (List.getElem_mem h₂)
      have hdge : i ≤ depth m ((standardList l')[i]) := by
        apply index_le_depth_of_desc (m := m) (L := standardList l')
        · intro t ht
          exact Multiset.subset_of_le hle ((standardList_coe l') ▸ Multiset.mem_coe.mpr ht)
        · exact hl'.2
      obtain ⟨hlt, hll⟩ := hall _ hmem
      rcases eq_or_lt_of_le hdge with he | hlt'
      · simp only [← he] at hll
        exact hll
      · exact ll_trans hll (standardList_ll hl hlt hlt')
