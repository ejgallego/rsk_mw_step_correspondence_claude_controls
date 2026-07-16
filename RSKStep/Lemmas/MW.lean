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

/-! ## The greedy leading list

The lemmas of this section certify `leadingList` against the (audited)
predicate `IsLeading`: the entries of `leadingList m` are exactly the leading
segments of `m` (`isLeading_iff_mem_leadingList`), consecutive entries are
greedy successors (`leadingList_isChain`), and the begins increase by one from
`min 𝔪` (`leadingList_getElem_b`). -/

section LeadingList

variable {m : Multiset Segment} {s t : Segment}

/-- The greedy successor is a candidate: it lies in `m`, is `≪`-above, and
begins one later. -/
lemma nextLeading?_mem (h : nextLeading? m s = some t) :
    t ∈ m ∧ s ≪ t ∧ t.b = s.b + 1 := by
  have := Finset.mem_of_max h
  rwa [Finset.mem_filter, Multiset.mem_toFinset] at this

/-- The greedy successor has minimal end among the candidates. -/
lemma nextLeading?_e_min (h : nextLeading? m s = some t) :
    ∀ u ∈ m, s ≪ u → u.b = s.b + 1 → t.e ≤ u.e := by
  intro u hum hll hb
  have hle : (u : WithBot Segment) ≤ nextLeading? m s :=
    Finset.le_max (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hum, hll, hb⟩)
  rw [show nextLeading? m s = (t : WithBot Segment) from h] at hle
  have hut : u ≤ t := by simpa using hle
  have htb := (nextLeading?_mem h).2.2
  rw [le_def] at hut
  omega

/-- Completeness: a candidate of minimal end *is* the greedy successor. -/
lemma nextLeading?_eq_some (htm : t ∈ m) (hll : s ≪ t) (hb : t.b = s.b + 1)
    (hmin : ∀ u ∈ m, s ≪ u → u.b = s.b + 1 → t.e ≤ u.e) :
    nextLeading? m s = some t := by
  have htmem : t ∈ m.toFinset.filter (fun u => s ≪ u ∧ u.b = s.b + 1) :=
    Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr htm, hll, hb⟩
  obtain ⟨w, hw⟩ := Finset.max_of_mem htmem
  have hwmem := Finset.mem_of_max hw
  rw [Finset.mem_filter, Multiset.mem_toFinset] at hwmem
  have hle : (t : WithBot Segment) ≤ nextLeading? m s := Finset.le_max htmem
  rw [show nextLeading? m s = (w : WithBot Segment) from hw] at hle
  have htw : t ≤ w := by simpa using hle
  have hwe : t.e ≤ w.e := hmin w hwmem.1 hwmem.2.1 hwmem.2.2
  have hwb : w.b = s.b + 1 := hwmem.2.2
  rw [le_def] at htw
  have hwt : w = t := by ext <;> omega
  rw [← hwt]
  exact hw

/-- There is no greedy successor iff there is no candidate. -/
lemma nextLeading?_eq_none_iff :
    nextLeading? m s = none ↔ ∀ u ∈ m, s ≪ u → u.b ≠ s.b + 1 := by
  constructor
  · intro h u hum hll hb
    have hle : (u : WithBot Segment) ≤ nextLeading? m s :=
      Finset.le_max (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hum, hll, hb⟩)
    rw [h] at hle
    exact WithBot.not_coe_le_bot u hle
  · intro h
    cases hn : nextLeading? m s with
    | none => rfl
    | some t =>
      have hmem := nextLeading?_mem hn
      exact absurd hmem.2.2 (h t hmem.1 hmem.2.1)

/-- The first leading segment lies in `m` and begins at `min 𝔪`. -/
lemma firstLeading?_mem (h : firstLeading? m = some s) :
    s ∈ m ∧ s.b = minB m := by
  have := Finset.mem_of_max h
  rwa [Finset.mem_filter, Multiset.mem_toFinset] at this

/-- The first leading segment has minimal end among segments beginning at
`min 𝔪`. -/
lemma firstLeading?_e_min (h : firstLeading? m = some s) :
    ∀ u ∈ m, u.b = minB m → s.e ≤ u.e := by
  intro u hum hb
  have hle : (u : WithBot Segment) ≤ firstLeading? m :=
    Finset.le_max (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hum, hb⟩)
  rw [show firstLeading? m = (s : WithBot Segment) from h] at hle
  have hus : u ≤ s := by simpa using hle
  have hsb := (firstLeading?_mem h).2
  rw [le_def] at hus
  omega

/-- Completeness: a segment beginning at `min 𝔪` with minimal end *is* the
first leading segment. -/
lemma firstLeading?_eq_some (hsm : s ∈ m) (hb : s.b = minB m)
    (hmin : ∀ u ∈ m, u.b = minB m → s.e ≤ u.e) :
    firstLeading? m = some s := by
  have hsmem : s ∈ m.toFinset.filter (fun u => u.b = minB m) :=
    Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hsm, hb⟩
  obtain ⟨w, hw⟩ := Finset.max_of_mem hsmem
  have hwmem := Finset.mem_of_max hw
  rw [Finset.mem_filter, Multiset.mem_toFinset] at hwmem
  have hle : (s : WithBot Segment) ≤ firstLeading? m := Finset.le_max hsmem
  rw [show firstLeading? m = (w : WithBot Segment) from hw] at hle
  have hsw : s ≤ w := by simpa using hle
  have hwe : s.e ≤ w.e := hmin w hwmem.1 hwmem.2
  have hwb : w.b = minB m := hwmem.2
  rw [le_def] at hsw
  have hws : w = s := by ext <;> omega
  rw [← hws]
  exact hw

/-- Unfolding `leadingListFrom` when the greedy recursion stops. -/
lemma leadingListFrom_of_none (h : nextLeading? m s = none) :
    leadingListFrom m s = [s] := by
  rw [leadingListFrom.eq_def]
  split
  · rfl
  · rename_i t h'; rw [h'] at h; cases h

/-- Unfolding `leadingListFrom` along a greedy step. -/
lemma leadingListFrom_of_some (h : nextLeading? m s = some t) :
    leadingListFrom m s = s :: leadingListFrom m t := by
  rw [leadingListFrom.eq_def]
  split
  · rename_i h'; rw [h'] at h; cases h
  · rename_i t' h'; rw [h'] at h; injection h with h; rw [h]

/-- `leadingListFrom m s` starts at `s`. -/
lemma leadingListFrom_head? (m : Multiset Segment) (s : Segment) :
    (leadingListFrom m s).head? = some s := by
  cases h : nextLeading? m s with
  | none => rw [leadingListFrom_of_none h]; rfl
  | some t => rw [leadingListFrom_of_some h]; rfl

lemma self_mem_leadingListFrom (m : Multiset Segment) (s : Segment) :
    s ∈ leadingListFrom m s := by
  cases h : nextLeading? m s with
  | none => rw [leadingListFrom_of_none h]; exact List.mem_singleton_self s
  | some t => rw [leadingListFrom_of_some h]; exact List.mem_cons_self ..

/-- If `s` occurs in a greedy list, so does its greedy successor. -/
lemma next_mem_leadingListFrom {u : Segment} (h : nextLeading? m s = some t) :
    s ∈ leadingListFrom m u → t ∈ leadingListFrom m u := by
  induction u using leadingListFrom.induct m with
  | case1 u hnone =>
    intro hs
    rw [leadingListFrom_of_none hnone, List.mem_singleton] at hs
    subst hs
    rw [h] at hnone
    cases hnone
  | case2 u v hsome ih =>
    intro hs
    rw [leadingListFrom_of_some hsome] at hs ⊢
    rcases List.mem_cons.mp hs with rfl | hs'
    · rw [h] at hsome
      injection hsome with hv
      subst hv
      exact List.mem_cons_of_mem _ (self_mem_leadingListFrom m t)
    · exact List.mem_cons_of_mem _ (ih hs')

/-- Every entry of a greedy list started at a leading segment is leading. -/
lemma isLeading_of_mem_leadingListFrom {u : Segment} :
    IsLeading m u → ∀ s ∈ leadingListFrom m u, IsLeading m s := by
  induction u using leadingListFrom.induct m with
  | case1 u hnone =>
    intro hu s hs
    rw [leadingListFrom_of_none hnone, List.mem_singleton] at hs
    exact hs ▸ hu
  | case2 u v hsome ih =>
    intro hu s hs
    rw [leadingListFrom_of_some hsome] at hs
    rcases List.mem_cons.mp hs with rfl | hs'
    · exact hu
    · have hmem := nextLeading?_mem hsome
      exact ih (.step hu hmem.1 hmem.2.1 hmem.2.2 (nextLeading?_e_min hsome))
        s hs'

/-- Soundness: every leading segment occurs in `leadingList m`. -/
lemma mem_leadingList_of_isLeading (hs : IsLeading m s) :
    s ∈ leadingList m := by
  induction hs with
  | base hsm hb hmin =>
    rename_i s
    rw [leadingList, firstLeading?_eq_some hsm hb hmin, Option.elim_some]
    exact self_mem_leadingListFrom m s
  | step hs' htm hll hb hmin ih =>
    rename_i s t
    have hnext : nextLeading? m s = some t := nextLeading?_eq_some htm hll hb hmin
    rw [leadingList] at ih ⊢
    cases hf : firstLeading? m with
    | none => rw [hf, Option.elim_none] at ih; cases ih
    | some u =>
      rw [hf, Option.elim_some] at ih
      rw [Option.elim_some]
      exact next_mem_leadingListFrom hnext ih

/-- Completeness: every entry of `leadingList m` is a leading segment. -/
lemma isLeading_of_mem_leadingList (hs : s ∈ leadingList m) :
    IsLeading m s := by
  rw [leadingList] at hs
  cases hf : firstLeading? m with
  | none => rw [hf, Option.elim_none] at hs; cases hs
  | some u =>
    rw [hf, Option.elim_some] at hs
    have hu := firstLeading?_mem hf
    exact isLeading_of_mem_leadingListFrom
      (.base hu.1 hu.2 (firstLeading?_e_min hf)) s hs

/-- **The greedy list is correct**: its entries are exactly the leading
segments of `m` in the sense of the audited predicate `IsLeading`. -/
theorem isLeading_iff_mem_leadingList :
    IsLeading m s ↔ s ∈ leadingList m :=
  ⟨mem_leadingList_of_isLeading, isLeading_of_mem_leadingList⟩

lemma leadingList_ne_nil (hm : m ≠ 0) : leadingList m ≠ [] := by
  obtain ⟨s, hs⟩ := exists_isLeading hm
  intro h
  have := mem_leadingList_of_isLeading hs
  rw [h] at this
  exact List.not_mem_nil this

/-- Along a greedy list, each entry is followed by its greedy successor. -/
lemma leadingListFrom_isChain (m : Multiset Segment) (u : Segment) :
    List.IsChain (fun a b => nextLeading? m a = some b) (leadingListFrom m u) := by
  induction u using leadingListFrom.induct m with
  | case1 u hnone =>
    rw [leadingListFrom_of_none hnone]
    exact List.isChain_singleton u
  | case2 u v hsome ih =>
    rw [leadingListFrom_of_some hsome]
    refine List.IsChain.cons ih fun b hb => ?_
    rw [leadingListFrom_head? m v, Option.mem_some_iff] at hb
    rw [← hb]
    exact hsome

/-- **Successor along `I*` is list successor**: consecutive entries of
`leadingList m` are greedy successors. -/
lemma leadingList_isChain (m : Multiset Segment) :
    List.IsChain (fun a b => nextLeading? m a = some b) (leadingList m) := by
  rw [leadingList]
  cases hf : firstLeading? m with
  | none => rw [Option.elim_none]; exact List.isChain_nil
  | some u => rw [Option.elim_some]; exact leadingListFrom_isChain m u

/-- The head of `leadingList m` is the first leading segment. -/
lemma leadingList_head? (h : firstLeading? m = some s) :
    (leadingList m).head? = some s := by
  rw [leadingList, h, Option.elim_some]
  exact leadingListFrom_head? m s

/-- The begins along the leading list increase by one from `min 𝔪`:
`b(Δ_{i_{j+1}}) = min 𝔪 + j`. -/
lemma leadingList_getElem_b {j : ℕ} (hj : j < (leadingList m).length) :
    (leadingList m)[j].b = minB m + j := by
  induction j with
  | zero =>
    cases hf : firstLeading? m with
    | none =>
      rw [leadingList, hf, Option.elim_none] at hj
      cases hj
    | some u =>
      have hhead := leadingList_head? hf
      rw [List.head?_eq_some_iff] at hhead
      obtain ⟨l, hl⟩ := hhead
      simp only [hl, List.getElem_cons_zero, (firstLeading?_mem hf).2,
        Nat.cast_zero, add_zero]
  | succ j ih =>
    have hj' : j < (leadingList m).length := by omega
    have hchain := (leadingList_isChain m).getElem j (by omega)
    have hb := (nextLeading?_mem hchain).2.2
    rw [hb, ih hj']
    push_cast
    ring

end LeadingList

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
    push Not at hcon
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
    push Not at hcon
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

/-! ## Distinguished positions and the sharp index (§3.2)

The lemmas of this section certify `sharpPos` and `sharpDer` against their
paper description: the sharp position is in range with the required begin and
is the *last* such position (`sharpPos_spec`), its entry has minimal end
(`sharpPos_e_min`), it is a distinguished position
(`distinguishedPos_sharpPos`), and — for a leading segment, under the
standing hypothesis — it is not the last position of its fiber
(`sharpPos_add_one_lt_length`, via Proposition 3.3(1)), so that `sharpDer`
is a genuine derived segment (`sharpDer_mem_der`) beginning at `b(s)`
(`sharpDer_b`, the paper's equation `eq: dist`) with end at most `e(s)`
(`sharpDer_e_le`). -/

section Sharp

variable {m : Multiset Segment} {k : ℕ} {a : ℤ}

/-- Specification of `sharpPos`: if some fiber entry begins at `a`, then the
sharp position is in range, its entry begins at `a`, and it is the last such
position. -/
lemma sharpPos_spec {r₀ : ℕ} (hr₀ : r₀ < (fiberList m k).length)
    (ha : ((fiberList m k)[r₀]).b = a) :
    ∃ h : sharpPos m k a < (fiberList m k).length,
      ((fiberList m k)[sharpPos m k a]'h).b = a ∧ r₀ ≤ sharpPos m k a := by
  set F := (Finset.range (fiberList m k).length).filter
    (fun r => ((fiberList m k)[r]?).map Segment.b = some a) with hF
  have hr₀F : r₀ ∈ F := by
    rw [hF, Finset.mem_filter, Finset.mem_range]
    exact ⟨hr₀, by rw [List.getElem?_eq_getElem hr₀, Option.map_some, ha]⟩
  obtain ⟨w, hw⟩ := Finset.max_of_mem hr₀F
  have hsharp : sharpPos m k a = w := by
    rw [sharpPos, ← hF, hw, WithBot.unbotD_coe]
  have hwF := Finset.mem_of_max hw
  rw [hF, Finset.mem_filter, Finset.mem_range] at hwF
  obtain ⟨hwlt, hwb⟩ := hwF
  rw [List.getElem?_eq_getElem hwlt, Option.map_some, Option.some_inj] at hwb
  have hle : (r₀ : WithBot ℕ) ≤ F.max := Finset.le_max hr₀F
  rw [hw] at hle
  have hr₀w : r₀ ≤ w := WithBot.coe_le_coe.mp hle
  exact hsharp ▸ ⟨hwlt, hwb, hr₀w⟩

/-- The entry at the sharp position has minimal end among the fiber entries
beginning at `a`. -/
lemma sharpPos_e_min {r₀ : ℕ} (hr₀ : r₀ < (fiberList m k).length)
    (ha : ((fiberList m k)[r₀]).b = a) :
    ∃ h : sharpPos m k a < (fiberList m k).length,
      ((fiberList m k)[sharpPos m k a]'h).e ≤ ((fiberList m k)[r₀]).e := by
  obtain ⟨h, -, hle⟩ := sharpPos_spec hr₀ ha
  exact ⟨h, fiberList_e_anti h hle⟩

/-- The sharp position is a distinguished position. -/
lemma distinguishedPos_sharpPos {r₀ : ℕ} (hr₀ : r₀ < (fiberList m k).length)
    (ha : ((fiberList m k)[r₀]).b = a) :
    DistinguishedPos m k (sharpPos m k a) := by
  obtain ⟨h, hb, -⟩ := sharpPos_spec hr₀ ha
  constructor
  · rw [List.getElem?_eq_getElem h]
    exact Option.some_ne_none _
  · intro heq
    by_cases hlt : sharpPos m k a + 1 < (fiberList m k).length
    · -- if the next entry were equal, its begin would also be `a`,
      -- contradicting maximality of the sharp position
      rw [List.getElem?_eq_getElem h, List.getElem?_eq_getElem hlt,
        Option.some_inj] at heq
      have hb' : ((fiberList m k)[sharpPos m k a + 1]).b = a := by
        rw [← heq, hb]
      obtain ⟨-, -, hle⟩ := sharpPos_spec hlt hb'
      omega
    · rw [List.getElem?_eq_getElem h, List.getElem?_eq_none (by omega)] at heq
      cases heq

/-- Under the standing hypothesis, the sharp position of a leading segment is
not the last position of its fiber — Proposition 3.3(1) in position form. -/
lemma sharpPos_add_one_lt_length (hmin : minB m < minB (ell m)) {s : Segment}
    (hs : IsLeading m s) :
    sharpPos m (depth m s) s.b + 1 < (fiberList m (depth m s)).length := by
  obtain ⟨t, htm, htb, htd⟩ := exists_b_gt_of_isLeading hmin hs
  have hsmem : s ∈ fiberList m (depth m s) := mem_fiberList.mpr ⟨hs.mem, rfl⟩
  obtain ⟨p, hp, hps⟩ := List.getElem_of_mem hsmem
  have htmem : t ∈ fiberList m (depth m s) := mem_fiberList.mpr ⟨htm, htd⟩
  obtain ⟨q, hq, hqt⟩ := List.getElem_of_mem htmem
  obtain ⟨hlt, hb, -⟩ := sharpPos_spec hp (by rw [hps])
  -- the position `q` of `t` lies strictly after the sharp position,
  -- since begins ascend along the fiber and `b(t) > b(s)`
  have hshq : sharpPos m (depth m s) s.b < q := by
    by_contra hle
    have hmono := fiberList_b_mono hlt (not_lt.mp hle)
    rw [hqt, hb] at hmono
    omega
  omega

/-- `b(Δ'_{i#}) = b(Δᵢ)` — the begin part of the paper's equation
`eq: dist`. -/
lemma sharpDer_b (hmin : minB m < minB (ell m)) {s : Segment}
    (hs : IsLeading m s) : (sharpDer m s).b = s.b := by
  have h2 := sharpPos_add_one_lt_length hmin hs
  have hsmem : s ∈ fiberList m (depth m s) := mem_fiberList.mpr ⟨hs.mem, rfl⟩
  obtain ⟨p, hp, hps⟩ := List.getElem_of_mem hsmem
  obtain ⟨hlt, hb, -⟩ := sharpPos_spec hp (by rw [hps])
  rw [sharpDer, List.getD_eq_getElem _ _ hlt, List.getD_eq_getElem _ _ h2]
  exact hb

/-- `Δ'_{i#}` is a segment of the derived multisegment (`I_# ⊂ I'`). -/
lemma sharpDer_mem_der (hmin : minB m < minB (ell m)) {s : Segment}
    (hs : IsLeading m s) : sharpDer m s ∈ der m := by
  have h2 := sharpPos_add_one_lt_length hmin hs
  rw [mem_der_iff]
  refine ⟨depth m s, depth_le_maxDepth hs.mem, ?_⟩
  rw [mem_derList_iff]
  refine ⟨sharpPos m (depth m s) s.b, h2, ?_⟩
  rw [sharpDer, List.getD_eq_getElem _ _ (by omega : sharpPos m (depth m s) s.b
    < (fiberList m (depth m s)).length), List.getD_eq_getElem _ _ h2]

/-- `e(Δ'_{i#}) ≤ e(Δᵢ)`: the sharp derived segment ends no later than its
leading segment (via equation (2.4) and the minimality of the sharp entry's
end). -/
lemma sharpDer_e_le (hmin : minB m < minB (ell m)) {s : Segment}
    (hs : IsLeading m s) : (sharpDer m s).e ≤ s.e := by
  have h2 := sharpPos_add_one_lt_length hmin hs
  have hsmem : s ∈ fiberList m (depth m s) := mem_fiberList.mpr ⟨hs.mem, rfl⟩
  obtain ⟨p, hp, hps⟩ := List.getElem_of_mem hsmem
  obtain ⟨hlt, hemin⟩ := sharpPos_e_min hp (by rw [hps])
  calc (sharpDer m s).e
      ≤ ((fiberList m (depth m s))[sharpPos m (depth m s) s.b]'hlt).e := by
        rw [sharpDer, List.getD_eq_getElem _ _ hlt, List.getD_eq_getElem _ _ h2]
        exact der_e_le_source_e h2
    _ ≤ s.e := by rw [hps] at hemin; exact hemin

end Sharp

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
