import RSKStep.Defs.Depth
import RSKStep.Lemmas.Segment

/-!
# Lemmas: the depth function

**This file contains only proved lemmas** about `depth` and `maxDepth`
(defined in `RSKStep/Defs/Depth.lean`).  Nothing here needs to be trusted.

This file proves Lemma 2.1 of the paper (`Lemma \ref{lem: ib}`).
-/

open Segment
open scoped Segment

lemma mem_above {m : Multiset Segment} {s t : Segment} :
    t ∈ above m s ↔ t ∈ m ∧ s ≪ t := by
  simp [above]

lemma depth_eq (m : Multiset Segment) (s : Segment) :
    depth m s = (above m s).attach.sup (fun t => depth m t.1 + 1) := by
  rw [depth]

/-- If `s ≪ t` with `t ∈ m`, the depth strictly drops going up. -/
lemma depth_lt_of_ll {m : Multiset Segment} {s t : Segment}
    (ht : t ∈ m) (h : s ≪ t) : depth m t < depth m s := by
  have hmem : t ∈ above m s := mem_above.mpr ⟨ht, h⟩
  have hle : depth m t + 1 ≤ (above m s).attach.sup
      (fun t : {x // x ∈ above m s} => depth m t.1 + 1) :=
    Finset.le_sup (f := fun t : {x // x ∈ above m s} => depth m t.1 + 1)
      (Finset.mem_attach _ ⟨t, hmem⟩)
  rw [← depth_eq] at hle
  omega

/-- If nothing in `m` is `≪`-above `s`, then `depth m s = 0`. -/
lemma depth_eq_zero (m : Multiset Segment) (s : Segment)
    (h : ∀ t ∈ m, ¬ s ≪ t) : depth m s = 0 := by
  rw [depth_eq]
  have : above m s = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro t ht
    rw [mem_above] at ht
    exact h t ht.1 ht.2
  simp [this]

/-- If `depth m s > 0` then the sup is attained: there is `t ∈ m` with `s ≪ t`
and `depth m t = depth m s - 1`. -/
lemma exists_above_of_depth_pos {m : Multiset Segment} {s : Segment}
    (h : 0 < depth m s) : ∃ t ∈ m, s ≪ t ∧ depth m t + 1 = depth m s := by
  by_cases hne : (above m s).attach.Nonempty
  · obtain ⟨t, -, hval⟩ := Finset.exists_mem_eq_sup (above m s).attach hne
      (fun t : {x // x ∈ above m s} => depth m t.1 + 1)
    have hmem := t.2
    rw [mem_above] at hmem
    have hd : depth m s = depth m t.1 + 1 := by rw [depth_eq]; exact hval
    exact ⟨t.1, hmem.1, hmem.2, hd.symm⟩
  · exfalso
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [depth_eq, hne] at h
    simp at h

/-- Monotonicity: if everything `≪`-above `t` is also `≪`-above `s`,
then `depth m t ≤ depth m s`. -/
lemma depth_le_depth_of_above_subset {m : Multiset Segment} {s t : Segment}
    (h : ∀ x ∈ m, t ≪ x → s ≪ x) : depth m t ≤ depth m s := by
  rw [depth_eq m t, depth_eq m s]
  apply Finset.sup_le
  intro ⟨x, hx⟩ _
  rw [mem_above] at hx
  have hx' : x ∈ above m s := mem_above.mpr ⟨hx.1, h x hx.1 hx.2⟩
  exact Finset.le_sup (f := fun t : {x // x ∈ above m s} => depth m t.1 + 1)
    (Finset.mem_attach _ ⟨x, hx'⟩)

/-- **Lemma 2.1(1)**: for any `k < depth m s` there is `t ∈ m` with `s ≪ t`
and `depth m t = k`. -/
lemma exists_ll_of_lt_depth {m : Multiset Segment} {s : Segment} {k : ℕ}
    (hk : k < depth m s) : ∃ t ∈ m, s ≪ t ∧ depth m t = k := by
  induction hn : depth m s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    subst hn
    obtain ⟨t, htm, hll, hdt⟩ := exists_above_of_depth_pos (lt_of_le_of_lt (Nat.zero_le k) hk)
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ (hdt ▸ hk)) with he | hlt
    · exact ⟨t, htm, hll, he.symm⟩
    · obtain ⟨u, hum, hllu, hdu⟩ := ih (depth m t) (by omega) hlt rfl
      exact ⟨u, hum, ll_trans hll hllu, hdu⟩

/-- **Lemma 2.1(2)**: if `b(s) < b(t)`, `t ∈ m` and `depth m s ≤ depth m t`,
then `t ⊂ s`. -/
lemma ssubset_of_b_lt_of_depth_le {m : Multiset Segment} {s t : Segment}
    (ht : t ∈ m) (hb : s.b < t.b) (hd : depth m s ≤ depth m t) : t ⊂ s := by
  have hnll : ¬ s ≪ t := fun h => absurd hd (not_le.mpr (depth_lt_of_ll ht h))
  rw [ll_def] at hnll
  push Not at hnll
  exact ⟨⟨hb.le, hnll hb⟩, fun he => absurd hb (by rw [he]; omega)⟩

/-- If `b(s) = b(t)` and `e(s) ≤ e(t)` then `depth m t ≤ depth m s`. -/
lemma depth_le_of_b_eq_of_e_le {m : Multiset Segment} {s t : Segment}
    (hb : s.b = t.b) (he : s.e ≤ t.e) : depth m t ≤ depth m s :=
  depth_le_depth_of_above_subset fun x _ hx =>
    ⟨by rw [hb]; exact hx.1, lt_of_le_of_lt he hx.2⟩

/-- If `e(s) = e(t)` and `s.b ≤ t.b` then `depth m t ≤ depth m s`. -/
lemma depth_le_of_e_eq_of_b_le {m : Multiset Segment} {s t : Segment}
    (he : s.e = t.e) (hb : s.b ≤ t.b) : depth m t ≤ depth m s :=
  depth_le_depth_of_above_subset fun x _ hx =>
    ⟨lt_of_le_of_lt hb hx.1, by rw [he]; exact hx.2⟩

/-- **Lemma 2.1(2a)**: if `b(s) ≤ b(t)`, `t ∈ m` and `depth m s < depth m t`,
then `t ⊂ s`. -/
lemma ssubset_of_b_le_of_depth_lt {m : Multiset Segment} {s t : Segment}
    (ht : t ∈ m) (hb : s.b ≤ t.b) (hd : depth m s < depth m t) : t ⊂ s := by
  rcases lt_or_eq_of_le hb with hb' | hb'
  · exact ssubset_of_b_lt_of_depth_le ht hb' hd.le
  · have he : t.e ≤ s.e := by
      by_contra he
      exact absurd (depth_le_of_b_eq_of_e_le hb' (not_le.mp he).le) (not_le.mpr hd)
    refine ⟨⟨hb'.le, he⟩, fun heq => ?_⟩
    rw [heq] at hd
    exact lt_irrefl _ hd

/-- **Lemma 2.1(3)**: if `e(s) < e(t)`, `t ∈ m` and `depth m s ≤ depth m t`,
then `s ⊂ t`. -/
lemma ssubset_of_e_lt_of_depth_le {m : Multiset Segment} {s t : Segment}
    (ht : t ∈ m) (he : s.e < t.e) (hd : depth m s ≤ depth m t) : s ⊂ t := by
  have hnll : ¬ s ≪ t := fun h => absurd hd (not_le.mpr (depth_lt_of_ll ht h))
  rw [ll_def] at hnll
  push Not at hnll
  have hb : t.b ≤ s.b := by
    by_contra hb
    exact absurd he (not_lt.mpr (hnll (not_le.mp hb)))
  exact ⟨⟨hb, he.le⟩, fun heq => absurd he (by rw [heq]; omega)⟩

/-- **Lemma 2.1(4)**: if `e(s) ≤ e(t)`, `t ∈ m` and `depth m s < depth m t`,
then `s ⊂ t`. -/
lemma ssubset_of_e_le_of_depth_lt {m : Multiset Segment} {s t : Segment}
    (ht : t ∈ m) (he : s.e ≤ t.e) (hd : depth m s < depth m t) : s ⊂ t := by
  rcases lt_or_eq_of_le he with he' | he'
  · exact ssubset_of_e_lt_of_depth_le ht he' hd.le
  · have hb : t.b ≤ s.b := by
      by_contra hb
      exact absurd (depth_le_of_e_eq_of_b_le he' (not_le.mp hb).le) (not_le.mpr hd)
    refine ⟨⟨hb, he'.le⟩, fun heq => ?_⟩
    rw [heq] at hd
    exact lt_irrefl _ hd

/-- Segments of equal depth in `m` are nested. -/
lemma nested_of_depth_eq {m : Multiset Segment} {s t : Segment}
    (hs : s ∈ m) (ht : t ∈ m) (hd : depth m s = depth m t) :
    s ⊆ t ∨ t ⊆ s := by
  apply nested_of_not_ll
  · exact fun h => absurd hd (ne_of_gt (depth_lt_of_ll ht h))
  · exact fun h => absurd hd (ne_of_lt (depth_lt_of_ll hs h))

/-- **Lemma 2.1(6)**: if `depth m s₁ = depth m s₂ = k`, `s₂ ⊆ s₁`, and `u ∈ m`
satisfies `s₂ ⊂ u ⊂ s₁` and `depth m u ≥ k`, then there is `w ∈ m` with
`s₂ ⊂ w ⊂ s₁` and `depth m w = k`. -/
lemma exists_between_of_depth_ge {m : Multiset Segment} {s₁ s₂ u : Segment} {k : ℕ}
    (hd₁ : depth m s₁ = k) (hd₂ : depth m s₂ = k)
    (hu : u ∈ m) (hu₂ : s₂ ⊂ u) (hu₁ : u ⊂ s₁) (hdu : k ≤ depth m u) :
    ∃ w ∈ m, s₂ ⊂ w ∧ w ⊂ s₁ ∧ depth m w = k := by
  rcases eq_or_lt_of_le hdu with he | hlt
  · exact ⟨u, hu, hu₂, hu₁, he.symm⟩
  · obtain ⟨w, hwm, hllw, hdw⟩ := exists_ll_of_lt_depth hlt
    have hb : s₁.b < w.b := lt_of_le_of_lt hu₁.1.1 hllw.1
    have he' : s₂.e < w.e := lt_of_le_of_lt hu₂.1.2 hllw.2
    have hw₁ : w ⊂ s₁ := ssubset_of_b_lt_of_depth_le hwm hb (hd₁ ▸ hdw ▸ le_refl _)
    have hw₂ : s₂ ⊂ w := ssubset_of_e_lt_of_depth_le hwm he' (hd₂ ▸ hdw ▸ le_refl _)
    exact ⟨w, hwm, hw₂, hw₁, hdw⟩

/-!
## The depth `d(m)` of a multisegment
-/

lemma depth_le_maxDepth {m : Multiset Segment} {s : Segment} (hs : s ∈ m) :
    depth m s ≤ maxDepth m :=
  Finset.le_sup (Multiset.mem_toFinset.mpr hs)

lemma exists_depth_eq_maxDepth {m : Multiset Segment} (hm : m ≠ 0) :
    ∃ s ∈ m, depth m s = maxDepth m := by
  have hne : m.toFinset.Nonempty := by
    obtain ⟨s, hs⟩ := Multiset.exists_mem_of_ne_zero hm
    exact ⟨s, Multiset.mem_toFinset.mpr hs⟩
  obtain ⟨s, hs, hval⟩ := Finset.exists_mem_eq_sup m.toFinset hne (depth m)
  exact ⟨s, Multiset.mem_toFinset.mp hs, hval.symm⟩

/-- Every value `k ≤ d(m)` is attained by the depth function (`m ≠ 0`). -/
lemma exists_depth_eq {m : Multiset Segment} (hm : m ≠ 0) {k : ℕ}
    (hk : k ≤ maxDepth m) : ∃ s ∈ m, depth m s = k := by
  obtain ⟨s, hsm, hsd⟩ := exists_depth_eq_maxDepth hm
  rcases eq_or_lt_of_le hk with he | hlt
  · exact ⟨s, hsm, by omega⟩
  · obtain ⟨t, htm, -, hdt⟩ := exists_ll_of_lt_depth (m := m) (s := s) (k := k) (by omega)
    exact ⟨t, htm, hdt⟩
