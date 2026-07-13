import RSKStep.Defs.Segment

/-!
# Lemmas: segments

**This file contains only proved lemmas** about the definitions in
`RSKStep/Defs/Segment.lean`.  Nothing here needs to be trusted: every
statement is checked by Lean against the definitions.
-/

namespace Segment

/-- Pretty-printing for `#eval` output: display a segment as `[b,e]`.
Display-only — no statement can depend on this. -/
instance : Repr Segment where
  reprPrec s _ := s!"[{s.b},{s.e}]"

/-! ## Definitional restatements (all proved by `rfl` — zero trust cost) -/

lemma ll_def {s t : Segment} : s ≪ t ↔ s.b < t.b ∧ s.e < t.e := Iff.rfl

lemma subset_def {s t : Segment} : s ⊆ t ↔ t.b ≤ s.b ∧ s.e ≤ t.e := Iff.rfl

lemma ssubset_def {s t : Segment} : s ⊂ t ↔ s ⊆ t ∧ s ≠ t := Iff.rfl

lemma le_def {s t : Segment} : s ≤ t ↔ s.b < t.b ∨ (s.b = t.b ∧ t.e ≤ s.e) := Iff.rfl

lemma lt_def {s t : Segment} : s < t ↔ s.b < t.b ∨ (s.b = t.b ∧ t.e < s.e) := Iff.rfl

@[simp] lemma lshift_b (s : Segment) : s.lshift.b = s.b - 1 := rfl

@[simp] lemma lshift_e (s : Segment) : s.lshift.e = s.e - 1 := rfl

@[simp] lemma glue_b (s t : Segment) : (glue s t).b = s.b := rfl

/-! ## The order `≪` -/

lemma ll_irrefl (s : Segment) : ¬ s ≪ s := fun h => lt_irrefl _ h.1

lemma ll_trans {s t u : Segment} (h₁ : s ≪ t) (h₂ : t ≪ u) : s ≪ u :=
  ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩

lemma ll_asymm {s t : Segment} (h : s ≪ t) : ¬ t ≪ s :=
  fun h' => lt_irrefl _ (h.1.trans h'.1)

lemma ne_of_ll {s t : Segment} (h : s ≪ t) : s ≠ t :=
  fun he => ll_irrefl s (he ▸ h)

lemma subset_rfl {s : Segment} : s ⊆ s := ⟨le_refl _, le_refl _⟩

lemma subset_trans {s t u : Segment} (h₁ : s ⊆ t) (h₂ : t ⊆ u) : s ⊆ u :=
  ⟨h₂.1.trans h₁.1, h₁.2.trans h₂.2⟩

lemma subset_antisymm {s t : Segment} (h₁ : s ⊆ t) (h₂ : t ⊆ s) : s = t :=
  Segment.ext (le_antisymm h₂.1 h₁.1) (le_antisymm h₁.2 h₂.2)

lemma ssubset_of_ssubset_of_subset {s t u : Segment} (h₁ : s ⊂ t) (h₂ : t ⊆ u) : s ⊂ u :=
  ⟨subset_trans h₁.1 h₂, fun he => h₁.2 (subset_antisymm h₁.1 (he ▸ h₂))⟩

lemma ssubset_of_subset_of_ssubset {s t u : Segment} (h₁ : s ⊆ t) (h₂ : t ⊂ u) : s ⊂ u :=
  ⟨subset_trans h₁ h₂.1, fun he => h₂.2 (subset_antisymm h₂.1 (he ▸ h₁))⟩

/-- Two segments that are `≪`-incomparable are nested. -/
lemma nested_of_not_ll {s t : Segment} (h₁ : ¬ s ≪ t) (h₂ : ¬ t ≪ s) :
    s ⊆ t ∨ t ⊆ s := by
  rw [ll_def] at h₁ h₂
  push_neg at h₁ h₂
  rcases lt_or_ge s.b t.b with hb | hb
  · exact Or.inr ⟨hb.le, h₁ hb⟩
  · rcases lt_or_ge t.b s.b with hb' | hb'
    · exact Or.inl ⟨hb'.le, h₂ hb'⟩
    · rcases le_total s.e t.e with he | he
      · exact Or.inl ⟨hb, he⟩
      · exact Or.inr ⟨hb', he⟩

/-- `←Δ ≪ Δ'` iff both endpoints of `Δ` are `≤` those of `Δ'`. -/
lemma lshift_ll_iff {s t : Segment} : s.lshift ≪ t ↔ s.b ≤ t.b ∧ s.e ≤ t.e := by
  simp only [ll_def, lshift_b, lshift_e]
  omega

lemma b_le_b_of_le {s t : Segment} (h : s ≤ t) : s.b ≤ t.b := by
  rw [le_def] at h; omega

/-- Among nested segments, the linear order refines reverse containment:
if `s ≤ t` and the two are nested, the earlier one contains the later one. -/
lemma subset_of_le_of_nested {s t : Segment} (h : s ≤ t) (hn : s ⊆ t ∨ t ⊆ s) :
    t ⊆ s := by
  rcases hn with hn | hn
  · rw [le_def] at h
    rcases h with h | h
    · exact absurd hn.1 (by omega)
    · exact ⟨h.1.le, h.2⟩
  · exact hn

/-- Strict containment implies strict inequality in the linear order
(the bigger segment comes first). -/
lemma lt_of_ssubset {s t : Segment} (h : s ⊂ t) : t < s := by
  obtain ⟨⟨hb, he⟩, hne⟩ := h
  rw [lt_def]
  rcases lt_or_eq_of_le hb with hb' | hb'
  · exact Or.inl hb'
  · refine Or.inr ⟨hb', lt_of_le_of_ne he ?_⟩
    intro he'
    exact hne (Segment.ext hb'.symm he')

lemma le_of_ll {s t : Segment} (h : s ≪ t) : s ≤ t := Or.inl h.1

lemma glue_e {s t : Segment} (h : s.b ≤ t.e) : (glue s t).e = t.e :=
  max_eq_right h

/-- In the genuine case, gluing a nested pair `t ⊆ s` produces `[b(s), e(t)] ⊆ s`. -/
lemma glue_subset {s t : Segment} (h : t ⊆ s) : glue s t ⊆ s :=
  ⟨le_refl _, max_le s.isValid (h.2)⟩

lemma glue_e_le {s t : Segment} (h : t ⊆ s) : (glue s t).e ≤ s.e :=
  (glue_subset h).2

end Segment
