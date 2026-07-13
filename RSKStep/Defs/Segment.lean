import Mathlib

/-!
# Definitions: segments (§2.1 of Gurevich–Lapid)

**This file contains only definitions.**  It is part of the trusted statement
base: to believe the development, read and check the definitions here against
§2.1 of the paper.  (The proof obligations that Lean attaches to some
definitions — validity of constructed segments, the linear-order laws — appear
inline; they cannot change what anything computes and need not be read.)

A *segment* `Δ = [a,b]` is a pair of integers `a ≤ b`; we write `b(Δ) = a`
(begin) and `e(Δ) = b` (end), following the paper's notation.

We define:
* the strict partial order `Δ₁ ≪ Δ₂  ↔  b(Δ₁) < b(Δ₂) ∧ e(Δ₁) < e(Δ₂)`;
* containment `Δ₁ ⊆ Δ₂  ↔  b(Δ₂) ≤ b(Δ₁) ∧ e(Δ₁) ≤ e(Δ₂)`;
* the left shift `←Δ = [a-1, b-1]`;
* a linear order on segments (lexicographic: `b` ascending, then `e`
  descending), used only to produce canonical sorted enumerations of
  multisets of segments;
* a total "glue" operation `glue Δ₁ Δ₂ = [b(Δ₁), e(Δ₂)]` (junk-truncated when
  the result would be empty), used to build the segments
  `Δ'ᵢ = [b(Δᵢ), e(Δ_{i∨})]` of the RSK step.
-/

/-- A segment `[a, b]` of integers, `a ≤ b`.  `b` is the *begin*, `e` the *end*. -/
@[ext]
structure Segment where
  b : ℤ
  e : ℤ
  isValid : b ≤ e
  deriving DecidableEq

namespace Segment

/-- The default segment `[0,0]` — a junk value; it is referenced by
`ladderSeg` (via `getLastD`/`headD`) only in the impossible case of an empty
fiber. -/
instance : Inhabited Segment := ⟨⟨0, 0, le_refl 0⟩⟩

/-- The strict order `≪` of the paper: both endpoints strictly smaller. -/
def ll (s t : Segment) : Prop := s.b < t.b ∧ s.e < t.e

@[inherit_doc] scoped infix:50 " ≪ " => Segment.ll

instance : DecidableRel ll := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

/-- Containment of segments (as subsets of `ℤ`). -/
instance : HasSubset Segment := ⟨fun s t => t.b ≤ s.b ∧ s.e ≤ t.e⟩

instance : HasSSubset Segment := ⟨fun s t => s ⊆ t ∧ s ≠ t⟩

/-- The left shift `←Δ = [a-1, b-1]`. -/
def lshift (s : Segment) : Segment := ⟨s.b - 1, s.e - 1, by have := s.isValid; omega⟩

/-!
## The canonical linear order

We order segments lexicographically by `b` ascending, breaking ties by `e`
*descending*.  With this order, a sorted enumeration of a family of pairwise
nested segments lists the biggest segment first, i.e. it is an *admissible
enumeration* in the sense of §2.2.2 of the paper.
-/

instance : LT Segment := ⟨fun s t => s.b < t.b ∨ (s.b = t.b ∧ t.e < s.e)⟩
instance : LE Segment := ⟨fun s t => s.b < t.b ∨ (s.b = t.b ∧ t.e ≤ s.e)⟩

-- (Definitional restatements of `≤` and `<`, used only in the instance
-- proofs below; the public versions live in `RSKStep/Lemmas/Segment.lean`.)
private lemma le_def' {s t : Segment} :
    s ≤ t ↔ s.b < t.b ∨ (s.b = t.b ∧ t.e ≤ s.e) := Iff.rfl
private lemma lt_def' {s t : Segment} :
    s < t ↔ s.b < t.b ∨ (s.b = t.b ∧ t.e < s.e) := Iff.rfl

instance : LinearOrder Segment where
  le_refl s := Or.inr ⟨rfl, le_refl _⟩
  le_trans s t u h₁ h₂ := by
    rw [le_def'] at *
    omega
  le_antisymm s t h₁ h₂ := by
    rw [le_def'] at h₁ h₂
    ext <;> omega
  le_total s t := by
    rw [le_def', le_def']
    omega
  lt_iff_le_not_ge s t := by
    rw [lt_def', le_def', le_def']
    omega
  toDecidableLE := fun s t =>
    decidable_of_iff (s.b < t.b ∨ (s.b = t.b ∧ t.e ≤ s.e)) le_def'.symm

/-!
## Glue

`glue s t` is `[b(s), e(t)]` when that is a genuine segment (i.e. `b(s) ≤ e(t)`),
and the singleton `[b(s), b(s)]` otherwise.  All uses in the development are in
the genuine case; totalizing lets us define functions without carrying proofs.
-/

/-- `glue s t = [b(s), e(t)]`, truncated to keep it a valid segment. -/
def glue (s t : Segment) : Segment := ⟨s.b, max s.b t.e, le_max_left _ _⟩

end Segment
