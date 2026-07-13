import RSKStep.Defs.Segment

/-!
# Definitions: ladders and domination (§2.1, §2.2.1, §2.2.3)

**This file contains only definitions.**  It is part of the trusted statement
base: check them against §2.1, §2.2.1 and §2.2.3 of the paper.

A *ladder* is a nonzero multisegment of the form `λ = Δ₀ + ⋯ + Δ_k` with
`Δ_i ≪ Δ_{i-1}` — its *standard form*.  We realize the standard form
canonically: `standardList l` lists the segments of `l` in *descending*
canonical order, so for a ladder it is `[Δ₀, Δ₁, …, Δ_k]` (the `≪`-largest
segment first, matching the paper's indexing where `Δ_j` has depth `j`).

Domination:
* a ladder `λ₁ = Σ_{i=0}^{k} Δᵢ` *dominates* a ladder `λ₂ = Σ_{i=0}^{k'} Δ'ᵢ`
  (standard forms) if `k ≥ k'` and `←Δ'ᵢ ≪ Δᵢ` for all `i ≤ k'`;
* a ladder `λ` *dominates* a multisegment `m` if it dominates every ladder
  sub-multisegment of `m`.
-/

open Segment
open scoped Segment

/-- The canonical enumeration of a multisegment in *descending* order.
For a ladder this is the standard form `[Δ₀, Δ₁, …, Δ_k]`, `Δ_{i+1} ≪ Δ_i`. -/
def standardList (l : Multiset Segment) : List Segment :=
  (l.sort (· ≤ ·)).reverse

/-- A ladder: a nonzero multisegment whose standard enumeration is an
`≪`-descending chain `Δ₀ ≫ Δ₁ ≫ ⋯ ≫ Δ_k`. -/
def IsLadder (l : Multiset Segment) : Prop :=
  l ≠ 0 ∧ (standardList l).IsChain (fun a b => b ≪ a)

/-- Domination between ladders (also stated for general multisets via their
canonical enumerations): `l₁` is at least as long, and shifted entries of
`l₂` sit strictly below the corresponding entries of `l₁`:
`←Δ'ᵢ ≪ Δᵢ` in standard-form indexing. -/
def DominatesLadder (l₁ l₂ : Multiset Segment) : Prop :=
  Multiset.card l₂ ≤ Multiset.card l₁ ∧
  ∀ i (h₂ : i < (standardList l₂).length) (h₁ : i < (standardList l₁).length),
    ((standardList l₂)[i]).lshift ≪ (standardList l₁)[i]

/-- A ladder `l` dominates a multisegment `m` if it dominates every ladder
sub-multisegment of `m` (§2.2.3). -/
def Dominates (l m : Multiset Segment) : Prop :=
  ∀ l' ≤ m, IsLadder l' → DominatesLadder l l'
