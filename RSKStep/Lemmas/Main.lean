import RSKStep.Lemmas.KStep
import RSKStep.Lemmas.Ladder

/-!
# Main theorems: `ℓ(m)` is a ladder dominating `∂m`

**This file contains only proved theorems.**  Nothing here needs to be
trusted; check the statements against the definitions in `RSKStep/Defs/`.

This corresponds to the part of the proof of Proposition 2.6 of the paper up
to: *"It now follows from Corollary 2.3 and (2.5) that `ℓ(m)` dominates `∂m`."*
-/

open Segment
open scoped Segment

variable {m : Multiset Segment}

lemma ellList_length : (ellList m).length = maxDepth m + 1 := by
  rw [ellList, List.length_map, List.length_range]

lemma ellList_getElem {j : ℕ} (h : j < (ellList m).length) :
    (ellList m)[j] = ladderSeg m j := by
  simp only [ellList, List.getElem_map, List.getElem_range]

/-- Iterated form of `ladderSeg_ll`: `Λ_k ≪ Λ_j` whenever `j < k ≤ d(m)`. -/
lemma ladderSeg_ll_of_lt (hm : m ≠ 0) {j k : ℕ} (hjk : j < k)
    (hk : k ≤ maxDepth m) : ladderSeg m k ≪ ladderSeg m j := by
  induction k with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hjk) with rfl | hlt
    · exact ladderSeg_ll hm hk
    · exact ll_trans (ladderSeg_ll hm hk) (ih hlt (by omega))

/-- The list `[Λ_0, …, Λ_d]` is an `≪`-descending chain. -/
lemma ellList_chain (hm : m ≠ 0) :
    (ellList m).IsChain (fun a b => b ≪ a) := by
  rw [ellList, List.isChain_map]
  rw [List.isChain_range_succ]
  intro i hi
  exact ladderSeg_ll hm (by omega)

lemma ellList_ne_nil : ellList m ≠ [] := by
  intro h
  have := ellList_length (m := m)
  rw [h] at this
  simp at this

/-- The standard form of `ℓ(m)` is precisely `[Λ_0, …, Λ_d]`. -/
lemma standardList_ell (hm : m ≠ 0) : standardList (ell m) = ellList m :=
  standardList_of_desc (ellList_chain hm)

/-- **`ℓ(m)` is a ladder** (via Lemma 2.1(1); part of Proposition 2.6). -/
theorem isLadder_ell (hm : m ≠ 0) : IsLadder (ell m) := by
  constructor
  · rw [ell]
    simpa using ellList_ne_nil
  · rw [standardList_ell hm]
    exact ellList_chain hm

/-- **Main theorem (domination)**: the highest ladder of `m` dominates the
derived multisegment of `m` — `ℓ(m)` dominates `∂m`. -/
theorem ell_dominates_der (hm : m ≠ 0) : Dominates (ell m) (der m) := by
  rw [dominates_iff (isLadder_ell hm)]
  intro s hs
  -- decompose `s` as a derived segment of the depth-`k` fiber
  obtain ⟨k, hk, hsl⟩ := mem_der_iff.mp hs
  obtain ⟨r, hr, rfl⟩ := mem_derList_iff.mp hsl
  -- `𝔡_{∂m}(s) ≤ k ≤ d(m)`, so the index is in range
  have hdle : depth (der m) (glue ((fiberList m k)[r]'(by omega)) ((fiberList m k)[r+1])) ≤ k :=
    depth_der_le hk hr
  have hlen : (standardList (ell m)).length = maxDepth m + 1 := by
    rw [standardList_ell hm, ellList_length]
  have hidx : depth (der m) (glue ((fiberList m k)[r]'(by omega)) ((fiberList m k)[r+1]))
      < (standardList (ell m)).length := by omega
  refine ⟨hidx, ?_⟩
  -- (2.7): `←Δ'ᵢ ≪ Λ_k`, then ride the ladder down to index `𝔡_{∂m}(s) ≤ k`
  have haux := lshift_der_ll_ladderSeg hr
  have hget : (standardList (ell m))[depth (der m)
      (glue ((fiberList m k)[r]'(by omega)) ((fiberList m k)[r+1]))]'hidx
      = ladderSeg m (depth (der m) (glue ((fiberList m k)[r]'(by omega)) ((fiberList m k)[r+1]))) := by
    simp only [standardList_ell hm]
    exact ellList_getElem (by rw [ellList_length]; omega)
  rw [hget]
  rcases eq_or_lt_of_le hdle with he | hlt
  · rwa [he]
  · exact ll_trans haux (ladderSeg_ll_of_lt hm hlt hk)

/-- Packaging: one step of RSK sends a nonzero multisegment into the set of
pairs (ladder `l`, multisegment `n`) such that `l` dominates `n`. -/
theorem Kmap_mem_dominatedPairs (hm : m ≠ 0) :
    IsLadder (Kmap m).1 ∧ Dominates (Kmap m).1 (Kmap m).2 :=
  ⟨isLadder_ell hm, ell_dominates_der hm⟩
