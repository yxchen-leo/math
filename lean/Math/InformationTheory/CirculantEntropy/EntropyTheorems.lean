module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.InformationTheory.CirculantEntropy.RealProduct
public import Math.InformationTheory.CirculantEntropy.Toeplitz

-- Adapted and reorganized for Lean 4.35.0. See NOTICE for attribution.

@[expose] public section

/-!
# Statements of the two entropy theorems in the paper

The hypotheses use a disjunction for the two allowed ranges of the row count.
The joint sample space is the full finite product with uniform counting measure.
The last theorem packages the two bounds on the same Toeplitz matrix.

Developed with OpenAI Codex (GPT-6).
Sources and earlier contributions are identified in the accompanying README.
-/
noncomputable section
namespace EntropyPaper
open Finset Circulant Circulant.Conditional OMA.S_mo_176987 BinaryToeplitz

/-- Extending the list of output coordinates preserves a lower bound on
the entropy conditional on a given input. -/
theorem monotone {n s t : ℕ} (hn : 0 < n) (hst : s ≤ t) :
    given (bitsOut n s hn) ≤ given (bitsOut n t hn) := by
  rw [interchange hn, interchange hn]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro r _
  have e (m : ℕ) : block (stream hn r) 0 m =
      (fun v => bitsOut n m hn (r,v)) := by
    funext v i
    simp only [block, Nat.zero_add]
    rfl
  rw [← e s, ← e t]
  exact prefix_le (stream hn r) hst

/-- Theorem 1.1. The two conditional entropies agree even though the
matrix-vector product is not pointwise symmetric in the two arguments. -/
theorem correlations (n s : ℕ) (hn : 2 ≤ n)
    (hs : rows n ≤ s ∨ (250 < Real.log n ∧ fewer n ≤ s)) :
    let Y := bitsOut n s (by omega : 0 < n)
    (n : ℝ) / 10 ≤ given Y ∧
    given Y = (∑ r, entropy (fun v => Y (r,v))) / Fintype.card (Bits n) ∧
    given Y ≤ entropy Y := by
  have hn' : 0 < n := by omega
  exact ⟨hs.elim (fun h => (Circulant.Conditional.all_n n hn).1.trans (monotone hn' h))
    (fun h => fewer_rows n s hn h.1 h.2), interchange hn', conditioned _⟩

/-- Theorem 1.2. The width equals the floor of h log₂ h. The averaging
inequality is stated separately in BinaryToeplitz.average. -/
theorem toeplitz (h : ℕ) (hh : 2 ≤ h) :
    ∃ M : Matrix (Fin h) (Fin (width h)) ℤ, Binary M ∧ IsToeplitz M ∧
      (h:ℝ) * (Real.log h / Real.log 2) / 300 ≤ (width h:ℝ) / 150 ∧
      (width h:ℝ) / 150 ≤ entropy (outputs M) := by
  obtain ⟨hn,hd,hc⟩ := sizes hh
  have hn0 : 0 < width h := by omega
  obtain ⟨r,hr⟩ := fixed_row hn hd
  refine ⟨selected hn0 r 0 h, ?_, diagonals hn0 r 0 h, ?_, hr⟩
  · intro i j
    simp only [selected, Matrix.of_apply, bit]
    split <;> simp
  · linarith only [hc]

end EntropyPaper
end
