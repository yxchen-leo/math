module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

/-!
# Finite sums of tensor powers of real vectors

The columns are the summands. Orders two and above are compared in Frobenius norm.
Definitions follow @yhay81's statement of MO 256897-C2 in lefttosolve2/open-math-agents,
blob 871eeb58524df211ac625d36db72f9d031e5da92.
-/

@[expose] public section
noncomputable section

namespace SymmetricPowerSums

/-- Coefficient of the sum of the order-h tensor powers of the columns. -/
def tensorSum {n k : ℕ} (M : Matrix (Fin n) (Fin k) ℝ) (h : ℕ) (a : Fin h → Fin n) : ℝ :=
  ∑ i, ∏ r, M (a r) i

/-- Euclidean norm of the difference of two tensor power sums. -/
noncomputable def frobDist {n k l : ℕ} (h : ℕ) (M : Matrix (Fin n) (Fin k) ℝ)
    (N : Matrix (Fin n) (Fin l) ℝ) : ℝ :=
  Real.sqrt (∑ a : Fin h → Fin n, (tensorSum M h a - tensorSum N h a) ^ 2)

/-- Minimization is over matrices with full column rank. -/
def IsMinimizer {n k l : ℕ} (h : ℕ) (M : Matrix (Fin n) (Fin k) ℝ)
    (N : Matrix (Fin n) (Fin l) ℝ) : Prop :=
  N.rank = l ∧ ∀ N' : Matrix (Fin n) (Fin l) ℝ, N'.rank = l → frobDist h M N ≤ frobDist h M N'

end SymmetricPowerSums

namespace SymmetricTensorClaim

open SymmetricPowerSums Finset Matrix

theorem uniform (n k : ℕ) (hk : 1 < k) (b : k < n) :
    ∃ M : Matrix (Fin n) (Fin k) ℝ, LinearIndependent ℝ M.col ∧
      ∀ l : ℕ, 1 ≤ l → l < k →
        (∃ N : Matrix (Fin n) (Fin l) ℝ, IsMinimizer 2 M N) ∧
        ∀ N : Matrix (Fin n) (Fin l) ℝ, IsMinimizer 2 M N → Nᵀ * N = 1 ∧
          ∀ h : ℕ, 2 < h → ∃ R : Matrix (Fin n) (Fin l) ℝ, R.rank = l ∧
            frobDist h M R ^ 2 + l * ((2 * (n : ℝ))⁻¹) ^ 2 ≤ frobDist h M N ^ 2 := by
  sorry

theorem counterexample : ∀ n k l : ℕ, 1 ≤ l → l < k → k < n →
    ∃ M : Matrix (Fin n) (Fin k) ℝ, LinearIndependent ℝ (fun i : Fin k => fun r : Fin n => M r i) ∧
      (∃ N : Matrix (Fin n) (Fin l) ℝ, IsMinimizer 2 M N) ∧
      ∀ N : Matrix (Fin n) (Fin l) ℝ, IsMinimizer 2 M N → ∀ h : ℕ, 2 < h → ¬ IsMinimizer h M N := by
  sorry

end SymmetricTensorClaim
end
