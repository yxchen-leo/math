module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Combinatorics.DyadicFourCycles.FourCycles

@[expose] public section
open ArithmeticProofFramework
open OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Filter

set_option autoImplicit false

namespace FourCyclesClaim

theorem equivalence :
    DyadicCycleLowerBound ↔ ¬ OAI.NumberTheory.Transcendence.Tensor.Diagonal.CrossingRule := by
  exact CycleComparison.cycle_iff

theorem lowerBound :
    DyadicCycleLowerBound := by
  exact CycleComparison.cycle_lower_bound_via_openai

theorem rate {δ : ℝ} (hδ : 0 ≤ δ) (hd : δ < Real.sqrt 2 - 1) {C : ℕ} (hC : 6 ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, (j:ℝ) ≤ (2:ℝ)^(δ*n) →
      ¬ HasDyadicCycleApproximation n j (1 / 2 ^ (C*n)) (1 / 2 ^ (2*C*n)) := by
  exact CycleComparison.Diamond.dyadic_rate hδ hd hC

end FourCyclesClaim
