module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Combinatorics.DyadicFourCycles.RealCycle

@[expose] public section
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Tensor.Diagonal
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open ArithmeticProofFramework Filter
noncomputable section
namespace CycleComparison.Diamond

open RealTerm

lemma scale_six {q n : ℕ} (hn : 1 ≤ n) (Y S W z : ℝ)
    (h : |(1 / 2^q)*Y-S-z| ≤ 1/2^(q+6*n))
    (e : |2^q*S-W| ≤ (2^(6*n):ℝ)⁻¹) :
    |Y-W-2^q*z| ≤ (2^(5*n):ℝ)⁻¹ := by
  have g := mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 2^q)
  rw [← abs_of_pos (by positivity : (0:ℝ)<2^q), ← abs_mul,
    abs_of_pos (by positivity : (0:ℝ)<2^q),pow_add] at g
  rw [show Y-W-2^q*z = 2^q*((1 / 2^q)*Y-S-z) + (2^q*S-W) by field_simp;ring]
  refine (abs_add_le _ _).trans ((add_le_add g e).trans ?_)
  rw [show (2:ℝ)^q*(1/(2^q*2^(6*n))) = (2^(6*n):ℝ)⁻¹ by field_simp,
    ← two_mul, show 6*n=5*n+n by omega, pow_add]
  have hs : (2:ℝ) ≤ 2^n := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn
  field_simp
  exact hs

section
open scoped CycleComparison.Numerals

/-- Approximation with arbitrary real four-cycle tables, with exponential entry bound.
The integer ambiguity can depend arbitrarily on the four external arguments. -/
def RealApprox (n j C B : ℕ) : Prop :=
  ∃ t : Fin j → RealTerm n, (∀ i, (t i).Bounded B) ∧
    ∀ x y z w : Label n, ∃ k : ℤ,
      |(1 / 2^(C*n)) * (if x=z ∧ y=w then (1:ℝ) else 0)
        - (∑ i, (t i).raw x y z w) - k| ≤ 1/2^(C*n+6*n)

end

theorem real_rate {δ : ℝ} (hδ : 0 ≤ δ) (hd : δ < Real.sqrt 2 - 1)
    (B C : ℕ) (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, (j:ℝ) ≤ (2:ℝ)^(δ*n) → ¬ RealApprox n j C B := by
  have he := no_resolves hδ hd (4*budget C B) C hC
  filter_upwards [he, eventually_ge_atTop 1] with n hn hn'
  rintro j hj ⟨t,hb,h⟩
  have hδ' : δ ≤ 1 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have hj' : j ≤ 2^n := by
    have g : (j:ℝ) ≤ (2:ℝ)^n := by
      rw [← Real.rpow_natCast]
      exact hj.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
        simpa using mul_le_mul_of_nonneg_right hδ' (Nat.cast_nonneg n)))
    exact_mod_cast g
  apply hn j hj
  refine ⟨fun i => (t i).trunc (C*n) (budget C B*n), ?_, ?_⟩
  · intro i
    simp only [trunc,mul_assoc 4 (budget C B) n]
    omega
  intro x y z w
  obtain ⟨k,hk⟩ := h x y z w
  exact ⟨k, scale_six hn' _ _ _ _ hk (all_errors (C:=C) hn' hj' t hb x y z w)⟩

#print axioms real_rate
end CycleComparison.Diamond
end
