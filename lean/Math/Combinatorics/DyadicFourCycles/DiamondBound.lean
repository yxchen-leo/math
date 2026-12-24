module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Combinatorics.DyadicFourCycles.DiamondPrice
public import Math.Combinatorics.DyadicFourCycles.OpenAIRobust

@[expose] public section
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Tensor.Diagonal
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open ArithmeticProofFramework Filter
noncomputable section
namespace CycleComparison.Diamond

section
open scoped CycleComparison.Numerals

/-- Only the denominator is controlled. No upper height bound is put on the
integer tables or on the numerator part of a dyadic coefficient. -/
def Resolves (n j K v : ℕ) : Prop :=
  ∃ t : Fin j → Term n, (∀ i, -((K*n:ℕ):ℤ) ≤ (t i).e) ∧
  ∀ a₀ a₁ a₂ a₃ : Label n, ∃ z : ℤ,
    |(if a₀ = a₂ ∧ a₁ = a₃ then (1:ℝ) else 0)
       - (∑ i, (2:ℝ)^(t i).e * ((t i).contract a₀ a₁ a₂ a₃ : ℤ))
       - 2^(v*n)*(z:ℝ)| ≤ (2^(5*n):ℝ)⁻¹

end

lemma l1 {n v : ℕ} (Z : I n → ℝ) (d : I n → ℤ)
    (hc : ∀ x : I n,
      |(if x0 x = x2 x ∧ x1 x = x3 x then (1:ℝ) else 0) - Z x
        - 2^(v*n)*(d x : ℝ)| ≤ (2^(5*n):ℝ)⁻¹) :
    ∑ x, ‖tpow Y n x - (Z x:ℂ) - 2^(v*n)*(d x : ℂ)‖ ≤ ((2:ℝ)^n)⁻¹ := by
  refine le_trans (Finset.sum_le_sum (g := fun _ => (2^(5*n):ℝ)⁻¹) fun x _ => ?_) ?_
  · rw [Y_eq]
    have hs : (2:ℂ)^(v*n)*(d x:ℂ) = Complex.ofReal ((2:ℝ)^(v*n)*(d x:ℝ)) := by push_cast; rfl
    rw [hs, ← Complex.ofReal_sub, ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact hc x
  · rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,cardI,
      show 5*n=4*n+n by omega,pow_add]
    exact le_of_eq (by field_simp)

lemma gap {δ : ℝ} (hd : δ < Real.sqrt 2 - 1) :
    0 < 4 - 2 * Real.sqrt 2 * (1+δ) := by
  have hs : (0:ℝ) < Real.sqrt 2 := by positivity
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),
    mul_lt_mul_of_pos_left hd hs]

/-- Any term count rate strictly below √2−1 is impossible at all large widths.
There is no absolute-value bound on the integer entries. -/
theorem no_resolves {δ : ℝ} (hδ : 0 ≤ δ) (hd : δ < Real.sqrt 2 - 1)
    (K v : ℕ) (hv : 0 < v) :
    ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, (j:ℝ) ≤ (2:ℝ)^(δ*n) → ¬ Resolves n j K v := by
  let : RobustPrice := openai_robust
  have g := gap hd
  have hv' : (0:ℝ) < v := by exact_mod_cast hv
  have he := RobustPrice.obstruction target (u:=K) (v:=v) (h:=0) g
    (le_refl _) (by rw [mul_zero]; exact mul_pos hv' g)
  filter_upwards [he] with n hn
  rintro j hj ⟨t,ht,h⟩
  choose z hz using fun x : I n => h (x0 x) (x1 x) (x2 x) (x3 x)
  apply hn
  refine ⟨(fun x => (total t x : ℂ)), (fun x => 2^(v*n)*(z x : ℂ)), ?_, ?_,
    grid_sum t ht, fun x => ⟨z x, rfl⟩, l1 (total t) z hz⟩
  · rw [sub_sub_cancel]
    exact price_sum hδ hj t
  · rw [add_zero]
    exact any_price _

#print axioms no_resolves

/-- Explicit rates for the four-cycle statement. These hold cofinitely in n. -/
theorem dyadic_rate {δ : ℝ} (hδ : 0 ≤ δ) (hd : δ < Real.sqrt 2 - 1)
    {C : ℕ} (hC : 6 ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, (j:ℝ) ≤ (2:ℝ)^(δ*n) →
      ¬ HasDyadicCycleApproximation n j (1 / 2 ^ (C*n)) (1 / 2 ^ (2*C*n)) := by
  have he := no_resolves hδ hd (2*C+3) C (by omega)
  filter_upwards [he, eventually_ge_atTop 1] with n hn hn'
  rintro j hj ⟨t,Z,h⟩
  have hδ' : δ ≤ 1 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have hj' : j ≤ 2^n := by
    have g : (j:ℝ) ≤ (2:ℝ)^n := by
      rw [← Real.rpow_natCast]
      exact hj.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
        simpa using mul_le_mul_of_nonneg_right hδ' (Nat.cast_nonneg n)))
    exact_mod_cast g
  apply hn j hj
  refine ⟨fun i => lower (t i) (C*n), ?_, ?_⟩
  · intro i
    exact (abs_le.mp (lower_small (t i) C).1).1
  intro x y z w
  let a₀ := corners x y z w
  refine ⟨Z a₀, ?_⟩
  have b₀ : (oppositePairIndicator n a₀ : ℝ) =
      (if x=z ∧ y=w then (1:ℝ) else 0) := by simp [oppositePairIndicator,a₀,corners]
  have ha := h a₀
  rw [b₀, mul_assoc 2 C n] at ha
  have hp : 5*n+1 ≤ C*n :=
    le_trans (by omega : 5*n+1 ≤ 6*n) (Nat.mul_le_mul_right n hC)
  exact scale_error (M:=C*n) (K:=5*n) hp _ _ _ _ ha (sum_lower_close t (C*n) hj' x y z w)

/-- One rational exponent well inside the range. -/
theorem two_fifths :
    ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, (j:ℝ) ≤ (2:ℝ)^((2/5:ℝ)*n) →
      ¬ HasDyadicCycleApproximation n j (1 / 2 ^ (6*n)) (1 / 2 ^ (2*6*n)) := by
  apply dyadic_rate (by norm_num) _ (by decide)
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

#print axioms dyadic_rate
#print axioms two_fifths

end CycleComparison.Diamond
end
