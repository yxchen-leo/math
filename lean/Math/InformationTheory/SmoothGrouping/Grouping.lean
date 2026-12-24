module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.InformationTheory.SmoothGrouping.GroupingSpec
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
/-!
A four-letter counterexample to the proposed extension of (86) in
S. Saito and H. Joudeh, arXiv:2510.09015v1. The proved range in Proposition 3
is unaffected. At error zero (Remark 1), smooth entropy is ordinary Rényi entropy.
Logarithms are base two. Index i here is source symbol i+1 in the paper.
-/

namespace EntropyGrouping

noncomputable section

private def root (x : ℝ) : ℝ := x ^ ((6:ℝ)⁻¹)

private theorem six (h : 0 < (2:ℝ)) (x : ℝ) (hx : 0 < x) :
    (2:ℝ) ^ (5 * ((1 - (1:ℝ)/(1+5))⁻¹ * Real.logb 2 x)) = x ^ 6 := by
  rw [← mul_assoc, show (5:ℝ) * (1 - 1/(1+5))⁻¹ = (6:ℕ) by norm_num,
    mul_comm, Real.rpow_mul_natCast h.le, Real.rpow_logb h (by norm_num) hx]

private theorem coeff :
    (2:ℝ) ^ (5 * Real.logb 2 3) = 3 ^ 5 := by
  rw [mul_comm, show (5:ℝ) = (↑(5:ℕ):ℝ) by norm_num,
    Real.rpow_mul_natCast (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)]

theorem law : (∀ i, 0 < P i) ∧ (∑ i, P i) = 1 ∧ Antitone P ∧
    Z 0 = 531443 / 531444 ∧ Z 1 = 1 / 531444 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [P]
  · norm_num [P, Fin.sum_univ_succ]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [P, Fin.le_def]
  · norm_num [Z, P, Fin.sum_univ_succ]
  · norm_num [Z, P, Fin.sum_univ_succ]

theorem group_size : 0 ≤ Real.logb 2 3 ∧ ⌊(2:ℝ) ^ Real.logb 2 3⌋₊ = 3 := by
  constructor
  · exact Real.logb_nonneg (by norm_num) (by norm_num)
  · rw [Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)]
    norm_num

private theorem root_ratio (x : ℝ) (hx : 0 ≤ x) :
    (x / 531444) ^ ((6:ℝ)⁻¹) = root x / root 531444 :=
  Real.div_rpow hx (by norm_num) _

private theorem root_pow (x : ℝ) (hx : 0 ≤ x) : root (x^6) = x := by
  simpa only [root, Nat.cast_ofNat] using Real.pow_rpow_inv_natCast hx (show (6:ℕ) ≠ 0 by decide)

private theorem pow_root (x : ℝ) (hx : 0 ≤ x) : root x ^ 6 = x := by
  simpa only [root, Nat.cast_ofNat] using Real.rpow_inv_natCast_pow hx (show (6:ℕ) ≠ 0 by decide)

private theorem exactP :
    (2:ℝ) ^ (5 * renyi (1/(1+5)) P) = 12 ^ 6 / 531444 := by
  have hp : root 531441 = 9 := by
    rw [show (531441:ℝ) = 9^6 by norm_num, root_pow _ (by norm_num)]
  have h1 : root 1 = 1 := by simp [root]
  have hd : 0 < root 531444 := Real.rpow_pos_of_pos (by norm_num) _
  have sum : (∑ i, P i ^ ((1:ℝ) / (1 + 5))) = 12 / root 531444 := by
    rw [show (1:ℝ)/(1+5) = (6:ℝ)⁻¹ by norm_num]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    change (531441 / 531444:ℝ) ^ ((6:ℝ)⁻¹) + ((1 / 531444:ℝ) ^ ((6:ℝ)⁻¹) +
      ((1 / 531444:ℝ) ^ ((6:ℝ)⁻¹) + (1 / 531444:ℝ) ^ ((6:ℝ)⁻¹))) = _
    rw [root_ratio _ (by norm_num), root_ratio _ (by norm_num), hp, h1]
    ring
  unfold renyi
  rw [sum, six (by norm_num) _ (by positivity), div_pow, pow_root _ (by norm_num)]

private theorem lowerZ :
    (10:ℝ) ^ 6 / 531444 ≤ 2 ^ (5 * renyi (1/(1+5)) Z) := by
  have hz : 9 ≤ root 531443 := by
    rw [← root_pow 9 (by norm_num)]
    exact Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
  have h1 : root 1 = 1 := by simp [root]
  have hd : 0 < root 531444 := Real.rpow_pos_of_pos (by norm_num) _
  have sum : (∑ i, Z i ^ ((1:ℝ) / (1 + 5))) = (root 531443 + 1) / root 531444 := by
    rw [show (1:ℝ)/(1+5) = (6:ℝ)⁻¹ by norm_num]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    change Z 0 ^ ((6:ℝ)⁻¹) + Z 1 ^ ((6:ℝ)⁻¹) = _
    rw [law.2.2.2.1, law.2.2.2.2, root_ratio _ (by norm_num), root_ratio _ (by norm_num),
      h1, add_div]
  unfold renyi
  have hpos : 0 < root 531443 + 1 := by linarith
  rw [sum, six (by norm_num) _ (div_pos hpos hd), div_pow, pow_root _ (by norm_num)]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by linarith) _) (by norm_num)

/-- The reverse strict inequality at ρ = 5, ε = 0, D = log₂ 3. -/
theorem violates_86 :
    1 - (0:ℝ) + 2 ^ (5:ℕ) * (2:ℝ) ^ (5 * renyi (1/(1+5)) P - 5 * Real.logb 2 3)
      < (2:ℝ) ^ (5 * renyi (1/(1+5)) Z) := by
  rw [Real.rpow_sub (by norm_num), exactP, coeff]
  exact lt_of_lt_of_le (by norm_num) lowerZ

end
end EntropyGrouping
