module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Normalized central binomial sums

For weight(n) = binomial(2n,n) / 4^n we bound the finite sums of weight(n)/(n+a)
uniformly in the truncation length. The successive values of a are related
by an exact telescoping identity with a nonnegative boundary term.
-/

namespace CentralBinomial
open Filter Topology

/-- The normalized central binomial coefficient. -/
noncomputable def weight (n : ℕ) : ℝ := (n.centralBinom : ℝ) / 4 ^ n

@[simp] lemma weight_zero : weight 0 = 1 := by simp [weight]

lemma weight_pos (n : ℕ) : 0 < weight n :=
  div_pos (by exact_mod_cast Nat.centralBinom_pos n) (by positivity)

lemma weight_succ (n : ℕ) :
    weight (n + 1) = weight n * ((2 * (n:ℝ) + 1) / (2 * n + 2)) := by
  have h : ((n:ℝ) + 1) * ((n+1).centralBinom : ℝ) =
      2 * (2 * (n:ℝ) + 1) * n.centralBinom := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  unfold weight
  rw [pow_succ]
  field_simp
  linarith

lemma weight_div_succ (m : ℕ) : weight m / ((m : ℝ) + 1) = 2 * (weight m - weight (m + 1)) := by
  rw [weight_succ]
  field_simp
  ring

lemma difference (m a : ℕ) (ha : 1 ≤ a) :
    2 * (a : ℝ) * (weight m / (m + (a : ℝ))) -
      (2 * (a : ℝ) + 1) * (weight m / ((m : ℝ) + (a + 1 : ℕ))) =
    2 * ((m + 1 : ℕ) : ℝ) * weight (m + 1) / ((m + 1 : ℕ) + (a : ℝ)) -
      2 * m * weight m / (m + (a : ℝ)) := by
  have ha' : 0 < (a : ℝ) := by positivity
  rw [weight_succ]
  push_cast
  field_simp
  ring

lemma sum_step (M a : ℕ) (ha : 1 ≤ a) :
    (2 * (a : ℝ) + 1) * (∑ m ∈ Finset.range M, weight m / ((m : ℝ) + (a + 1 : ℕ))) ≤
      2 * (a : ℝ) * (∑ m ∈ Finset.range M, weight m / ((m : ℝ) + a)) := by
  rw [← sub_nonneg, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  simp_rw [fun m => difference m a ha]
  rw [Finset.sum_range_sub (fun m : ℕ => 2 * (m : ℝ) * weight m / (m + (a : ℝ)))]
  simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, sub_zero]
  have := weight_pos M
  positivity

lemma sqrt_step (x : ℝ) (hx : 0 < x) :
    2 * x * (2 / Real.sqrt x) ≤ (2 * x + 1) * (2 / Real.sqrt (x + 1)) := by
  field_simp
  rw [← sq_le_sq₀ (by positivity) (by positivity)]
  simp only [mul_pow, Real.sq_sqrt hx.le, Real.sq_sqrt (show 0 ≤ x + 1 by positivity)]
  nlinarith

/-- A uniform finite beta sum estimate. -/
lemma sum_le (M a : ℕ) (ha : 1 ≤ a) :
    (∑ m ∈ Finset.range M, weight m / ((m : ℝ) + a)) ≤ 2 / Real.sqrt a := by
  induction a, ha using Nat.le_induction
  · simp only [Nat.cast_one, Real.sqrt_one, div_one, weight_div_succ]
    rw [← Finset.mul_sum, Finset.sum_range_sub' weight, weight_zero]
    linarith [weight_pos M]
  · rename_i a ha ih
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 2 * (a : ℝ) + 1 by positivity)
    refine (sum_step M a ha).trans ((mul_le_mul_of_nonneg_left ih (by positivity)).trans ?_)
    simpa only [Nat.cast_add, Nat.cast_one] using sqrt_step a (by positivity)

lemma sum_tail_le (M a : ℕ) (ha : 1 ≤ a) :
    (∑ m ∈ Finset.range M, weight (m + 1) / (((m + 1 : ℕ) : ℝ) + a)) ≤
    (2 * Real.sqrt a - 1) / a := by
  have h := sum_le (M + 1) a ha
  rw [Finset.sum_range_succ', weight_zero, Nat.cast_zero, zero_add] at h
  apply (le_sub_iff_add_le.mpr h).trans_eq
  field_simp
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) a)]

lemma summable_weight (a : ℕ) (ha : 1 ≤ a) :
    Summable (fun m : ℕ => weight m / ((m : ℝ) + a)) :=
  summable_of_sum_range_le (fun m => div_nonneg (weight_pos m).le (by positivity))
    (fun M => sum_le M a ha)

lemma tsum_le (a : ℕ) (ha : 1 ≤ a) :
    (∑' m : ℕ, weight m / ((m : ℝ) + a)) ≤ 2 / Real.sqrt a :=
  le_of_tendsto' (summable_weight a ha).hasSum.tendsto_sum_nat (fun M => sum_le M a ha)

lemma tsum_tail_le (a : ℕ) (ha : 1 ≤ a) :
    (∑' m : ℕ, weight (m + 1) / (((m + 1 : ℕ) : ℝ) + a)) ≤
      (2 * Real.sqrt a - 1) / a := by
  have hs := (summable_nat_add_iff 1).mpr (summable_weight a ha)
  exact le_of_tendsto' hs.hasSum.tendsto_sum_nat (fun M => sum_tail_le M a ha)

end CentralBinomial

end
