module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.ZetaInv
public import Math.Geometry.RecordTriangles.TileBounds
public import Math.Geometry.RecordTriangles.MarkedConversion

/-!
# A uniform discrepancy for coprime points

The proof is uniform in the number and orientation of the squares.
Only the two tiling inequalities and the absence of nonzero points
below the circumradius cutoff are used.
-/

@[expose] public section
namespace LatticeTriangles.Primitive

open Real Finset Weight
open scoped ArithmeticFunction.Moebius
set_option autoImplicit false

noncomputable def estimate (F : ℝ → ℝ) (R : ℝ) : ℝ :=
  ∑ i ∈ Icc 1 ⌊√((2:ℕ):ℝ) * R⌋₊, (μ i:ℝ) * F (R / i)

variable {F : ℝ → ℝ} {A R : ℝ} {l : ℕ}

theorem partial_error (ha : 1 ≤ A ∧ A ≤ π/2) (ht : TileBounds F A)
    (hR : 0 < R) (l : ℕ) :
    |(∑ i ∈ Icc 1 l, (μ i:ℝ) * F (R / i)) -
        A * R^2 * (∑ i ∈ Icc 1 l, (μ i:ℝ) / (i:ℝ)^2)| ≤ 3*R*(1+log l) := by
  rw [mul_sum,← sum_sub_distrib]
  have hh := harmonic_le_one_add_log l
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at hh
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 3*R))
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  have hi' : 0 < i := (mem_Icc.mp hi).1
  have h := tile_error ha ht (by positivity : 0 < R / i)
  rw [show (μ i:ℝ) * F (R / i) - A * R^2 * ((μ i:ℝ) / (i:ℝ)^2) =
    (μ i:ℝ) * (F (R / i) - A * (R / i)^2) by ring,abs_mul]
  calc
    _ ≤ 1 * (3 * (R / i)) := mul_le_mul (mu_le _) h (abs_nonneg _) zero_le_one
    _ = _ := by ring

theorem main_tail (ha : 1 ≤ A ∧ A ≤ π/2) (hR : 0 < R)
    (hl : 0 < l) (hs : R ≤ √2 * (l:ℝ)) :
    |A * R^2 * (∑ i ∈ Icc 1 l, (μ i:ℝ) / (i:ℝ)^2) -
      A * R^2 / zetaTwo| ≤ 5/2*R := by
  have ha0 : 0 ≤ A := by linarith [ha.1]
  have ha1 : A ≤ 11/7 := by linarith only [ha.2,pi_lt_d4]
  have ht : A * √2 ≤ 5/2 := le_trans
    (mul_le_mul ha1 sqrt_limits.2.le (sqrt_nonneg _) (by norm_num)) (by norm_num)
  rw [div_eq_mul_one_div (A*R^2) zetaTwo,← mul_sub,abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ A*R^2)]
  calc
    _ ≤ A * R^2 * (1 / l) := mul_le_mul_of_nonneg_left (zeta_tail hl) (by positivity)
    _ = A * (R / l) * R := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity : 0 < (l:ℝ))).mpr hs) ha0).trans ht) hR.le

theorem primitive_error (ha : 1 ≤ A ∧ A ≤ π/2) (ht : TileBounds F A) (hR : 0 < R) :
    |estimate F R - A * R^2 / zetaTwo| ≤ R * (7+3*log (max 1 R)) := by
  let l := ⌊√2 * R⌋₊
  have hlog := log_nonneg (le_max_left 1 R)
  by_cases hl : 0 < l
  · obtain ⟨hs,hu⟩ := cutoff_scale hR hl (show l = ⌊√2 * R⌋₊ from rfl)
    refine le_trans (abs_sub_le _ (A*R^2*(∑ i ∈ Icc 1 l, (μ i:ℝ) / (i:ℝ)^2)) _) ?_
    refine le_trans (add_le_add (partial_error ha ht hR l) (main_tail ha hR hl hs)) ?_
    nlinarith [mul_le_mul_of_nonneg_left hu hR.le]
  · have hx : √2 * R < 1 := lt_of_not_ge fun h => hl (Nat.floor_pos.mpr h)
    have hr1 : R ≤ 1 := by nlinarith [sqrt_limits.1]
    have ha0 : 0 ≤ A := by linarith [ha.1]
    have ha1 : A ≤ 2 := by linarith only [ha.2,pi_lt_d4]
    have hz : 1 ≤ zetaTwo := by
      unfold zetaTwo
      nlinarith [pi_gt_three]
    have he : l = 0 := Nat.eq_zero_of_not_pos hl
    have he' : estimate F R = 0 := by
      simp only [estimate,Nat.cast_ofNat]
      rw [show ⌊√2 * R⌋₊ = 0 from he]
      simp
    rw [he',zero_sub,abs_neg,abs_of_nonneg (by have := zeta_bounds.1; positivity)]
    refine le_trans (div_le_self (by positivity) hz) ?_
    nlinarith [mul_le_mul_of_nonneg_right ha1 (sq_nonneg R),mul_nonneg hR.le hlog]

end LatticeTriangles.Primitive
