module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Analysis.DyadicSeries.DyTruncate

/-!
# Uniform approximation of F on the fundamental interval

The loss above scale 64 is bounded by a geometric series. The small
scales are covered by the explicit remainder in the finite doubling
recursion. Their signs differ, so either bound controls one side.
-/

@[expose] public section
noncomputable section
open Real Filter Finset Topology MeasureTheory
namespace MO94143.Dyadic.Correction

variable {x y : ℝ} {s k : ℕ}

theorem top_exponential : exp (-64) ≤ 1/10^27 := by
  rw [exp_neg,← one_div,one_div_le_one_div (exp_pos _) (by norm_num)]
  have h : (27:ℝ)/10 ≤ exp 1 := by linarith only [Real.exp_one_gt_d9]
  have e := pow_le_pow_left₀ (by norm_num) h 64
  rw [← exp_nat_mul] at e
  norm_num at e
  exact le_trans (by norm_num) e

theorem loss_majorant (hx : 1 ≤ x) (hu : x ≤ 2) (i : ℕ) :
    loss (64*x) i ≤ (129/10^27)*(2:ℝ)⁻¹^i := by
  have h : 0 < 64*x := by linarith
  have hq : exp (-(64*x)) ≤ 1/10^27 :=
    (exp_le_exp.mpr (by linarith : -(64*x) ≤ -64)).trans top_exponential
  have hg := dyadic_exp_bound h i
  have hq' : exp (-(64*x)) ≤ 1/4 := hq.trans (by norm_num)
  have he := hg.trans (mul_le_mul hq (pow_le_pow_left₀ (exp_pos _).le hq' i)
    (by positivity) (by positivity))
  have hb : B (grow (64*x) i) ≤ 129*2^i := by
    refine (B_bounds (grow_pos h i).le).2.trans ?_
    unfold grow
    linarith only [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=i),
      mul_le_mul_of_nonneg_left hu (show (0:ℝ) ≤ 2^i by positivity)]
  refine (mul_le_mul he hb (zero_le_one.trans (B_bounds (grow_pos h i).le).1)
    (by positivity)).trans_eq ?_
  rw [show 129*2^i = (2:ℝ)^i*129 by ring,← mul_assoc,
    mul_assoc (1/(10:ℝ)^27),← mul_pow]
  norm_num
  ring

theorem loss_tiny (hx : 1 ≤ x) (hu : x ≤ 2) :
    (∑' i, loss (64*x) i) ≤ 258/10^27 := by
  have hp : 0 < 64*x := by linarith
  have h := hasSum_le (loss_majorant hx hu) (loss_sum hp).hasSum
    (sum_geom.hasSum.mul_left (129/10^27))
  rw [geo_eq] at h
  exact h.trans_eq (by norm_num)

theorem F_doubled (hx : 0 < x) :
    F x = B (64*x) - (∑' i, loss (64*x) i) - 6 - log x/log 2 := by
  have h : F (64*x) = F x := by convert periodic_pow hx 6 using 2;norm_num
  have he : log (64:ℝ) = 6*log 2 := by
    rw [show (64:ℝ)=2^6 by norm_num,Real.log_pow]
    norm_num
  have hl : 0 < log 2 := Real.log_pos one_lt_two
  rw [← h,F,Real.log_mul (by norm_num) hx.ne',he,add_div,mul_div_cancel_right₀ _ hl.ne']
  ring

theorem H_error (hx : x ∈ Set.Icc (1:ℝ) 2) :
    |F x-H x| < 1/10^24 := by
  have h := finite_tail hx.1 hx.2
  have hl := (loss_bounds (show 0 < 64*x by linarith [hx.1])).1
  have hu := loss_tiny hx.1 hx.2
  rw [F_doubled (zero_lt_one.trans_le hx.1),H]
  exact abs_lt.mpr ⟨by linarith only [h.1,hu],by linarith only [h.2,hl]⟩

end MO94143.Dyadic.Correction
