module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Analysis.DyadicSeries.DySegment

/-!
# The product representation of the leading profile

The nonpositive half of the integer grid has sum Q(x) B(x).
On the other half a telescoping error tends to zero, giving
equation (2.3) with both sums absolutely convergent.
-/

@[expose] public section
noncomputable section
open Real Filter Finset Topology MeasureTheory
namespace MO94143.Dyadic.Correction

variable {x y : ℝ} {s k : ℕ}

def boundary (x : ℝ) := (1-Q x)*B x

theorem geometric_error (hx : 0 < x) : 1-Q x ≤ 1/(exp x-1) := by
  have h1 : exp (-x) < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos hx)
  have hg := (summable_geometric_of_lt_one (exp_pos _).le h1).mul_left (exp (-x))
  refine (Q_tail hx).trans (((dyadic_exp hx).1.tsum_le_tsum (dyadic_exp_bound hx) hg).trans_eq ?_)
  rw [tsum_mul_left,tsum_geometric_of_lt_one (exp_pos _).le h1,
    ← div_eq_mul_inv,div_eq_div_iff (sub_pos.mpr h1).ne'
      (sub_pos.mpr (one_lt_exp_iff.mpr hx)).ne',exp_neg]
  field_simp

theorem quadratic_error (hx : 0 < x) : x^2*(1-Q x) ≤ 4 := by
  have hb (i : ℕ) : x^2 * exp (-grow x i) ≤ moment 2 (grow x i) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx.le (grow_ge hx i) 2) (exp_pos _).le
  have h := hasSum_le hb ((dyadic_exp hx).1.hasSum.mul_left (x^2)) (moment_grow hx 1).1.hasSum
  refine (mul_le_mul_of_nonneg_left (Q_tail hx) (sq_nonneg _)).trans (h.trans ?_)
  simpa only [show momentCap 1 = 4 by norm_num [momentCap]] using (moment_grow hx 1).2

theorem boundary_limit : Tendsto boundary atTop (𝓝 0) := by
  have h : Tendsto (fun z : ℝ => 8/z) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
    exact mul_nonneg (sub_nonneg.mpr (Q_le_one hz)) (zero_le_one.trans (B_bounds hz.le).1)
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with z hz
    have hp := zero_lt_one.trans_le hz
    refine (mul_le_mul_of_nonneg_left ((B_bounds hp.le).2.trans
      (show 1+z ≤ 2*z by linarith)) (sub_nonneg.mpr (Q_le_one hp))).trans ?_
    rw [le_div_iff₀ hp]
    linarith only [quadratic_error hp]

theorem smaller_products (hx : 0 < x) :
    HasSum (fun i : ℕ => Q (x/2^i)) (Q x*B x) := by
  refine ((P_sum hx.le).hasSum.mul_left (Q x)).congr_fun ?_
  intro i
  have he : 2*shrink x i = x/2^i := by rw [shrink,pow_succ];ring
  rw [← he,Q_prefix hx,mul_comm]

theorem larger_sum (hx : 0 < x) : Summable fun i : ℕ => 1-Q (grow (2*x) i) := by
  have hp : 0 < 2*x := by positivity
  have hu (i : ℕ) : 1-Q (grow (2*x) i) ≤ (2*x)⁻¹ * (2:ℝ)⁻¹^i := by
    refine (Q_error (grow_pos hp i)).trans_eq ?_
    rw [grow,one_div,mul_inv_rev,inv_pow]
  exact Summable.of_nonneg_of_le
    (fun i => sub_nonneg.mpr (Q_le_one (grow_pos hp i))) hu (sum_geom.mul_left _)

theorem boundary_step (hx : 0 < x) (i : ℕ) :
    1-Q (grow (2*x) i) - loss x i = boundary (grow x (i+1))-boundary (grow x i) := by
  have he : grow (2*x) i = 2*grow x i := by rw [grow,grow];ring
  have hz : loss x i = exp (-grow x i)*B (grow x i) := rfl
  rw [he,hz,grow_succ,boundary,boundary,doubling (grow_pos hx i).le,Q_double (grow_pos hx i)]
  ring

theorem product_profile (hx : 0 < x) :
    F x = (∑' i : ℕ, Q (x/2^i)) - (∑' i : ℕ, (1-Q (2^(i+1)*x))) - log x/log 2 := by
  have h₁ := ((larger_sum hx).hasSum.sub (loss_sum hx).hasSum).tendsto_sum_nat
  have he (n : ℕ) : (∑ i ∈ range n, (1-Q (grow (2*x) i) - loss x i)) =
      boundary (grow x n) - boundary x := by
    simp only [boundary_step hx]
    simpa only [show grow x 0 = x by simp [grow]]
      using sum_range_sub (fun j => boundary (grow x j)) n
  simp_rw [he] at h₁
  have ht : Tendsto (grow x) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).atTop_mul_const hx
  have h₂ := (boundary_limit.comp ht).sub_const (boundary x)
  have h := tendsto_nhds_unique h₁ h₂
  have hg (i : ℕ) : 2^(i+1)*x = grow (2*x) i := by rw [grow,pow_succ,mul_assoc]
  simp_rw [hg]
  rw [(smaller_products hx).tsum_eq,F]
  unfold boundary at h
  linarith only [h]

end MO94143.Dyadic.Correction
