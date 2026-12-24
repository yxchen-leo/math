module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Analysis.DyadicSeries.DyCoefficient

/-!
# Replacing factors one at a time

The remainder after k replacements is T_k(s) B(s / 2^k). Its difference
telescopes, so no interchange of infinite sums is needed for Lemma 3.1.
-/

@[expose] public section
noncomputable section
open Real Filter Finset Topology MeasureTheory
namespace MO94143.Dyadic.Correction

variable {x y : ℝ} {s k : ℕ}

def residual (s k : ℕ) := term s k * B ((s:ℝ)/2^k)

theorem shrink_le (hx : 0 < x) (k : ℕ) : shrink x k ≤ x/2 := by
  exact div_le_div_of_nonneg_left hx.le (by norm_num)
    (le_self_pow₀ (by norm_num) (by omega))

theorem shrink_ratio (hs : 0 < s) (k : ℕ) :
    shrink s k / s = (2:ℝ)⁻¹^(k+1) := by
  have hp : 0 < (s:ℝ) := by exact_mod_cast hs
  rw [shrink,inv_pow]
  field_simp

theorem delta_step (hs : 0 < s) (k : ℕ) :
    delta s (shrink s k) = exp (-shrink s k) - defect s (k+1) := by
  rw [delta,shrink_ratio hs,defect]

theorem single_step (hs : 0 < s) (k : ℕ) :
    let y := shrink s k
    0 ≤ delta s y ∧ s * delta s y ≤ moment 2 y ∧
      |(s:ℝ)^2 * delta s y - s * (moment 2 y / 2)| ≤
        2/3*moment 3 y + 1/2*moment 4 y := by
  have hp : 0 < (s:ℝ) := by exact_mod_cast hs
  have hy := (shrink_pos hp k).le
  have ht := shrink_le hp k
  exact single_approximation hs hy ht
    (log_quad (div_nonneg hy hp.le) ((div_le_iff₀ hp).mpr (by linarith)))

theorem effect_bounds (hs : 0 < s) (k : ℕ) :
    0 ≤ effect s k ∧ s * effect s k ≤ moment 2 (shrink s k) + moment 3 (shrink s k) := by
  have hp : 0 < (s:ℝ) := by exact_mod_cast hs
  have hy := shrink_pos hp k
  have h := single_step hs k
  obtain ⟨hl,hu⟩ := B_bounds hy.le
  obtain ⟨ht,ht'⟩ := term_unit s k
  unfold effect
  refine ⟨mul_nonneg (mul_nonneg ht h.1) (zero_le_one.trans hl),?_⟩
  rw [← mul_assoc,mul_left_comm (s:ℝ) (term _ _)]
  have hb : term s k * ((s:ℝ) * delta s (shrink s k)) ≤ moment 2 (shrink s k) :=
    (mul_le_of_le_one_left (mul_nonneg hp.le h.1) ht').trans h.2.1
  refine (mul_le_mul hb hu (zero_le_one.trans hl) (moment_pos hy 2).le).trans_eq ?_
  unfold moment
  ring

theorem effect_sum (hs : 0 < s) : Summable (effect s) := by
  have hp : 0 < (s:ℝ) := by exact_mod_cast hs
  exact Summable.of_nonneg_of_le (fun i => (effect_bounds hs i).1)
    (fun i => (le_div_iff₀' hp).mpr (effect_bounds hs i).2)
    (((moment_shrink hp 1).1.add (moment_shrink hp 2).1).div_const s)

theorem residual_step (hs : 0 < s) (k : ℕ) :
    effect s k - term s k = residual s (k+1) - residual s k := by
  have hp : 0 < (s:ℝ) := by exact_mod_cast hs
  have e : (s:ℝ)/2^k = 2*shrink s k := by
    rw [shrink,pow_succ]
    ring
  unfold residual effect
  rw [e,doubling (shrink_pos hp k).le,term_next,delta_step hs]
  unfold shrink
  ring

theorem residual_limit (hs : 0 < s) : Tendsto (residual s) atTop (𝓝 0) := by
  have hp : 0 < (s:ℝ) := by exact_mod_cast hs
  have hu := ((summable_terms hs).tendsto_atTop_zero.mul_const (1+(s:ℝ)))
  rw [zero_mul] at hu
  refine squeeze_zero (fun k => mul_nonneg (term_unit s k).1
    (zero_le_one.trans (B_bounds (by positivity)).1)) (fun k => ?_) hu
  have he : (s:ℝ)/2^k ≤ s := div_le_self hp.le (one_le_pow₀ (by norm_num))
  exact mul_le_mul_of_nonneg_left
    ((B_bounds (by positivity)).2.trans (add_le_add_right he 1)) (term_unit s k).1

theorem replacement (hs : 0 < s) : series s - B s = ∑' k, effect s k := by
  have h₁ := ((effect_sum hs).hasSum.sub (summable_terms hs).hasSum).tendsto_sum_nat
  have h₂ := (residual_limit hs).sub_const (residual s 0)
  have he (k : ℕ) : ∑ i ∈ range k, (effect s i - term s i) = residual s k - residual s 0 := by
    simp only [residual_step hs]
    exact sum_range_sub (residual s) k
  simp_rw [he] at h₁
  have h := tendsto_nhds_unique h₁ h₂
  have h0 : residual s 0 = B s := by simp [residual,term]
  unfold series
  linarith only [h,h0]

end MO94143.Dyadic.Correction
