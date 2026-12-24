module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Analysis.DyadicSeries.DyMoment
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The expansion at one dyadic factor

The logarithmic remainder is estimated by monotonicity and the
exponential remainder by a quadratic polynomial. Scaling before
summing keeps the uniform error bound independent of s.
-/

@[expose] public section
noncomputable section
open Real Filter Finset Topology MeasureTheory
namespace MO94143.Dyadic.Correction

variable {x y : ℝ} {s k : ℕ}

theorem log_cubic {u : ℝ} (hu : 0 ≤ u) (hv : u ≤ 1/2) :
    -log (1-u)-u-u^2/2 ≤ 2/3*u^3 := by
  let f (x : ℝ) := log (1-x) + x + x^2/2 + x^3*(2/3)
  let g (x : ℝ) := -1/(1-x) + 1 + x + 2*x^2
  have hd (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) (1/2)) : HasDerivAt f (g x) x := by
    have he : 1-x ≠ 0 := by linarith [hx.2]
    have h := hasDerivAt_id' x
    have h' := ((((h.const_sub 1).log he).add h).add ((h.pow 2).div_const 2)).add
      ((h.pow 3).mul_const (2/3))
    exact h'.congr_deriv (by unfold g;norm_num;ring)
  have hm : MonotoneOn f (Set.Icc (0:ℝ) (1/2)) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := g) (convex_Icc _ _)
    · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt
    intro t ht
    have ht' := (interior_subset ht).2
    have hp : 0 < 1-t := by linarith
    have h : -(1+t+2*t^2) ≤ -1/(1-t) := by
      rw [le_div_iff₀ hp]
      linarith only [mul_nonneg (sq_nonneg t) (show 0 ≤ 1-2*t by linarith)]
    unfold g
    linarith
  have hh := hm (Set.left_mem_Icc.mpr (by norm_num)) ⟨hu,hv⟩ hu
  simp [f] at hh
  linarith

theorem exp_remainder (hx : 0 ≤ x) :
    0 ≤ x-(1-exp (-x)) ∧ x-(1-exp (-x)) ≤ x^2/2 := by
  refine ⟨by linarith only [Real.add_one_le_exp (-x)],?_⟩
  have he : 1+x+x^2/2 ≤ exp x := by
    simpa [sum_range_succ,Nat.factorial] using Real.sum_le_exp_of_nonneg hx 3
  have hn : 0 ≤ 1-x+x^2/2 := by linarith only [sq_nonneg (1-x)]
  have hh : 1 ≤ (1-x+x^2/2)*exp x := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left he hn)
    linarith only [show 0 ≤ x^4 by positivity]
  have h : exp (-x) ≤ 1-x+x^2/2 := by
    rw [Real.exp_neg,inv_eq_one_div,div_le_iff₀ (exp_pos _)]
    exact hh
  linarith

theorem excess_bounds (hs : 0 < s) (hy : 0 ≤ y) (hy' : y ≤ s/2)
    (hl : log (1-y/s) ≤ -(y/s)-(y/s)^2/2) :
    y^2/(2*s) ≤ excess s y ∧ excess s y ≤ y^2/s ∧
    0 ≤ excess s y-y^2/(2*s) ∧ excess s y-y^2/(2*s) ≤ 2*y^3/(3*s^2) := by
  have hp : 0 < (s:ℝ) := by exact_mod_cast hs
  have ht : y/s ≤ 1/2 := (div_le_iff₀ hp).mpr (by linarith)
  have hh := log_cubic (div_nonneg hy hp.le) ht
  have lb : y^2/(2*s) ≤ excess s y := by
    unfold excess
    field_simp at hl ⊢
    linarith only [hl]
  have ub : excess s y-y^2/(2*s) ≤ 2*y^3/(3*s^2) := by
    unfold excess
    field_simp at hh ⊢
    linarith only [hh]
  refine ⟨lb,?_,sub_nonneg.mpr lb,ub⟩
  have k : 2*y^3/(3*s^2) ≤ y^2/(2*s) := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hy' (sq_nonneg y),
      mul_nonneg (sq_nonneg y) hp.le]
  linarith only [ub,k,show y^2/(2*s) = (y^2/s)/2 by ring]

theorem delta_exp (hs : 0 < s) (hy : y ≤ s/2) :
    delta s y = exp (-y)*(1-exp (-(excess s y))) := by
  have hp : 0 < (s:ℝ) := by exact_mod_cast hs
  have ht : 0 < 1-y/s := sub_pos.mpr ((div_lt_one hp).mpr (by linarith))
  rw [delta,mul_sub,mul_one,← exp_add,← exp_log (pow_pos ht s),log_pow]
  unfold excess
  ring_nf

theorem single_approximation (hs : 0 < s) (hy : 0 ≤ y) (hy' : y ≤ s/2)
    (hl : log (1-y/s) ≤ -(y/s)-(y/s)^2/2) :
    0 ≤ delta s y ∧ s * delta s y ≤ moment 2 y ∧
      |(s:ℝ)^2 * delta s y - s * (moment 2 y / 2)| ≤
        2/3*moment 3 y + 1/2*moment 4 y := by
  have hp : 0 < (s:ℝ) := by exact_mod_cast hs
  obtain ⟨ha,hb,_,hc⟩ := excess_bounds hs hy hy' hl
  have h0 : 0 ≤ excess s y := (by positivity : 0 ≤ y^2/(2*s)).trans ha
  obtain ⟨h₁,h₂⟩ := exp_remainder h0
  rw [delta_exp hs hy']
  have he := (exp_pos (-y)).le
  have hx := mul_nonneg he (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr h0)))
  refine ⟨hx,?_,abs_le.mpr ⟨?_,?_⟩⟩
  · have h := mul_le_mul_of_nonneg_left (sub_nonneg.mp h₁) hp.le
    have t := (le_div_iff₀ hp).mp hb
    unfold moment
    linarith only [mul_le_mul_of_nonneg_left h he,mul_le_mul_of_nonneg_left t he]
  · have h := mul_le_mul_of_nonneg_left h₂ (sq_nonneg (s:ℝ))
    have ev := pow_le_pow_left₀ (mul_nonneg h0 hp.le) ((le_div_iff₀ hp).mp hb) 2
    rw [div_le_iff₀ (by positivity : (0:ℝ) < 2*s)] at ha
    have a := mul_le_mul_of_nonneg_left ha hp.le
    have hu : -(y^4/2) ≤ (s:ℝ)^2*(1-exp (-(excess s y))) - s*(y^2/2) := by
      linarith only [h,a,ev]
    unfold moment
    linarith only [mul_le_mul_of_nonneg_left hu he,
      mul_nonneg (show 0 ≤ y^3 by positivity) he]
  · have hg : (s:ℝ)^2*(1-exp (-(excess s y))) - s*(y^2/2) ≤ 2/3*y^3 := by
      field_simp at hc
      linarith only [hc,mul_le_mul_of_nonneg_left h₁ (sq_nonneg (s:ℝ))]
    unfold moment
    linarith only [mul_le_mul_of_nonneg_left hg he,
      mul_nonneg (show 0 ≤ y^4 by positivity) he]

end MO94143.Dyadic.Correction
