module

public import Math.Geometry.LobeTriangles.ContactPoint
public import Mathlib.Analysis.Calculus.DSlope

/-!
# Dependence of the contact on the Gaussian parameter

The divided difference of the exponential extends to the diagonal.
The contact equation then gives a difference quotient whose denominator
tends to a strictly negative number.
-/

@[expose] public section
noncomputable section

namespace Lobe.Dual.Profile.Moving
open Real Filter Set
open scoped Topology

def radial (d u : ℝ) := 1 + 2*d*(1-2*u) - d*exp (d*u)
def axial (d u : ℝ) := 2*u*(1-u) - u*exp (d*u)

theorem radial_neg {d u : ℝ} (hd : 0 < d) (hu : 0 < u) (hf : F d u = 0) :
    radial d u < 0 := by
  have he : exp (d*u) * (1-d*u) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(d*u))) (Real.exp_pos (d*u)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
    rwa [sub_eq_neg_add]
  have hn : 0 < 2*d*u^2 := by positivity
  apply neg_of_mul_neg_right _ hu.le
  rw [F] at hf
  unfold radial
  linarith

private def sec (d u e v : ℝ) := dslope exp (d*u) (e*v)
private def first (d u e v : ℝ) := 1 + 2*d*(1-u-v) - d*sec d u e v
private def second (d u e v : ℝ) := 2*v*(1-v) - v*sec d u e v

private lemma delta (d u e v : ℝ) :
    F e v - F d u = (v-u) * first d u e v + (e-d) * second d u e v := by
  have h := sub_smul_dslope exp (d*u) (e*v)
  rw [smul_eq_mul] at h
  unfold first second sec F
  linear_combination h

def velocity (d : ℝ) := -axial d (posSq d) / radial d (posSq d)

theorem sq_derivative {d : ℝ} (hd : log 2 < d) : HasDerivAt posSq (velocity d) d := by
  have dp := (Real.log_pos (by norm_num : (1:ℝ)<2)).trans hd
  have hr := radial_neg dp (sq_pos_of_pos (inside hd).1) (vanishes hd.le)
  have hu := continuous_sq hd.le
  have hc : ContinuousAt (fun e => sec d (posSq d) e (posSq e)) d := by
    have hh : ContinuousAt (dslope exp (d*posSq d)) (d*posSq d) :=
      continuousAt_dslope_same.2 Real.differentiableAt_exp
    have hmul : ContinuousAt (fun e : ℝ => e * posSq e) d := by fun_prop
    exact ContinuousAt.comp (f := fun e => e * posSq e) (g := dslope exp (d*posSq d)) hh hmul
  let a := fun e => first d (posSq d) e (posSq e)
  let b := fun e => second d (posSq d) e (posSq e)
  have ha : ContinuousAt a d := by unfold a first; fun_prop
  have hb : ContinuousAt b d := by unfold b second; fun_prop
  have ea : a d = radial d (posSq d) := by
    simp only [a, first, sec, dslope_same, Real.deriv_exp, radial]
    ring
  have eb : b d = axial d (posSq d) := by
    simp only [b, second, sec, dslope_same, Real.deriv_exp, axial]
  have han : a d < 0 := ea ▸ hr
  have ht : ContinuousAt (fun e => -b e / a e) d := hb.neg.div ha han.ne
  rw [hasDerivAt_iff_tendsto_slope, velocity, ← ea, ← eb]
  refine (ht.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  have he : ∀ᶠ e in 𝓝 d, log 2 < e := lt_mem_nhds hd
  have hn : ∀ᶠ e in 𝓝 d, a e < 0 := ha.eventually (gt_mem_nhds han)
  filter_upwards [he.filter_mono nhdsWithin_le_nhds, hn.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with e h h₁ h₂
  have hn' : e ≠ d := h₂
  have h₀ := delta d (posSq d) e (posSq e)
  rw [vanishes hd.le, vanishes h.le, sub_self] at h₀
  change 0 = _ * a e + _ * b e at h₀
  rw [slope_def_field, div_eq_div_iff h₁.ne (sub_ne_zero.mpr hn')]
  linarith

theorem derivative {d : ℝ} (hd : log 2 < d) :
    HasDerivAt point (velocity d / (2 * point d)) d := by
  have hp : 0 < posSq d := sq_pos_of_pos (inside hd).1
  have h := (sq_derivative hd).sqrt hp.ne'
  have e : (fun x => √(posSq x)) = point := by
    funext x
    have h₁ : 0 ≤ point x := by
      by_cases hx : 0 ≤ x
      · exact (chosen hx).1.1.le
      simp [point, hx]
    exact Real.sqrt_sq h₁
  rw [e, show √(posSq d) = point d from congrFun e d] at h
  exact h

end Lobe.Dual.Profile.Moving
end
