module

public import Math.Geometry.LobeTriangles.WidthDerivative

/-!
# The derivative test for the Gaussian profile

The polynomial multiplying the exponential can turn upwards near one.
Its endpoint value and the chord through any interior root determine
the signs without an assumption of monotonicity.
-/

@[expose] public section
noncomputable section

namespace Lobe.Dual.Profile.Moving
open Real Filter Set
open scoped Topology

def testB (d u : ℝ) := (1 + u + 2*d*u*(1-u))*exp (-d*u) - 1
def poly (d u : ℝ) := 1 + d - (5*d+2*d^2)*u + 2*d^2*u^2

theorem factored (d u : ℝ) : testB d u = F d u * exp (-d*u) := by
  have he : exp (d*u)*exp (-d*u) = 1 := by
    rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]
  rw [testB, F, sub_mul, he]

theorem endpoints (d : ℝ) : testB d 0 = 0 ∧ testB d 1 = 2*exp (-d)-1 := by
  norm_num [testB]

theorem derivative_B (d u : ℝ) :
    HasDerivAt (testB d) (poly d u * exp (-d*u)) u := by
  have hu := hasDerivAt_id' u
  have h := (hu.const_add 1).add ((hu.const_mul (2*d)).mul (hu.const_sub 1))
  convert (h.mul (hu.const_mul (-d)).exp).sub_const 1 using 1
  · rfl
  simp only [Pi.add_apply, Pi.mul_apply, poly]
  ring

theorem mild {d u : ℝ} (hd : 0 ≤ d) (hs : d ≤ 1/4) (hu : u ∈ Icc (0:ℝ) 1) :
    0 ≤ poly d u := by
  have hw : 0 ≤ 5 - 2*d*u := by nlinarith [hu.2]
  have h := mul_nonneg (mul_nonneg hd (sub_nonneg.mpr hu.2)) hw
  unfold poly
  linarith

private lemma chord_poly (d x y : ℝ) :
    (1-y)*poly d x = (1-x)*poly d y - (y-x)*poly d 1 +
      2*d^2*(y-x)*(1-x)*(1-y) := by
  unfold poly
  ring

theorem steep {d : ℝ} (hd : 1/4 < d) :
    ∃ r ∈ Ioo (0 : ℝ) 1, poly d r = 0 ∧
      (∀ x ∈ Ico (0:ℝ) r, 0 < poly d x) ∧ (∀ x ∈ Ioc r (1:ℝ), poly d x < 0) := by
  have h₀ : 0 < poly d 0 := by unfold poly; linarith
  have h₁ : poly d 1 < 0 := by unfold poly; linarith
  have hc : ContinuousOn (poly d) (Icc (0:ℝ) 1) := by unfold poly; fun_prop
  obtain ⟨r,hr,he⟩ := intermediate_value_Ioo' zero_le_one hc ⟨h₁,h₀⟩
  have hp := sub_pos.mpr hr.2
  refine ⟨r,hr,he,?_,?_⟩
  · intro x hx
    have ha := sub_pos.mpr hx.2
    have hb := sub_pos.mpr (hx.2.trans hr.2)
    have h := chord_poly d x r
    rw [he, mul_zero, zero_sub] at h
    apply pos_of_mul_pos_right _ hp.le
    rw [h]
    exact add_pos_of_pos_of_nonneg (neg_pos.mpr (mul_neg_of_pos_of_neg ha h₁)) (by positivity)
  intro x hx
  have ha := sub_pos.mpr hx.1
  have hb := sub_nonneg.mpr hx.2
  have h := chord_poly d r x
  rw [he,mul_zero] at h
  apply neg_of_mul_neg_right _ hp.le
  have hh : 0 ≤ 2*d^2*(x-r)*(1-r)*(1-x) := by positivity
  linarith [mul_neg_of_pos_of_neg ha h₁]

theorem contact_slope {d : ℝ} (hd : log 2 < d) :
    testB d (posSq d) = 0 ∧ deriv (testB d) (posSq d) < 0 := by
  have dp := (Real.log_pos (by norm_num : (1:ℝ)<2)).trans hd
  have hf := vanishes hd.le
  have hp := radial_neg dp (sq_pos_of_pos (inside hd).1) hf
  have he : poly d (posSq d) = radial d (posSq d) := by
    unfold poly radial
    unfold F at hf
    linear_combination -d * hf
  rw [factored, hf, zero_mul, (derivative_B d (posSq d)).deriv, he]
  exact ⟨rfl, mul_neg_of_neg_of_pos hp (Real.exp_pos _)⟩

end Lobe.Dual.Profile.Moving
end
