module

public import Math.Geometry.LobeTriangles.ContactTest

/-!
# Logarithmic slope and the height test

The half-height test is made at an arbitrary interior point. The
logarithmic slope also gives strict decrease from the contact to the rim.
-/

@[expose] public section
noncomputable section

namespace Lobe.Dual.Profile.Moving
open Real Filter Set
open scoped Topology

def falling (d x : ℝ) := 2*x^2/(1-x^2) + 2*d*x^2

theorem dk (d x : ℝ) :
    HasDerivAt (ker d) (-2*x*(1+d*(1-x^2))*exp (-d*x^2)) x := by
  have h := (hasDerivAt_id' x).pow 2
  convert (h.const_sub 1).mul (h.const_mul (-d)).exp using 1
  · rfl
  simp only [Pi.pow_apply]
  ring

theorem identity_B (d x : ℝ) :
    testB d (x^2) = ker d x - 1 - x*deriv (ker d) x := by
  rw [(dk d x).deriv, ker, testB]
  ring

theorem quotient {d x : ℝ} (hd : 0 ≤ d) (hx : x ∈ Ioc (0:ℝ) 1) :
    HasDerivAt (fun t => t / (1-ker d t))
      (-testB d (x^2) / (1-ker d x)^2) x := by
  have h := sub_pos.mpr (ker_bounds hd hx).2
  convert (hasDerivAt_id' x).div ((dk d x).const_sub 1) h.ne' using 1
  rw [identity_B, (dk d x).deriv]
  congr 1
  ring

private lemma interior_pos (d : ℝ) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    0 < ker d x :=
  mul_pos (by nlinarith [hx.1,hx.2]) (Real.exp_pos _)

theorem log_slope (d : ℝ) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    -x * deriv (ker d) x / ker d x = falling d x ∧
      -2*log (ker d x) ≤ falling d x := by
  have hp : 0 < 1-x^2 := by nlinarith [hx.1,hx.2]
  have he := Real.exp_pos (-d*x^2)
  have hh := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at hh
  unfold falling
  rw [(dk d x).deriv, ker, Real.log_mul hp.ne' he.ne', Real.log_exp]
  constructor
  · field_simp
  have h : -log (1-x^2) ≤ x^2/(1-x^2) := by
    refine hh.trans (le_of_eq ?_)
    field_simp
    ring
  rw [mul_div_assoc]
  linarith

theorem half_test (d : ℝ) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (he : ker d x = 1/2) :
    1 < falling d x ∧ 0 < testB d (x^2) := by
  obtain ⟨h₁,h₂⟩ := log_slope d hx
  have hl := Real.log_lt_sub_one_of_pos (by norm_num : (0:ℝ)<1/2)
    (by norm_num : (1:ℝ)/2≠1)
  rw [he] at h₂ h₁
  have h : 1 < falling d x := by linarith
  refine ⟨h,?_⟩
  rw [identity_B, he]
  linarith

theorem slope_strict {d : ℝ} (hd : 0 ≤ d) :
    StrictMonoOn (falling d) (Ioo (0:ℝ) 1) := by
  intro x hx y hy h
  have hs : x^2 < y^2 := by nlinarith [hx.1]
  have ha : 0 < 1-x^2 := by nlinarith [hx.1,hx.2]
  have hb : 0 < 1-y^2 := by nlinarith [hy.1,hy.2]
  exact add_lt_add_of_lt_of_le ((div_lt_div_iff₀ ha hb).2 (by linarith))
    (mul_le_mul_of_nonneg_left hs.le (by positivity))

theorem strict_fall {d : ℝ} (hd : log 2 < d) :
    StrictAntiOn (fun y => y * ker d y) (Icc (point d) 1) := by
  have dp := (Real.log_pos (by norm_num : (1:ℝ)<2)).trans hd
  have ht := inside hd
  have hp := chosen dp.le
  have hs : 1 < falling d (point d) := by
    rw [← (log_slope d ht).1, lt_div_iff₀ (interior_pos d ht)]
    have hb := (contact_slope hd).1
    rw [posSq, identity_B] at hb
    linarith [hp.half dp.le]
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
  · exact (continuous_id.mul (ker_cont d)).continuousOn
  intro x hx
  rw [interior_Icc] at hx
  have hx' : x ∈ Ioo (0:ℝ) 1 := ⟨ht.1.trans hx.1,hx.2⟩
  have hr := hs.trans (slope_strict dp.le ht hx' hx.1)
  rw [← (log_slope d hx').1, lt_div_iff₀ (interior_pos d hx'), (dk d x).deriv] at hr
  have hh := (hasDerivAt_id' x).mul (dk d x)
  change deriv ((fun y : ℝ => y) * ker d) x < 0
  rw [hh.deriv]
  linarith

end Lobe.Dual.Profile.Moving
end
