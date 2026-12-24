module

public import Math.Geometry.LobeTriangles.ContactDerivative

/-!
# Differentiating the maximal width

At an interior contact the contributions of the changing point cancel.
The same rational function governs both logarithmic derivatives.
-/

@[expose] public section
noncomputable section

namespace Lobe.Dual.Profile.Moving
open Real Filter Set
open scoped Topology

def beta (d u : ℝ) := (1-u) / (2*(1+d*(1-u)))

theorem balance {d t : ℝ} (hf : F d (t^2) = 0) :
    1 - ker d t = 2*t^2 * (1+d*(1-t^2)) * exp (-d*t^2) := by
  have he : exp (-d*t^2)*exp (d*t^2) = 1 := by
    rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
  unfold ker
  unfold F at hf
  linear_combination -exp (-d*t^2) * hf - he

theorem at_contact {d t : ℝ} (hp : Peak d t) (hd : 0 ≤ d) (hf : F d (t^2) = 0) :
    t^2 * ker d t / (1-ker d t) = beta d (t^2) := by
  have hc := sub_pos.mpr (ker_bounds hd hp.1).2
  have hr : 0 ≤ 1-t^2 := by nlinarith [hp.1.1, hp.1.2]
  have hz : 0 < 2*(1+d*(1-t^2)) := by positivity
  rw [beta, div_eq_div_iff hc.ne' hz.ne', balance hf, ker]
  ring

theorem moment_rate {d : ℝ} (hd : 0 ≤ d) :
    -deriv normJ d / normJ d = (M 1 d - M 2 d) / (M 0 d - M 1 d) ∧
    (M 1 d - M 2 d) / (M 0 d - M 1 d) = beta d (q d) := by
  have he : (M 1 d - M 2 d) / (M 0 d - M 1 d) = zed d := by
    rw [← den_eq, ← num_eq]
    rfl
  have hr : 0 < 1 - q d := sub_pos.mpr (q1 d)
  have hz : 0 < 2*(1+d*(1-q d)) := by positivity
  rw [he, (dJ d).deriv]
  constructor
  · have h := den_pos d
    field_simp
  rw [beta, eq_div_iff hz.ne']
  linarith [contact_aux d]

private lemma denominator {d z : ℝ} (hd : log 2 < d) (h : HasDerivAt point z d) :
    HasDerivAt (fun e => 1 - ker e (point e))
      ((1 - ker d (point d))*z/point d + point d^2*ker d (point d)) d := by
  have ht := (inside hd).1
  have hu := h.pow 2
  have hb := balance (t := point d) (vanishes hd.le)
  convert ((hu.const_sub 1).mul ((hasDerivAt_id' d).neg.mul hu).exp).const_sub 1 using 1
  · rfl
  simp only [Pi.pow_apply, Pi.neg_apply, Pi.mul_apply]
  rw [hb, ker]
  field_simp
  ring

theorem width_derivative {d : ℝ} (hd : log 2 < d) :
    HasDerivAt width (-width d * beta d (posSq d)) d := by
  have dp := (Real.log_pos (by norm_num : (1:ℝ)<2)).trans hd
  have hp := chosen dp.le
  have ht := hp.1.1
  have hc := sub_pos.mpr (ker_bounds dp.le hp.1).2
  have hw (e : ℝ) (he : 0 ≤ e) : width e = point e / (1 - ker e (point e)) :=
    (eq_div_iff (sub_pos.mpr (ker_bounds he (chosen he).1).2).ne').2 (width_eq (chosen he) he)
  have hh := derivative hd
  have hh' := hh.div (denominator hd hh) hc.ne'
  have eq : width =ᶠ[𝓝 d] (fun e => point e / (1 - ker e (point e))) := by
    filter_upwards [lt_mem_nhds dp] with e he using hw e (le_of_lt he)
  refine (hh'.congr_of_eventuallyEq eq).congr_deriv ?_
  rw [hw d dp.le, posSq, ← at_contact hp dp.le (vanishes hd.le)]
  field_simp
  ring

theorem width_rate {d : ℝ} (hd : log 2 < d) :
    -deriv width d / width d = posSq d * ker d (point d) / (1-ker d (point d)) ∧
    posSq d * ker d (point d) / (1-ker d (point d)) = beta d (posSq d) := by
  have dp := (Real.log_pos (by norm_num : (1:ℝ)<2)).trans hd
  have hp := width_pos dp.le
  have he := at_contact (chosen dp.le) dp.le (vanishes hd.le)
  refine ⟨?_, he⟩
  rw [(width_derivative hd).deriv, posSq, he]
  field_simp

end Lobe.Dual.Profile.Moving
end
