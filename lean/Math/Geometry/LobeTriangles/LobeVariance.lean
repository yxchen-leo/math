module

public import Math.Geometry.LobeTriangles.LobeMoment

/-!
# The second derivative of the optimal log ratio

Differentiating the normalizing integral twice yields the variance
under the lobe density. The common factor two in the moments cancels.
-/

@[expose] public section
noncomputable section
namespace Lobe.Fixed.Curvature
open Set Real Filter
open scoped Topology

variable {b d u x : ℝ}
open intervalIntegral
open MeasureTheory (volume)

def mean (b d : ℝ) := moment b 1 d / moment b 0 d
def variance (b d : ℝ) := moment b 2 d / moment b 0 d - mean b d ^ 2
def optimum (b d : ℝ) := logWidth b d - log (moment b 0 d)

theorem half_integral (hb : b ∈ Ioo (0:ℝ) 1) (k : ℕ) (d : ℝ) :
    moment b k d = 2 * ∫ x in (0:ℝ)..1, phi b (x^2)^k * abscissa b d x := by
  have hc := continuous_weight hb k d
  have he : (∫ x in (-1:ℝ)..0, weight b k d x) = ∫ x in (0:ℝ)..1, weight b k d x := by
    have h := integral_comp_neg (weight b k d) (a := 0) (b := 1)
    rw [neg_zero] at h
    rw [← h]
    apply intervalIntegral.integral_congr
    intro x _
    simp only [weight,clip,neg_sq]
  rw [moment, ← integral_add_adjacent_intervals
    (hc.intervalIntegrable (-1) 0) (hc.intervalIntegrable 0 1), he, ← two_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le zero_le_one] at hx
  have ha : x ∈ Icc (-1:ℝ) 1 := ⟨by linarith [hx.1],hx.2⟩
  simp only [weight,clip_eq ha,abscissa]

theorem positive_density (hb : b ∈ Ioo (0:ℝ) 1) (d : ℝ) :
    (∫ x in (0:ℝ)..1, 2*abscissa b d x / moment b 0 d) = 1 := by
  rw [integral_div, integral_const_mul]
  apply (div_eq_one_iff_eq (positive_mass hb d).ne').2
  simpa only [pow_zero, one_mul] using (half_integral hb 0 d).symm

theorem squared_deviation (hb : b ∈ Ioo (0:ℝ) 1) (d : ℝ) :
    variance b d = ∫ x in (0:ℝ)..1, (phi b (x^2)-mean b d)^2 *
      (2*abscissa b d x / moment b 0 d) := by
  have hi (k : ℕ) : IntervalIntegrable (weight b k d) volume 0 1 :=
    (continuous_weight hb k d).intervalIntegrable _ _
  have hm (k : ℕ) : 2 * (∫ x in (0:ℝ)..1, weight b k d x) = moment b k d := by
    rw [half_integral hb k d]
    congr 1
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    have ha : x ∈ Icc (-1:ℝ) 1 := ⟨by linarith [hx.1],hx.2⟩
    simp only [weight,clip_eq ha,abscissa]
  let m := mean b d
  trans (∫ x in (0:ℝ)..1, weight b 2 d x - 2*m*weight b 1 d x + m^2*weight b 0 d x)
      * 2 / moment b 0 d
  · rw [integral_add ((hi 2).sub ((hi 1).const_mul _)) ((hi 0).const_mul _),
      integral_sub (hi 2) ((hi 1).const_mul _), integral_const_mul, integral_const_mul]
    have hp := positive_mass hb d
    unfold variance m mean
    rw [show (∫ x in (0:ℝ)..1, weight b 2 d x) = moment b 2 d / 2 by linarith [hm 2],
        show (∫ x in (0:ℝ)..1, weight b 1 d x) = moment b 1 d / 2 by linarith [hm 1],
        show (∫ x in (0:ℝ)..1, weight b 0 d x) = moment b 0 d / 2 by linarith [hm 0]]
    field_simp
    ring
  rw [← integral_mul_const, ← integral_div]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le zero_le_one] at hx
  have ha : x ∈ Icc (-1:ℝ) 1 := ⟨by linarith [hx.1],hx.2⟩
  simp only [weight,clip_eq ha,abscissa,m]
  ring

theorem mean_derivative (hb : b ∈ Ioo (0:ℝ) 1) (d : ℝ) :
    HasDerivAt (mean b) (-variance b d) d := by
  have hp := positive_mass hb d
  convert (derivative_moment hb 1 d).div (derivative_moment hb 0 d) hp.ne' using 1
  · rfl
  unfold variance mean
  norm_num
  field_simp
  ring

theorem first_optimum (h : Regular b d) :
    HasDerivAt (optimum b) (LD b d (root b d) + mean b d) d := by
  have hd := (first_width h).sub ((derivative_moment h.step 0 d).log (positive_mass h.step d).ne')
  convert hd using 1
  · rfl
  simp only [mean,Nat.zero_add,neg_div,sub_neg_eq_add]

theorem second_optimum (h : Regular b d) :
    HasDerivAt (deriv (optimum b))
      (DD b d (root b d) - UD b d (root b d)^2 / UU b d (root b d) - variance b d) d := by
  have heq : deriv (optimum b) =ᶠ[𝓝 d] deriv (logWidth b) + mean b := by
    filter_upwards [regular_near h] with e he
    rw [Pi.add_apply,(first_optimum he).deriv,(first_width he).deriv]
  rw [sub_eq_add_neg]
  exact ((second_width h).add (mean_derivative h.step d)).congr_of_eventuallyEq heq

end Lobe.Fixed.Curvature
end
