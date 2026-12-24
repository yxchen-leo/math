module

public import Math.Geometry.LobeTriangles.RealExponent

/-!
# The contact test and its quadratic

The derivative in the squared coordinate is minus one half of the
second derivative of the lobe in the original coordinate.
-/

@[expose] public section
noncomputable section
namespace Lobe.Fixed.Curvature
open Set Real Filter
open scoped Topology

variable {b d u x : ℝ}

theorem derivative_x (hb : b ∈ Ioo (0:ℝ) 1) (hx : x^2 ≤ 1) (d : ℝ) :
    HasDerivAt (abscissa b d) (-2*x*(rate b d (x^2)*wave b d (x^2))) x := by
  convert (derivative_shape hb hx d).comp (h := fun y : ℝ => y^2) x ((hasDerivAt_id' x).pow 2) using 1
  · rfl
  ring

theorem test_equation (hb : b ∈ Ioo (0:ℝ) 1) (hx : x^2 ≤ 1) (d : ℝ) :
    contact b d (x^2) = abscissa b d x - 1 - x * deriv (abscissa b d) x := by
  rw [(derivative_x hb hx d).deriv, abscissa, contact]
  ring

theorem explicit_test (b d u : ℝ) :
    contact b d u = (1+u+2*d*u*(1-u)/(1-b*u))*wave b d u - 1 := by
  unfold contact shape rate base
  ring

theorem derivative_test (hb : b ∈ Ioo (0:ℝ) 1) (hu : u ≤ 1) (d : ℝ) :
    HasDerivAt (contact b d) (-quad b d u / (base b u)^2 * wave b d u) u := by
  have h := (derivative_shape hb hu d).sub_const 1
  have he : contact b d = fun y =>
      shape b d y - 1 + 2*y*(rate b d y*wave b d y) := by
    funext y
    rw [contact, mul_assoc (2*y)]
  rw [he, ← numerator hb hu d]
  convert h.add (((hasDerivAt_id' u).const_mul 2).mul (derivative_product hb hu d)) using 1
  ring

theorem second_x (hb : b ∈ Ioo (0:ℝ) 1) (hx : x^2 < 1) (d : ℝ) :
    HasDerivAt (deriv (abscissa b d)) (2*quad b d (x^2) / (base b (x^2))^2 *
      wave b d (x^2)) x := by
  have hh := (derivative_product hb hx.le d).comp (h := fun y : ℝ => y^2) x ((hasDerivAt_id' x).pow 2)
  have ht := ((hasDerivAt_id' x).const_mul (-2)).mul hh
  have hc : ContinuousAt (fun x : ℝ => x^2) x := by fun_prop
  have he : deriv (abscissa b d) =ᶠ[𝓝 x]
      (fun y => -2*y*(rate b d (y^2)*wave b d (y^2))) := by
    filter_upwards [hc.eventually (gt_mem_nhds hx)] with y hy
    exact (derivative_x hb (le_of_lt hy) d).deriv
  refine (ht.congr_of_eventuallyEq he).congr_deriv ?_
  simp only [Function.comp_apply, Nat.cast_ofNat]
  linear_combination -2*wave b d (x^2) * numerator hb hx.le d

theorem second_identity (hb : b ∈ Ioo (0:ℝ) 1) (hx : x^2 < 1) (d : ℝ) :
    deriv (contact b d) (x^2) = -deriv (deriv (abscissa b d)) x / 2 ∧
    deriv (deriv (abscissa b d)) x /
      (2*(wave b d (x^2)/base b (x^2)^2)) = quad b d (x^2) := by
  rw [(derivative_test hb hx.le d).deriv, (second_x hb hx d).deriv]
  have hp := base_pos hb hx.le
  have he := positive_wave b d (x^2)
  constructor
  · ring
  field_simp

theorem test_endpoints (b d : ℝ) :
    contact b d 0 = 0 ∧ contact b d 1 = 2 * wave b d 1 - 1 := by
  constructor
  · simp [contact, shape, wave, phi, base]
  simp only [explicit_test, sub_self, mul_zero, zero_div, add_zero]
  ring

theorem quad_endpoints (b d : ℝ) :
    quad b d 0 = -(1+d) ∧ quad b d 1 = (1-b)*(4*d-(1-b)) := by
  unfold quad
  constructor <;> ring

end Lobe.Fixed.Curvature
end
