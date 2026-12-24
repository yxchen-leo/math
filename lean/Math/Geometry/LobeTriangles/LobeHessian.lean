module

public import Math.Geometry.LobeTriangles.LobePartials

/-!
# The Hessian at contact

The implicit derivative is the negative quotient of the mixed
and second spatial partials. All divisions use strict inequalities.
-/

@[expose] public section
noncomputable section
namespace Lobe.Fixed.Curvature
open Set Real Filter
open scoped Topology

variable {b d u x : ℝ}

theorem at_root (h : Regular b d) :
    0 < root b d ∧ root b d < 1 ∧ shape b d (root b d) ∈ Ioo (0:ℝ) 1 ∧
    LU b d (root b d) = 0 ∧ 0 < UU b d (root b d) := by
  obtain ⟨hu,he,_⟩ := root_spec h
  have hp := range_shape h.step (h.step.1.trans h.degree).le hu
  refine ⟨hu.1,hu.2,hp,?_,div_pos (neg_pos.mpr (negative_test h))
    (mul_pos (mul_pos (by norm_num) hu.1) (sub_pos.mpr hp.2))⟩
  rw [LU,he,neg_zero,zero_div]

theorem critical_equation (hu : 0 < u) (hz : contact b d u = 0) :
    rate b d u * wave b d u = (1 - shape b d u)/(2*u) := by
  rw [eq_div_iff (by positivity : 2*u ≠ 0)]
  unfold contact at hz
  linarith

theorem odds_formula (hb : b ∈ Ioo (0:ℝ) 1) (hd : 0 ≤ d)
    (hu : u ∈ Ioo (0:ℝ) 1) (hz : contact b d u = 0) :
    odds b d u = 1 / (2*u*(1/(1-u)+d/base b u)) := by
  have hp := sub_pos.mpr (range_shape hb hd hu).2
  have hr := base_pos hb hu.2.le
  have hy := sub_pos.mpr hu.2
  have ht := hu.1
  have he : (1/(1-u)+d/base b u)*shape b d u = rate b d u * wave b d u := by
    rw [shape,rate]
    field_simp
  rw [odds,div_eq_div_iff hp.ne' (by positivity),mul_comm (shape b d u),mul_assoc,
    he,critical_equation ht hz,mul_div_cancel₀ _ (by positivity : 2*u≠0),one_mul]

theorem mixed_formula (hu : 0 < u) (hp : shape b d u < 1)
    (hz : contact b d u = 0) :
    UD b d u = phi b u / (2*u) * (1+odds b d u) - 1/base b u * odds b d u := by
  have hs := sub_pos.mpr hp
  rw [UD,testD,hz,odds]
  field_simp
  ring

theorem mixed_eq (hu : 0 < u) (hp : shape b d u < 1)
    (hz : contact b d u = 0) : mixed b d u = UD b d u := by
  have hs := sub_pos.mpr hp
  rw [mixed_formula hu hp hz, mixed, mul_assoc (phi b u),critical_equation hu hz,odds]
  field_simp
  ring

theorem spatial_formula (hb : b ∈ Ioo (0:ℝ) 1) (hu : u ∈ Ioo (0:ℝ) 1)
    (hp : shape b d u < 1) (hz : contact b d u = 0) :
    UU b d u = odds b d u * (2*d*(1/base b u)/(1-u) +
      d*(d-b)*(1/base b u)^2) - 1/(4*u^2) := by
  have ht := hu.1
  have hs := sub_pos.mpr hp
  have hy := sub_pos.mpr hu.2
  have hr := base_pos hb hu.2.le
  calc
    UU b d u = bend b d u * wave b d u/(1-shape b d u) - 1/(4*u^2) := by
      rw [UU,testU,← numerator hb hu.2.le d,sub_mul,critical_equation ht hz]
      field_simp
      ring
    _ = _ := by
      rw [odds,bend,shape]
      rw [shape] at hs
      field_simp

theorem velocity (h : Regular b d) :
    HasDerivAt (root b) (-UD b d (root b d) / UU b d (root b d)) d := by
  obtain ⟨hu,_,hp,_,_⟩ := at_root h
  have ht := sub_pos.mpr hp.2
  have hm := (negative_test h).ne
  refine (derivative_root h).congr_deriv ?_
  rw [UD,UU]
  field_simp

end Lobe.Fixed.Curvature
end
