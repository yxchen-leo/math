module

public import Math.Geometry.LobeTriangles.LobeBracket

/-!
# Bounds on the Hessian throughout a cell

Only the bracket, the lower endpoint for the exponent parameter,
and the uniform lower bound on the base enter the lower estimate for
the mixed partial. The reciprocal term in the spatial partial has
a negative sign, so the upper bound uses the right endpoint.
-/

@[expose] public section
noncomputable section
namespace Lobe.Fixed.Curvature
open Set Real Filter
open scoped Topology

variable {b d u x : ℝ}
variable {a c l r : ℝ}

def oddsBound (a l : ℝ) := 1/(2*l*(1/(1-l)+a))
def mixedBound (a l : ℝ) := 1/2-(1/beta-1/2)*oddsBound a l
def spatialBound (a c l r : ℝ) :=
  oddsBound a l*(2*c/(beta*(1-r))+c^2/beta^2)-1/(4*r^2)

theorem odds_bound (hb : b ∈ Ioc (0:ℝ) (1/10000)) (hc : Cell a c l r)
    (hd : d ∈ Icc a c) :
    odds b d (root b d) ∈ Ioc (0:ℝ) (oddsBound a l) := by
  have h := regular_cell hb hc hd
  obtain ⟨hu,hz,_⟩ := root_spec h
  have hp := range_shape h.step (h.step.1.trans h.degree).le hu
  refine ⟨div_pos hp.1 (sub_pos.mpr hp.2),?_⟩
  have hs := bracket hb hc hd
  have ha : 0 < a := by linarith [hc.low]
  have hl := hc.left
  have hm := sub_pos.mpr (hc.mid.trans hc.right)
  have ht := sub_pos.mpr hu.2
  have hk := base_pos h.step hu.2.le
  have he : a ≤ d/base b (root b d) :=
    (le_div_iff₀ hk).mpr ((mul_le_of_le_one_right ha.le
      (base_bounds hb ⟨hu.1.le,hu.2.le⟩).2).trans hd.1)
  rw [odds_formula h.step (h.step.1.trans h.degree).le hu hz,oddsBound]
  apply one_div_le_one_div_of_le (by positivity)
  exact mul_le_mul (by linarith [hs.1]) (add_le_add (one_div_le_one_div_of_le ht
    (by linarith [hs.1])) he) (by positivity) (by linarith [hu.1])

theorem mixed_bound (hb : b ∈ Ioc (0:ℝ) (1/10000)) (hc : Cell a c l r)
    (hd : d ∈ Icc a c) :
    mixedBound a l ≤ UD b d (root b d) := by
  have h := regular_cell hb hc hd
  obtain ⟨hu,hz,_⟩ := root_spec h
  have hp := range_shape h.step (h.step.1.trans h.degree).le hu
  have hs := odds_bound hb hc hd
  have hf := (phi_cell hb ⟨hu.1.le,hu.2.le⟩).1
  have he : 1/2 ≤ phi b (root b d)/(2*root b d) := by
    rw [le_div_iff₀ (by linarith [hu.1])]
    linarith
  have hg := one_div_le_one_div_of_le beta_pos (base_bounds hb ⟨hu.1.le,hu.2.le⟩).1
  have hk := mul_le_mul_of_nonneg_right he
    (show 0 ≤ 1+odds b d (root b d) by linarith [hs.1])
  have ht := mul_le_mul_of_nonneg_right hg hs.1.le
  have hm := mul_le_mul_of_nonneg_left hs.2 (show 0 ≤ 1/beta-1/2 by norm_num [beta])
  rw [mixed_formula hu.1 hp.2 hz,mixedBound]
  linarith only [hk,ht,hm]

theorem spatial_bound (hb : b ∈ Ioc (0:ℝ) (1/10000)) (hc : Cell a c l r)
    (hd : d ∈ Icc a c) :
    UU b d (root b d) ∈ Ioc (0:ℝ) (spatialBound a c l r) := by
  have h := regular_cell hb hc hd
  obtain ⟨hu,hz,_⟩ := root_spec h
  have hp := range_shape h.step (h.step.1.trans h.degree).le hu
  have hs := odds_bound hb hc hd
  have hf := bracket hb hc hd
  have hr := hf.2.le
  have hw := hu.1
  have hv := sub_pos.mpr hc.right
  have he := sub_pos.mpr hu.2
  have hn := h.step.1.trans h.degree
  have hm := sub_pos.mpr h.degree
  have hy := base_pos h.step hu.2.le
  have hk := (base_bounds hb ⟨hu.1.le,hu.2.le⟩).1
  have ht := beta_pos
  have hx := hn.trans_le hd.2
  have hz' : 0 < oddsBound a l := hs.1.trans_le hs.2
  refine ⟨(at_root h).2.2.2.2,?_⟩
  rw [spatial_formula h.step hu hp.2 hz,spatialBound]
  apply sub_le_sub
  · apply mul_le_mul hs.2 _ (by positivity) hz'.le
    rw [show 2*c/(beta*(1-r))=2*c*(1/beta)/(1-r) by field_simp,
      show c^2/beta^2 = c*c*(1/beta)^2 by ring]
    have hc' := hd.2
    have hi := (sub_le_self d hb.1.le).trans hd.2
    gcongr
  exact one_div_le_one_div_of_le (by positivity) (by gcongr)

theorem parameter_bound (hb : b ∈ Ioc (0:ℝ) (1/10000)) (hc : Cell a c l r)
    (hd : d ∈ Icc a c) :
    DD b d (root b d) ≤ (r/beta)^2*oddsBound a l*(1+oddsBound a l) := by
  obtain ⟨hu,_,_⟩ := root_spec (regular_cell hb hc hd)
  obtain ⟨hs,ht⟩ := odds_bound hb hc hd
  have hr := (bracket hb hc hd).2
  obtain ⟨he,hf⟩ := phi_cell hb ⟨hu.1.le,hu.2.le⟩
  have hp := hu.1.trans_le he
  have hy := hf.trans (div_le_div_of_nonneg_right hr.le beta_pos.le)
  have hz := hs.trans_le ht
  unfold DD
  gcongr

end Lobe.Fixed.Curvature
end
