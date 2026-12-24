module

public import Math.Geometry.LobeTriangles.LobeQuadratic

/-!
# Existence, uniqueness and simplicity of the polynomial contact

The quadratic opens downwards and has opposite endpoint signs.
There is exactly one increasing piece of the contact test and one
decreasing piece. Its positive zero belongs to the second piece.
-/

@[expose] public section
noncomputable section
namespace Lobe.Fixed.Curvature
open Set Real Filter
open scoped Topology

variable {b d u x : ℝ}

structure Regular (b d : ℝ) : Prop where
  step : b ∈ Ioo (0:ℝ) 1
  degree : b < d
  inward : 1-b < 4*d
  rim : 2 * wave b d 1 < 1

theorem standard (hb : b ∈ Ioo (0:ℝ) 1) (hd : 1 < d) : Regular b d := by
  refine ⟨hb, hb.2.trans hd, by linarith [hb.1], ?_⟩
  have hp := (phi_bounds hb (show (1:ℝ) ∈ Icc (0:ℝ) 1 from ⟨zero_le_one,le_rfl⟩)).1
  have he : 2 < exp (d * phi b 1) :=
    lt_of_lt_of_le (by nlinarith) (Real.add_one_le_exp _)
  rwa [wave, neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _), one_mul]

private lemma concave (b d x y : ℝ) :
    (1-x)*quad b d y = (1-y)*quad b d x + (y-x)*quad b d 1 +
      (b+2*d)*(d+b)*(y-x)*(1-y)*(1-x) := by
  unfold quad
  ring

theorem cut (h : Regular b d) :
    ∃ v ∈ Ioo (0:ℝ) 1, quad b d v = 0 ∧
      (∀ x ∈ Ico (0:ℝ) v, quad b d x < 0) ∧ (∀ x ∈ Ioc v (1:ℝ), 0 < quad b d x) := by
  have hp := h.step.1
  have hd := hp.trans h.degree
  have h₀ : quad b d 0 < 0 := by rw [(quad_endpoints b d).1]; linarith
  have h₁ : 0 < quad b d 1 := by
    rw [(quad_endpoints b d).2]
    exact mul_pos (sub_pos.mpr h.step.2) (sub_pos.mpr h.inward)
  have hc : ContinuousOn (quad b d) (Icc (0:ℝ) 1) := by unfold quad; fun_prop
  obtain ⟨v,hv,he⟩ := intermediate_value_Ioo zero_le_one hc ⟨h₀,h₁⟩
  have hw := sub_pos.mpr hv.2
  refine ⟨v,hv,he,?_,?_⟩
  · intro x hx
    have ha := sub_pos.mpr hx.2
    have hb := sub_pos.mpr (hx.2.trans hv.2)
    have hh := concave b d x v
    rw [he, mul_zero] at hh
    have hm : 0 ≤ (b+2*d)*(d+b)*(v-x)*(1-v)*(1-x) := by positivity
    apply neg_of_mul_neg_right _ hw.le
    linarith [mul_pos ha h₁]
  intro x hx
  have ha := sub_pos.mpr hx.1
  have hb := sub_nonneg.mpr hx.2
  have hh := concave b d v x
  rw [he, mul_zero, zero_add] at hh
  apply pos_of_mul_pos_right _ hw.le
  rw [hh]
  exact add_pos_of_pos_of_nonneg (mul_pos ha h₁) (by positivity)

theorem test_continuous (hb : b ∈ Ioo (0:ℝ) 1) (d : ℝ) :
    ContinuousOn (contact b d) (Icc (0:ℝ) 1) :=
  fun _ hu => (derivative_test hb hu.2 d).continuousAt.continuousWithinAt

theorem peak_test (h : Regular b d) :
    ∃ r ∈ Ioo (0:ℝ) 1, contact b d r = 0 ∧ 0 < quad b d r ∧
      (∀ u ∈ Ioo (0:ℝ) r, 0 < contact b d u) ∧
      (∀ u ∈ Ioc r (1:ℝ), contact b d u < 0) := by
  obtain ⟨v,hv,_,hlo,hhi⟩ := cut h
  have hc := test_continuous h.step d
  have hinc : StrictMonoOn (contact b d) (Icc (0:ℝ) v) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (hc.mono (Icc_subset_Icc_right hv.2.le))
    rw [interior_Icc]
    intro u hu
    have h₁ := (hu.2.trans hv.2).le
    rw [(derivative_test h.step h₁ d).deriv]
    exact mul_pos (div_pos (neg_pos.mpr (hlo u ⟨hu.1.le,hu.2⟩))
      (sq_pos_of_pos (base_pos h.step h₁))) (positive_wave _ _ _)
  have hdec : StrictAntiOn (contact b d) (Icc v (1:ℝ)) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (hc.mono (Icc_subset_Icc_left hv.1.le))
    rw [interior_Icc]
    intro u hu
    rw [(derivative_test h.step hu.2.le d).deriv]
    exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (neg_neg_of_pos (hhi u ⟨hu.1,hu.2.le⟩))
      (sq_pos_of_pos (base_pos h.step hu.2.le))) (positive_wave _ _ _)
  have hpos (x : ℝ) (hx : x ∈ Ioc (0:ℝ) v) : 0 < contact b d x := by
    rw [← (test_endpoints b d).1]
    exact hinc ⟨le_rfl,hv.1.le⟩ ⟨hx.1.le,hx.2⟩ hx.1
  have hn : contact b d 1 < 0 := by
    rw [(test_endpoints b d).2]
    exact sub_neg.mpr h.rim
  obtain ⟨r,hr,he⟩ := intermediate_value_Ioo' hv.2.le (hc.mono (Icc_subset_Icc_left hv.1.le))
    ⟨hn,hpos v ⟨hv.1,le_rfl⟩⟩
  have hm : r ∈ Icc v (1:ℝ) := ⟨hr.1.le, hr.2.le⟩
  refine ⟨r, ⟨hv.1.trans hr.1,hr.2⟩,he,hhi r ⟨hr.1,hr.2.le⟩,?_,?_⟩
  · intro u hu
    rcases le_total u v with hl|hl
    · exact hpos u ⟨hu.1,hl⟩
    exact he ▸ hdec ⟨hl,(hu.2.trans hr.2).le⟩ hm hu.2
  intro u hu
  exact he ▸ hdec hm ⟨(hr.1.trans hu.1).le,hu.2⟩ hu.1

end Lobe.Fixed.Curvature
end
