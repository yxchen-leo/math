module

public import Math.Geometry.LobeTriangles.LobeVariance

/-!
# The logarithmic slope for a polynomial lobe

The calculation works for all admissible real exponents. At half
height the test is positive. Beyond contact the product of height and
abscissa decreases strictly.
-/

@[expose] public section
noncomputable section
namespace Lobe.Fixed.Curvature
open Set Real Filter
open scoped Topology

variable {b d u x : ℝ}

def falling (b d u : ℝ) := 2*u/(1-u) + 2*d*u/base b u
def point (b d : ℝ) := √(root b d)

theorem point_sq (h : Regular b d) : point b d ^ 2 = root b d :=
  Real.sq_sqrt (root_spec h).1.1.le

theorem point_mem (h : Regular b d) : point b d ∈ Ioo (0:ℝ) 1 := by
  have hs : 0 < point b d := Real.sqrt_pos.2 (root_spec h).1.1
  exact ⟨hs,by nlinarith [point_sq h, (root_spec h).1.2]⟩

theorem sq_in (hx : x ∈ Ioo (0:ℝ) 1) : x^2 ∈ Ioo (0:ℝ) 1 :=
  ⟨sq_pos_of_pos hx.1,by nlinarith [hx.1,hx.2]⟩

theorem log_slope (h : Regular b d) (hx : x ∈ Ioo (0:ℝ) 1) :
    -x * deriv (abscissa b d) x / abscissa b d x = falling b d (x^2) ∧
    -2 * log (abscissa b d x) ≤ falling b d (x^2) := by
  obtain ⟨hx₁,hx₂⟩ := sq_in hx
  have hp := sub_pos.mpr hx₂
  have hb := base_pos h.step hx₂.le
  have he := positive_wave b d (x^2)
  have hd := h.step.1.trans h.degree
  have ha : -log (1-x^2) ≤ x^2/(1-x^2) := by
    have hh := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
    rw [Real.log_inv] at hh
    refine hh.trans (le_of_eq ?_)
    field_simp
    ring
  have hc := mul_le_mul_of_nonneg_left (phi_bounds h.step ⟨hx₁.le,hx₂.le⟩).2 hd.le
  rw [(derivative_x h.step hx₂.le d).deriv,abscissa,shape,
    Real.log_mul hp.ne' he.ne',wave,Real.log_exp]
  constructor
  · unfold rate falling
    have he' := Real.exp_pos (-d*phi b (x^2))
    field_simp
  unfold falling
  rw [mul_div_assoc, mul_div_assoc]
  linarith

theorem half (h : Regular b d) (hx : x ∈ Ioo (0:ℝ) 1) (he : abscissa b d x = 1/2) :
    1 < falling b d (x^2) ∧ 0 < contact b d (x^2) ∧ x < point b d := by
  obtain ⟨ha,hb⟩ := log_slope h hx
  have hl := Real.log_lt_sub_one_of_pos (by norm_num : (0:ℝ)<1/2)
    (by norm_num : (1:ℝ)/2≠1)
  rw [he] at hb ha
  have hu := sq_in hx
  have hs : 1 < falling b d (x^2) := by linarith
  have ht : 0 < contact b d (x^2) := by
    rw [test_equation h.step hu.2.le d,he]
    linarith
  refine ⟨hs,ht,?_⟩
  have hh : x^2 < root b d := by
    rcases lt_trichotomy (x^2) (root b d) with hu'|hu'|hu'
    · exact hu'
    · rw [hu', (root_spec h).2.1] at ht
      exact False.elim (lt_irrefl _ ht)
    exact False.elim (((root_spec h).2.2.2.2 _ ⟨hu',hu.2.le⟩).not_ge ht.le)
  nlinarith [point_sq h,(point_mem h).1,hx.1]

theorem below_half (h : Regular b d) : abscissa b d (point b d) < 1/2 := by
  let t := point b d
  have ht := point_mem h
  have hp : 0 < abscissa b d t :=
    (range_shape h.step (h.step.1.trans h.degree).le (sq_in ht)).1
  have hn : abscissa b d t < 1 :=
    (range_shape h.step (h.step.1.trans h.degree).le (sq_in ht)).2
  have he := (root_spec h).2.1
  rw [← point_sq h,test_equation h.step (sq_in ht).2.le d] at he
  obtain ⟨hr,hs⟩ := log_slope h ht
  have hl := Real.log_lt_sub_one_of_pos hp hn.ne
  have hm : 2 * (1-abscissa b d t) < falling b d (t^2) := by unfold t at *;linarith
  rw [← hr, lt_div_iff₀ hp] at hm
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr hn).le
  unfold t at *
  linarith

theorem strict_slope (h : Regular b d) :
    StrictMonoOn (falling b d) (Ioo (0:ℝ) 1) := by
  intro u hu v hv huv
  have hd := h.step.1.trans h.degree
  unfold falling
  apply add_lt_add
  · rw [div_lt_div_iff₀ (sub_pos.mpr hu.2) (sub_pos.mpr hv.2)]
    linarith
  rw [div_lt_div_iff₀ (base_pos h.step hu.2.le) (base_pos h.step hv.2.le)]
  unfold base
  linarith [mul_lt_mul_of_pos_left huv hd]

theorem fall (h : Regular b d) :
    StrictAntiOn (fun y => y * abscissa b d y) (Icc (point b d) 1) := by
  have ht := point_mem h
  have hp : 0 < abscissa b d (point b d) := (range_shape h.step (h.step.1.trans h.degree).le (sq_in ht)).1
  have hs : 1 < falling b d (point b d ^ 2) := by
    rw [← (log_slope h ht).1, lt_div_iff₀ hp]
    have hh := (root_spec h).2.1
    rw [← point_sq h,test_equation h.step (sq_in ht).2.le d] at hh
    linarith [below_half h]
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
  · exact fun y hy => (continuousAt_id.mul (derivative_x h.step
      (show y^2 ≤ 1 by nlinarith [ht.1,hy.1,hy.2]) d).continuousAt).continuousWithinAt
  intro y hy
  rw [interior_Icc] at hy
  have hx : y ∈ Ioo (0:ℝ) 1 := ⟨ht.1.trans hy.1,hy.2⟩
  have hu := sq_in hx
  have hr := hs.trans (strict_slope h (sq_in ht) hu (by nlinarith [ht.1,hy.1]))
  have hp' : 0 < abscissa b d y := (range_shape h.step (h.step.1.trans h.degree).le hu).1
  have hd := derivative_x h.step hu.2.le d
  rw [← (log_slope h hx).1, lt_div_iff₀ hp', hd.deriv] at hr
  change deriv ((fun z : ℝ => z) * abscissa b d) y < 0
  rw [((hasDerivAt_id' y).mul hd).deriv]
  linarith

end Lobe.Fixed.Curvature
end
