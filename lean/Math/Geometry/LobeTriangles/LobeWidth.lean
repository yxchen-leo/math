module

public import Math.Geometry.LobeTriangles.LobeSlope
public import Math.Geometry.LobeTriangles.Tent

/-!
# The width and area for a real exponent

The quotient decreases up to contact and increases after it. Its
minimum yields both an attainable width and an area bound for every
admissible tent. The value of the quotient at one controls the width.
-/

@[expose] public section
noncomputable section
namespace Lobe.Fixed.Curvature
open Set Real Filter
open scoped Topology

variable {b d u x : ℝ}

def ratio (b d x : ℝ) := x/(1-abscissa b d x)
def width (b d : ℝ) := ratio b d (point b d)

theorem abscissa_mem (h : Regular b d) (hx : x ∈ Ioc (0:ℝ) 1) :
    abscissa b d x ∈ Ico (0:ℝ) 1 := by
  rcases eq_or_lt_of_le hx.2 with h'|h'
  · rw [h']
    simp [abscissa,shape]
  have hr := range_shape h.step (h.step.1.trans h.degree).le (sq_in ⟨hx.1,h'⟩)
  exact ⟨hr.1.le,hr.2⟩

theorem derivative_ratio (h : Regular b d) (hx : x ∈ Ioc (0:ℝ) 1) :
    HasDerivAt (ratio b d) (-contact b d (x^2)/(1-abscissa b d x)^2) x := by
  have hu : x^2 ≤ 1 := by nlinarith [hx.1,hx.2]
  have hd := derivative_x h.step hu d
  convert (hasDerivAt_id' x).div (hd.const_sub 1)
    (sub_pos.mpr (abscissa_mem h hx).2).ne' using 1
  · rfl
  rw [test_equation h.step hu d,hd.deriv]
  ring

theorem left_of_point (h : Regular b d) :
    StrictAntiOn (ratio b d) (Ioc (0:ℝ) (point b d)) := by
  have ht := point_mem h
  apply strictAntiOn_of_deriv_neg (convex_Ioc _ _)
  · exact fun y hy => (derivative_ratio h ⟨hy.1,hy.2.trans ht.2.le⟩).continuousAt.continuousWithinAt
  intro y hy
  rw [interior_Ioc] at hy
  have hi : y ∈ Ioc (0:ℝ) 1 := ⟨hy.1,(hy.2.trans ht.2).le⟩
  have hs := (root_spec h).2.2.2.1 (y^2)
    ⟨sq_pos_of_pos hy.1,by nlinarith [hy.1,hy.2,point_sq h]⟩
  rw [(derivative_ratio h hi).deriv]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hs)
    (sq_pos_of_pos (sub_pos.mpr (abscissa_mem h hi).2))

theorem right_of_point (h : Regular b d) :
    StrictMonoOn (ratio b d) (Icc (point b d) 1) := by
  have ht := point_mem h
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · exact fun y hy => (derivative_ratio h ⟨ht.1.trans_le hy.1,hy.2⟩).continuousAt.continuousWithinAt
  intro y hy
  rw [interior_Icc] at hy
  have hi : y ∈ Ioc (0:ℝ) 1 := ⟨ht.1.trans hy.1,hy.2.le⟩
  have hs := (root_spec h).2.2.2.2 (y^2)
    ⟨by nlinarith [ht.1,hy.1,point_sq h],(sq_in ⟨hi.1,hy.2⟩).2.le⟩
  rw [(derivative_ratio h hi).deriv]
  exact div_pos (neg_pos.mpr hs) (sq_pos_of_pos (sub_pos.mpr (abscissa_mem h hi).2))

theorem minimum (h : Regular b d) (hx : x ∈ Ioc (0:ℝ) 1) : width b d ≤ ratio b d x := by
  have ht := point_mem h
  rcases le_total x (point b d) with he|he
  · exact (left_of_point h).antitoneOn ⟨hx.1,he⟩ ⟨ht.1,le_rfl⟩ he
  exact (right_of_point h).monotoneOn ⟨le_rfl,ht.2.le⟩ ⟨he,hx.2⟩ he

theorem width_mem (h : Regular b d) : width b d ∈ Ioc (0:ℝ) 1 := by
  have ht := point_mem h
  refine ⟨div_pos ht.1 (sub_pos.mpr (abscissa_mem h ⟨ht.1,ht.2.le⟩).2),?_⟩
  simpa [ratio,abscissa,shape] using minimum h (x:=1) ⟨one_pos,le_rfl⟩

def feasible (b d : ℝ) (z : ℝ × ℝ) : Prop :=
  z.1 ∈ Icc (0:ℝ) 1 ∧ z.2 ∈ Icc (0:ℝ) 1 ∧
  ∀ v ∈ Icc (0:ℝ) 1, v*z.2 ≤ abscissa b d ((1-v)*z.1)

theorem width_max (h : Regular b d) {z : ℝ × ℝ} (hz : feasible b d z) :
    z.1*z.2 ≤ width b d := by
  have ht := point_mem h
  have hp : abscissa b d (point b d) ∈ Ioo (0:ℝ) 1 :=
    range_shape h.step (h.step.1.trans h.degree).le (sq_in ht)
  apply (le_div_iff₀ (sub_pos.mpr hp.2)).2
  refine Tent.height hz.1 hz.2.1.2 hz.2.2 ⟨hp.1.le,hp.2.le⟩ (fun _ => hp.1) ?_
  exact fun y hy hy' => (fall h).antitoneOn ⟨le_rfl,ht.2.le⟩ ⟨hy,hy'⟩ hy

theorem width_feasible (h : Regular b d) : feasible b d (width b d,1) := by
  obtain ⟨hw,hu⟩ := width_mem h
  refine ⟨⟨hw.le,hu⟩,⟨zero_le_one,le_rfl⟩,?_⟩
  intro v hv
  let y := (1-v)*width b d
  change v*1 ≤ abscissa b d y
  rw [mul_one]
  have hy : 0 ≤ y := mul_nonneg (sub_nonneg.mpr hv.2) hw.le
  rcases hy.eq_or_lt with he|he
  · simpa [← he,abscissa,shape,wave,phi,base] using hv.2
  have hi : y ∈ Ioc (0:ℝ) 1 := ⟨he,(mul_le_of_le_one_left hw.le (sub_le_self _ hv.1)).trans hu⟩
  have hx := (le_div_iff₀ (sub_pos.mpr (abscissa_mem h hi).2)).mp (minimum h hi)
  apply le_of_mul_le_mul_left _ hw
  change width b d * (1-abscissa b d y) ≤ (1-v)*width b d at hx
  linarith

end Lobe.Fixed.Curvature
end
