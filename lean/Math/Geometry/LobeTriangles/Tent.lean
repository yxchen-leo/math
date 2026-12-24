module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.LobeTriangles.FixedExponent

/-!
# Two elementary tests for centered triangles
-/

@[expose] public section
noncomputable section
namespace Lobe.Tent
open Set

theorem test_right {d x y : ℝ} (hd : 0 ≤ d) (hx : 0 < x)
    (hs : 1 ≤ 3*x^2+2*d*x^2*(1-x^2)) (hxy : x ≤ y) (hy : y ≤ 1) :
    y*(1-y^2) ≤ x*(1-x^2)*(1+d*(y^2-x^2)) := by
  have ha : 0 ≤ x*(1-x^2) := mul_nonneg hx.le (by nlinarith)
  have ht : 1 ≤ x^2+x*y+y^2 + d*(x*(1-x^2))*(x+y) := by
    have he := mul_le_mul_of_nonneg_left (show 2*x ≤ x+y by linarith) (mul_nonneg hd ha)
    nlinarith only [he,hs,mul_le_mul_of_nonneg_left hxy hx.le,pow_le_pow_left₀ hx.le hxy 2]
  linear_combination (y-x)*ht

theorem height {f : ℝ → ℝ} {w h t : ℝ} (hw : w ∈ Icc (0:ℝ) 1) (hh : h ≤ 1)
    (hf : ∀ v ∈ Icc (0:ℝ) 1, v*h ≤ f ((1-v)*w)) (hc : f t ∈ Icc (0:ℝ) 1)
    (hp : t < 1 → 0 < f t) (hdec : ∀ y, t ≤ y → y ≤ 1 → y*f y ≤ t*f t) :
    w*h*(1-f t) ≤ t := by
  let y := (1-f t)*w
  rw [show w*h*(1-f t) = y*h by unfold y; ring]
  have hy : 0 ≤ y := mul_nonneg (sub_nonneg.mpr hc.2) hw.1
  have hy' : y ≤ 1 := (mul_le_of_le_one_left hw.1 (sub_le_self _ hc.1)).trans hw.2
  rcases le_or_gt y t with hyt|hyt
  · exact (mul_le_of_le_one_right hy hh).trans hyt
  apply le_of_mul_le_mul_right _ (hp (hyt.trans_le hy'))
  rw [mul_assoc,mul_comm h]
  exact (mul_le_mul_of_nonneg_left (hf _ hc) hy).trans (hdec y hyt.le hy')

end Lobe.Tent
end
