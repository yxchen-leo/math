module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.PrimitiveWindow
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Scaling the actual area of the window
-/

@[expose] public section
namespace LatticeTriangles.Primitive
open Real Set MeasureTheory
open scoped Pointwise
set_option autoImplicit false

def region (q : ℝ × ℝ → ℝ) (R : ℝ) : Set (ℝ × ℝ) :=
  {x | q x ≤ R}

noncomputable def area (q : ℝ × ℝ → ℝ) : ℝ :=
  volume.real (region q 1) / ((4:ℕ):ℝ)

variable {q : ℝ × ℝ → ℝ} {R : ℝ}

theorem region_finite (hq : Gauge q) (R : ℝ) :
    volume (region q R) ≠ ⊤ := by
  let s := Icc (-(√2 * R)) (√2 * R)
  have sub : region q R ⊆ s ×ˢ s := by
    intro x hx
    have h := le_trans (hq.1 x) (mul_le_mul_of_nonneg_left hx (sqrt_nonneg _))
    exact ⟨abs_le.mp (le_trans (le_max_left _ _) h),abs_le.mp (le_trans (le_max_right _ _) h)⟩
  exact (measure_lt_top_mono sub ((isCompact_Icc.prod isCompact_Icc).measure_lt_top (μ := volume))).ne

theorem scale_region (hq : Gauge q) (hR : 0 < R) :
    region q R = R • region q 1 := by
  ext x
  constructor
  · intro hx
    refine ⟨(R⁻¹*x.1,R⁻¹*x.2),?_,?_⟩
    · change q _ ≤ 1
      rw [hq.2.1 _ (inv_nonneg.mpr hR.le),inv_mul_le_iff₀ hR,mul_one]
      exact hx
    · apply Prod.ext <;> simp [mul_inv_cancel_left₀ hR.ne']
  · rintro ⟨y,hy,rfl⟩
    change q (R*y.1,R*y.2) ≤ R
    rw [hq.2.1 R hR.le]
    exact mul_le_of_le_one_right hR.le hy

theorem region_area (hq : Gauge q) (hR : 0 < R) :
    volume.real (region q R) = 4 * area q * R^2 := by
  let _ : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  rw [measureReal_def,scale_region hq hR,Measure.addHaar_smul_of_nonneg volume hR.le,
    Module.finrank_prod,Module.finrank_self,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),
    area,measureReal_def]
  norm_num
  ring

end LatticeTriangles.Primitive
