module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.SquareGauge
public import Math.Geometry.RecordTriangles.PrimitiveTiling
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Area bounds for the union and the primitive point theorem
-/

@[expose] public section
namespace LatticeTriangles.Squares

open Real Set MeasureTheory Primitive Weight
set_option autoImplicit false

noncomputable def frame (u : Circle) (x : ℝ × ℝ) : ℝ × ℝ :=
  Complex.measurableEquivRealProd (rotation u (embed x))

theorem frame_preserves (u : Circle) (s : Set (ℝ × ℝ)) :
    volume (frame u ⁻¹' s) = volume s := by
  let e := Complex.measurableEquivRealProd
  change volume (e.symm ⁻¹' (rotation u ⁻¹' (e ⁻¹' s))) = volume s
  have hp : MeasurePreserving e := Complex.volume_preserving_equiv_real_prod
  rw [hp.symm.measure_preimage_equiv,
    (rotation u).measurePreserving.measure_preimage_emb (rotation u).toHomeomorph.measurableEmbedding,
    hp.measure_preimage_equiv]

theorem point_frame (u : Circle) (x : ℝ × ℝ) : embed (frame u x) = rotation u (embed x) := by
  exact Complex.measurableEquivRealProd.symm_apply_apply _

variable {U V : Finset Circle}

theorem frame_comparison (hu : U.Nonempty) (hv : V.Nonempty) (a : Circle)
    (h : ∀ u ∈ U, u*a ∈ V) :
    area (gauge U) ≤ area (gauge V) := by
  have sub : frame a ⁻¹' region (gauge U) 1 ⊆ region (gauge V) 1 := by
    intro x hx
    change gauge U (frame a x) ≤ 1 at hx
    obtain ⟨u,h₁,h₂⟩ := attained hu (frame a x)
    rw [h₂,point_frame,rotation_apply,rotation_apply,← mul_assoc] at hx
    have he := gauge_le (h _ h₁) x
    rw [rotation_apply,Circle.coe_mul] at he
    exact he.trans hx
  have hh := measureReal_mono sub (region_finite (valid hv) 1)
  rw [measureReal_def,frame_preserves] at hh
  exact div_le_div_of_nonneg_right hh (by norm_num : (0:ℝ) ≤ 4)

theorem lower_area (hu : U.Nonempty) : 1 ≤ area (gauge U) := by
  obtain ⟨u,ha⟩ := hu
  let S := Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1
  have hs : volume.real S = 4 := by
    rw [measureReal_def]
    change ((volume.prod volume) S).toReal = _
    unfold S
    rw [Measure.prod_prod,volume_Icc,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have sub : frame u ⁻¹' S ⊆ region (gauge U) 1 := by
    intro x hx
    refine le_trans (gauge_le ha x) ?_
    exact max_le (abs_le.mpr hx.1) (abs_le.mpr hx.2)
  have h := measureReal_mono sub (region_finite (valid ⟨u,ha⟩) 1)
  rw [measureReal_def,frame_preserves,← measureReal_def,hs] at h
  simp only [area,Nat.cast_ofNat]
  linarith

theorem upper_area (hu : U.Nonempty) : area (gauge U) ≤ π/2 := by
  let B := Metric.closedBall (0:ℂ) (√2)
  have hs : volume.real B = 2 * π := by
    rw [measureReal_def,Complex.volume_closedBall,ENNReal.toReal_mul,ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (sqrt_nonneg _),sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    simp
  have sub : region (gauge U) 1 ⊆ Complex.measurableEquivRealProd.symm ⁻¹' B := by
    intro x hx
    change embed x ∈ Metric.closedBall (0:ℂ) (√2)
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (bound hu x).trans (mul_le_of_le_one_right (sqrt_nonneg _) hx)
  have hp := Complex.volume_preserving_equiv_real_prod.symm.measure_preimage_equiv B
  have h := measureReal_mono sub (by rw [hp]; exact (isCompact_closedBall _ _).measure_lt_top.ne)
  rw [measureReal_def _ (_ ⁻¹' B),hp,← measureReal_def,hs] at h
  simp only [area,Nat.cast_ofNat]
  linarith

theorem primitive_discrepancy (h : U.Nonempty) {R : ℝ} (hR : 0 < R) :
    |primitiveCount (gauge U) R - area (gauge U) * R^2 / zetaTwo| ≤ R * (7+3*log (max 1 R)) :=
  count_error (valid h) ⟨lower_area h,upper_area h⟩ hR

end LatticeTriangles.Squares
