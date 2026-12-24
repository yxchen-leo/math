module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.TileCells
public import Math.Geometry.RecordTriangles.WindowArea
public import Math.Geometry.RecordTriangles.PrimitiveInversion

/-!
# The tiling argument and primitive discrepancy

Allow any positively homogeneous gauge with the two metric bounds.
In particular no convexity of the unit region is assumed.
-/

@[expose] public section
namespace LatticeTriangles.Primitive

open Real Set MeasureTheory Weight
set_option autoImplicit false

variable {q : ℝ × ℝ → ℝ} {R : ℝ}

theorem cover (hq : Gauge q) (R : ℝ) :
    region q (R - √2/2) ⊆ tiles (window q R) ∧
      tiles (window q R) ⊆ region q (R + √2/2) := by
  constructor
  · intro x hx
    let z : ℤ × ℤ := (⌊x.1+1/2⌋,⌊x.2+1/2⌋)
    have hz : x ∈ cell z := center.mpr rfl
    refine mem_iUnion₂.mpr ⟨z,(mem_window hq).mpr ?_,hz⟩
    have h := hq.2.2 (point z) x
    rw [abs_sub_comm (point z).1,abs_sub_comm (point z).2] at h
    have diff := le_trans h (mul_le_mul_of_nonneg_left (near_center hz) (sqrt_nonneg _))
    change q x ≤ R - √2/2 at hx
    linarith
  · intro x hx
    obtain ⟨z,hz,ht⟩ := mem_iUnion₂.mp hx
    have diff := le_trans (hq.2.2 x (point z))
      (mul_le_mul_of_nonneg_left (near_center ht) (sqrt_nonneg _))
    change q x ≤ R + √2/2
    linarith only [diff, (mem_window hq).mp hz]

theorem count_with_zero (hq : Gauge q) (hr : 0 ≤ R) :
    4 * latticeCount q R + 1 = volume.real (tiles (window q R)) := by
  have hor : ((0,0):ℤ × ℤ) ∈ window q R := by
    rw [mem_window hq]
    simpa [point,at_zero hq] using hr
  have he : (((window q R).erase (0,0)).card : ℝ) + 1 = (window q R).card := by
    exact_mod_cast Finset.card_erase_add_one hor
  rw [tiles_area,latticeCount,nonzeroPoints]
  linarith

theorem tiling (hq : Gauge q) : TileBounds (latticeCount q) (area q) := by
  simp only [TileBounds,Nat.cast_ofNat]
  refine ⟨fun R _ h => small_empty R h,?_⟩
  intro R hr
  have h₀ : 0 < R := pos_of_mul_pos_right (by linarith : 0 < √2 * R) (sqrt_nonneg _)
  have h := cover hq R
  have hc := count_with_zero hq h₀.le
  constructor
  · by_cases hm : 0 < R - √2/2
    · have hf : volume (tiles (window q R)) ≠ ⊤ := by rw [tiles_volume]; finiteness
      have ha := measureReal_mono h.1 hf
      rw [region_area hq hm] at ha
      linarith
    · have hb := mul_le_mul_of_nonneg_left hr (sqrt_nonneg (2:ℝ))
      have hs : R - √2/2 = 0 := by
        linarith [show √2 * (√2 * R) = 2 * R by
          linear_combination R * sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
      rw [hs]
      have hp : 0 ≤ latticeCount q R := by unfold latticeCount; positivity
      linarith
  · have ha := measureReal_mono h.2 (region_finite hq _)
    rw [region_area hq (by positivity)] at ha
    linarith

theorem count_error (hq : Gauge q) (ha : 1 ≤ area q ∧ area q ≤ π/2) (hR : 0 < R) :
    |primitiveCount q R - area q * R^2 / zetaTwo| ≤ R * (7+3*log (max 1 R)) := by
  rw [inversion hq]
  exact primitive_error ha (tiling hq) hR

end LatticeTriangles.Primitive
