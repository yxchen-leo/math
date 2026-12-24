module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.WeightMain
public import Math.Geometry.RecordTriangles.UniformCutoff

/-!
# From a square tiling to the lattice point error

Here F counts nonzero vectors with weight one quarter. The subtraction
of one quarter accounts for the tile centered at the origin.
-/

@[expose] public section
namespace LatticeTriangles.Primitive

open Real
open Weight
set_option autoImplicit false

def TileBounds (F : ℝ → ℝ) (A : ℝ) : Prop :=
  (∀ R, 0 < R → √((2:ℕ):ℝ) * R < 1 → F R = 0) ∧
    ∀ R, 1 ≤ √((2:ℕ):ℝ) * R →
      A * (R - √((2:ℕ):ℝ) / ((2:ℕ):ℝ))^2 - 1 / ((4:ℕ):ℝ) ≤ F R ∧ F R ≤ A * (R + √((2:ℕ):ℝ) / ((2:ℕ):ℝ))^2 - 1 / ((4:ℕ):ℝ)

variable {A R : ℝ} {F : ℝ → ℝ}

theorem sqrt_limits : 7/5 < √2 ∧ √2 < 99/70 := by
  have h := sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hn := sqrt_nonneg (2:ℝ)
  constructor <;> nlinarith

theorem tile_error (ha : 1 ≤ A ∧ A ≤ π/2) (ht : TileBounds F A) (hR : 0 < R) :
    |F R - A * R^2| ≤ 3 * R := by
  simp only [TileBounds,Nat.cast_ofNat] at ht
  have ha0 : 0 ≤ A := by linarith [ha.1]
  have ha1 : A ≤ 11/7 := by linarith only [ha.2,pi_lt_d4]
  have hs := sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hb := sqrt_limits
  rw [abs_le]
  by_cases hr : √2 * R < 1
  · rw [ht.1 _ hR hr]
    have hr1 : R ≤ 1 := by nlinarith [hb.1]
    have har : A * R ≤ 3 :=
      le_trans (mul_le_mul_of_nonneg_left hr1 ha0) (by linarith)
    constructor
    · nlinarith [mul_le_mul_of_nonneg_right har hR.le]
    · nlinarith [mul_nonneg ha0 (sq_nonneg R)]
  have hv : 7/10 ≤ R := by nlinarith [hb.2]
  obtain ⟨hl,hu⟩ := ht.2 _ (le_of_not_gt hr)
  have hw : A * √2 ≤ 11/7 * (99/70) :=
    mul_le_mul ha1 hb.2.le (sqrt_nonneg _) (by norm_num)
  have hf := mul_le_mul_of_nonneg_right hw hR.le
  constructor
  · linarith only [hl,hf,hv,ha0, show A * (R - √2/2)^2 =
        A * R^2 - A * √2 * R + A/2 by linear_combination A/4 * hs]
  · linarith only [hu,hf,hv,ha1, show A * (R + √2/2)^2 =
        A * R^2 + A * √2 * R + A/2 by linear_combination A/4 * hs]

theorem cutoff_scale (hR : 0 < R) {l : ℕ} (hl : 0 < l) (he : l = ⌊√2 * R⌋₊) :
    R ≤ √2 * (l:ℝ) ∧ log l ≤ 7/20 + log (max 1 R) := by
  have hl' : 1 ≤ (l:ℝ) := by exact_mod_cast hl
  have hl2 : (l:ℝ) ≤ √2 * R := he ▸ Nat.floor_le (by positivity)
  have hl3 : √2 * R < (l:ℝ) + 1 := by rw [he]; exact Nat.lt_floor_add_one _
  have hs := sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  constructor
  · have h := mul_le_mul_of_nonneg_left (show √2 * R ≤ 2 * (l:ℝ) by linarith) (sqrt_nonneg (2:ℝ))
    linarith only [h,show √2 * (√2 * R) = 2 * R by linear_combination R * hs]
  · have h₁ := log_le_log (by positivity) hl2
    rw [log_mul (by positivity) hR.ne',log_sqrt (by norm_num)] at h₁
    linarith only [h₁,log_two_lt_d9,log_le_log hR (le_max_right 1 R)]

end LatticeTriangles.Primitive
