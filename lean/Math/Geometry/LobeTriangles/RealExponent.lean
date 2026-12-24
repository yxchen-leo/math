module

public import Math.Geometry.LobeTriangles.Shape

/-!
# Real exponents for the polynomial lobes

Here b is the reciprocal square of the outer root and d is the
exponent times b. The independent variable u is the square of x.
-/

@[expose] public section
noncomputable section
namespace Lobe.Fixed.Curvature
open Set Real Filter
open scoped Topology

variable {b d u x : ℝ}

def base (b u : ℝ) := 1-b*u
def phi (b u : ℝ) := -(log (base b u))/b
def wave (b d u : ℝ) := exp (-d * phi b u)
def shape (b d u : ℝ) := (1-u)*wave b d u
def abscissa (b d x : ℝ) := shape b d (x^2)
def rate (b d u : ℝ) := 1 + d*(1-u)/base b u
def bend (b d u : ℝ) := 2*d/base b u + (1-u)*d*(d-b)/base b u^2
def contact (b d u : ℝ) := shape b d u - 1 + 2*u*rate b d u*wave b d u
def quad (b d u : ℝ) :=
  -(1-b*u)*(1+d-(d+b)*u) + 2*u*d*(2+(d-b)-(d+b)*u)

theorem base_pos (hb : b ∈ Ioo (0:ℝ) 1) (hu : u ≤ 1) : 0 < base b u :=
  sub_pos.mpr ((mul_le_of_le_one_right hb.1.le hu).trans_lt hb.2)

theorem positive_wave (b d u : ℝ) : 0 < wave b d u := Real.exp_pos _

theorem phi_bounds (hb : b ∈ Ioo (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1) :
    u ≤ phi b u ∧ phi b u ≤ u/base b u := by
  have hp := base_pos hb hu.2
  have h₁ := Real.log_le_sub_one_of_pos hp
  have h₂ := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at h₂
  refine ⟨(le_div_iff₀ hb.1).2 ?_, (div_le_div_iff₀ hb.1 hp).2 ?_⟩
  · unfold base at *
    linarith
  have h := mul_le_mul_of_nonneg_right h₂ hp.le
  rw [sub_mul, inv_mul_cancel₀ hp.ne'] at h
  unfold base at *
  linarith

theorem original_power (hb : b ∈ Ioo (0:ℝ) 1) (hu : u ≤ 1) (r : ℝ) :
    wave b (r*b) u = (1-b*u) ^ r := by
  change wave b (r*b) u = base b u ^ r
  rw [wave, phi, Real.rpow_def_of_pos (base_pos hb hu)]
  have hp := hb.1
  congr 1
  field_simp

theorem original_curve {A : ℝ} (hA : 1 < A) (n : ℕ) (hx : x ∈ Icc (-1:ℝ) 1) :
    abscissa (IntegerOpt.step A) (n*IntegerOpt.step A) x = curve A n x := by
  have he : x^2 ≤ 1 := by nlinarith [hx.1,hx.2]
  rw [abscissa, shape, original_power (IntegerOpt.step_mem hA) he, Real.rpow_natCast]
  simp only [curve, IntegerOpt.step, div_pow]
  ring

theorem derivative_phi (hb : b ∈ Ioo (0:ℝ) 1) (hu : u ≤ 1) :
    HasDerivAt (phi b) (1/base b u) u := by
  have h : HasDerivAt (base b) (-b) u := by
    simpa only [mul_one] using! ((hasDerivAt_id' u).const_mul b).const_sub 1
  convert (h.log (base_pos hb hu).ne').neg.div_const b using 1
  · rfl
  have hp := hb.1
  field_simp

theorem derivative_wave (hb : b ∈ Ioo (0:ℝ) 1) (hu : u ≤ 1) (d : ℝ) :
    HasDerivAt (wave b d) (-d/base b u * wave b d u) u := by
  convert ((derivative_phi hb hu).const_mul (-d)).exp using 1
  · rfl
  unfold wave
  ring

theorem derivative_shape (hb : b ∈ Ioo (0:ℝ) 1) (hu : u ≤ 1) (d : ℝ) :
    HasDerivAt (shape b d) (-rate b d u * wave b d u) u := by
  convert ((hasDerivAt_id' u).const_sub 1).mul (derivative_wave hb hu d) using 1
  · rfl
  unfold rate
  ring

theorem derivative_rate (hb : b ∈ Ioo (0:ℝ) 1) (hu : u ≤ 1) (d : ℝ) :
    HasDerivAt (rate b d) (d*(b-1)/base b u^2) u := by
  have h : HasDerivAt (base b) (-b) u := by
    simpa only [mul_one] using! ((hasDerivAt_id' u).const_mul b).const_sub 1
  convert ((((hasDerivAt_id' u).const_sub 1).const_mul d).div h
    (base_pos hb hu).ne').const_add 1 using 1
  · rfl
  unfold base
  ring

theorem derivative_product (hb : b ∈ Ioo (0:ℝ) 1) (hu : u ≤ 1) (d : ℝ) :
    HasDerivAt (fun v => rate b d v*wave b d v) (-bend b d u * wave b d u) u := by
  convert (derivative_rate hb hu d).mul (derivative_wave hb hu d) using 1
  have hp := base_pos hb hu
  unfold rate bend
  field_simp
  unfold base
  ring

theorem numerator (hb : b ∈ Ioo (0:ℝ) 1) (hu : u ≤ 1) (d : ℝ) :
    rate b d u - 2*u*bend b d u = -quad b d u / (base b u)^2 := by
  have hp := base_pos hb hu
  unfold rate bend
  field_simp
  unfold base quad
  ring

end Lobe.Fixed.Curvature
end
