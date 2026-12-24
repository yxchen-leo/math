module

public import Math.Geometry.LobeTriangles.LobeMotion

/-!
# Second partial derivatives of log width

The roles of the two variables are fixed throughout. The first argument
after b is the exponent parameter d, the second is the squared abscissa u.
-/

@[expose] public section
noncomputable section
namespace Lobe.Fixed.Curvature
open Set Real Filter
open scoped Topology

variable {b d u x : ℝ}

def height (b d u : ℝ) := log u / 2 - log (1-shape b d u)
def odds (b d u : ℝ) := shape b d u / (1-shape b d u)
def LU (b d u : ℝ) := -contact b d u / (2*u*(1-shape b d u))
def LD (b d u : ℝ) := -phi b u * odds b d u
def UU (b d u : ℝ) := -testU b d u / (2*u*(1-shape b d u))
def UD (b d u : ℝ) := -testD b d u / (2*u*(1-shape b d u))
def DD (b d u : ℝ) := phi b u ^ 2 * odds b d u * (1 + odds b d u)

theorem range_shape (hb : b ∈ Ioo (0:ℝ) 1) (hd : 0 ≤ d) (hu : u ∈ Ioo (0:ℝ) 1) :
    shape b d u ∈ Ioo (0:ℝ) 1 := by
  have hp := hu.1.trans_le (phi_bounds hb ⟨hu.1.le,hu.2.le⟩).1
  have he : wave b d u ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd) hp.le)
  exact ⟨mul_pos (sub_pos.mpr hu.2) (positive_wave _ _ _),
    (mul_le_of_le_one_right (sub_pos.mpr hu.2).le he).trans_lt (by linarith [hu.1])⟩

theorem parameter_shape (b d u : ℝ) :
    HasDerivAt (fun e => shape b e u) (-phi b u*shape b d u) d := by
  convert (parameter_wave b d u).const_mul (1-u) using 1
  · rfl
  unfold shape
  ring

theorem du (hb : b ∈ Ioo (0:ℝ) 1) (hu : u ∈ Ioo (0:ℝ) 1)
    (hp : shape b d u < 1) : HasDerivAt (height b d) (LU b d u) u := by
  have h := sub_pos.mpr hp
  have ht := hu.1
  convert ((Real.hasDerivAt_log ht.ne').div_const 2).sub
    (((derivative_shape hb hu.2.le d).const_sub 1).log h.ne') using 1
  · rfl
  rw [LU,contact]
  field_simp
  ring

theorem dd (hp : shape b d u < 1) :
    HasDerivAt (fun e => height b e u) (LD b d u) d := by
  have h := sub_pos.mpr hp
  convert (((parameter_shape b d u).const_sub 1).log h.ne').const_sub (log u/2) using 1
  · rfl
  unfold LD odds
  ring

theorem dd2 (hp : shape b d u < 1) :
    HasDerivAt (fun e => LD b e u) (DD b d u) d := by
  have h := sub_pos.mpr hp
  have hs := parameter_shape b d u
  convert (hs.div (hs.const_sub 1) h.ne').const_mul (-phi b u) using 1
  · rfl
  unfold DD odds
  field_simp
  ring

theorem du2 (hb : b ∈ Ioo (0:ℝ) 1) (hu : u ∈ Ioo (0:ℝ) 1)
    (hp : shape b d u < 1) (h₀ : contact b d u = 0) :
    HasDerivAt (LU b d) (UU b d u) u := by
  have h := sub_pos.mpr hp
  have ht := hu.1
  have hn : 0 < 2*u*(1-shape b d u) := by positivity
  have hs := ((hasDerivAt_id' u).const_mul 2).mul ((derivative_shape hb hu.2.le d).const_sub 1)
  convert (derivative_test hb hu.2.le d).neg.div hs hn.ne' using 1
  · rfl
  simp only [Pi.mul_apply,Pi.neg_apply]
  rw [h₀, neg_zero, zero_mul, sub_zero, UU, testU]
  field_simp

theorem mixed_d (hu : 0 < u) (hp : shape b d u < 1) (h₀ : contact b d u = 0) :
    HasDerivAt (fun e => LU b e u) (UD b d u) d := by
  have h := sub_pos.mpr hp
  have hn : 0 < 2*u*(1-shape b d u) := by positivity
  have hs := ((parameter_shape b d u).const_sub 1).const_mul (2*u)
  convert (parameter_test b d u).neg.div hs hn.ne' using 1
  · rfl
  simp only [Pi.neg_apply]
  rw [h₀, neg_zero, zero_mul, sub_zero, UD]
  field_simp

def mixed (b d u : ℝ) :=
  -(1/base b u)*odds b d u + phi b u * rate b d u * wave b d u / (1-shape b d u)^2

theorem mixed_u (hb : b ∈ Ioo (0:ℝ) 1) (hu : u ∈ Ioo (0:ℝ) 1)
    (hp : shape b d u < 1) : HasDerivAt (LD b d) (mixed b d u) u := by
  have h := sub_pos.mpr hp
  have hs := derivative_shape hb hu.2.le d
  convert (derivative_phi hb hu.2.le).neg.mul (hs.div (hs.const_sub 1) h.ne') using 1
  · rfl
  simp only [mixed, odds, Pi.neg_apply, Pi.div_apply]
  field_simp
  ring

end Lobe.Fixed.Curvature
end
