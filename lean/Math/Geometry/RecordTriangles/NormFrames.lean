module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.SquareArea
public import Mathlib.NumberTheory.SumTwoSquares

/-!
# Rotated squares attached to the split factor

A nonzero Gaussian integer contributes its direction. We retain every
integer pair of the prescribed norm, so the membership test does not
depend on any choice of a representative modulo the four units.
-/

@[expose] public section
namespace LatticeTriangles.Squares

open Real Finset Primitive Weight
open scoped Classical
set_option autoImplicit false

/-- The Gaussian integer with the given coordinates, viewed in the plane. -/
noncomputable def asComplex (z : ℤ × ℤ) : ℂ :=
  ⟨z.1, z.2⟩

def gaussianProd (z w : ℤ × ℤ) : ℤ × ℤ :=
  (z.1*w.1 - z.2*w.2, z.1*w.2 + z.2*w.1)

theorem asComplex_mul (z w : ℤ × ℤ) :
    asComplex (gaussianProd z w) = asComplex z * asComplex w := by
  apply Complex.ext <;> simp [asComplex, gaussianProd, Complex.mul_re, Complex.mul_im]

/-- Integer coordinates of norm n, including all unit multiples. -/
def shells (n : ℕ) : Finset (ℤ × ℤ) :=
  let J := Finset.Icc (-(n:ℤ)) (n:ℤ)
  (J ×ˢ J).filter fun z => z.1^2 + z.2^2 = (n:ℤ)

variable {n m : ℕ} {z w : ℤ × ℤ}

theorem mem_shells : z ∈ shells n ↔ z.1^2 + z.2^2 = (n:ℤ) := by
  simp only [shells, mem_filter, mem_product, mem_Icc]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  have hb (x : ℤ) : -x^2 ≤ x ∧ x ≤ x^2 := by
    rcases le_or_gt x 0 with h | h
    · have hx : x = 0 ∨ x ≤ -1 := by omega
      rcases hx with rfl | ht
      · norm_num
      · constructor <;> nlinarith
    · have ht : 1 ≤ x := h
      constructor <;> nlinarith
  obtain ⟨h₁,h₂⟩ := hb z.1
  obtain ⟨h₃,h₄⟩ := hb z.2
  constructor <;> constructor <;> nlinarith [sq_nonneg z.1, sq_nonneg z.2]

theorem split_shells (n : ℕ) : (shells (splitPart n)).Nonempty := by
  have h : ∃ a b : ℕ, splitPart n = a^2 + b^2 := by
    apply Nat.eq_sq_add_sq_iff.mpr
    intro p hp hmod
    obtain ⟨hprime, hd, _⟩ := Nat.mem_primeFactors.mp hp
    exact (hprime.coprime_iff_not_dvd.mp ((prime_away hprime n).2 (by omega)) hd).elim
  obtain ⟨a,b,h⟩ := h
  refine ⟨(a,b), mem_shells.mpr ?_⟩
  simp [h]

theorem mul_mem_shells (hz : z ∈ shells n) (hw : w ∈ shells m) :
    gaussianProd z w ∈ shells (n*m) := by
  rw [mem_shells, Nat.cast_mul, ← mem_shells.mp hz, ← mem_shells.mp hw]
  simp only [gaussianProd]
  ring

theorem shell_norm (hz : z ∈ shells n) : ‖asComplex z‖^2 = (n:ℝ) := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [asComplex,← pow_two]
  exact_mod_cast mem_shells.mp hz

/-- Unit direction of a nonzero complex number. The fallback at zero
does not occur on any of our positive norm shells. -/
noncomputable def unitDirection (x : ℂ) : Circle :=
  if hx : x = 0 then 1 else
    ⟨x / (‖x‖ : ℂ), by
      apply mem_sphere_zero_iff_norm.mpr
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      exact div_self (norm_ne_zero_iff.mpr hx)⟩

theorem unitDirection_mul {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    unitDirection (x*y) = unitDirection x * unitDirection y := by
  apply Circle.ext
  rw [Circle.coe_mul]
  simp [unitDirection, hx, hy, div_eq_mul_inv]
  ring

theorem shell_ne (hn : 0 < n) (hz : z ∈ shells n) : asComplex z ≠ 0 := by
  intro he
  have h := shell_norm hz
  rw [he,norm_zero,zero_pow (by decide : 2 ≠ 0)] at h
  exact (Nat.cast_ne_zero.mpr hn.ne') h.symm

noncomputable def frames (n : ℕ) : Finset Circle :=
  (shells n).image (fun z => unitDirection (asComplex z))

theorem frames_nonempty (n : ℕ) : (frames (splitPart n)).Nonempty :=
  (split_shells n).image _

theorem frames_mul (hn : 0 < n) (hm : 0 < m)
    {u v : Circle} (hu : u ∈ frames n) (hv : v ∈ frames m) :
    u*v ∈ frames (n*m) := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
  refine mem_image.mpr ⟨gaussianProd z w,mul_mem_shells hz hw,?_⟩
  rw [asComplex_mul,unitDirection_mul (shell_ne hn hz) (shell_ne hm hw)]

/-- Normalized area of the union of the squares of a prescribed
split norm. For general indices we discard the other prime factors. -/
noncomputable def splitArea (n : ℕ) : ℝ :=
  area (gauge (frames (splitPart n)))

theorem splitArea_admissible : Admissible splitArea := by
  refine ⟨fun n _ => ⟨lower_area (frames_nonempty n), upper_area (frames_nonempty n)⟩, ?_⟩
  rintro m _ hn ⟨k, rfl⟩
  have hm := Nat.pos_of_mul_pos_right hn
  have hk := Nat.pos_of_mul_pos_left hn
  obtain ⟨v,hv⟩ := frames_nonempty k
  apply frame_comparison (frames_nonempty m) (frames_nonempty (m*k)) v
  intro u hu
  rw [split_mul hm hk]
  exact frames_mul (split_pos hm) (split_pos hk) hu hv

end LatticeTriangles.Squares
end
