module

public import Math.Geometry.LobeTriangles.Gaussian

/-!
# Gaussian moment bounds up to parameter four

The construction follows the interval operations and moment formula
in Arithmetic and Gaussian. Truncation after degree 39 permits
parameters beyond two. Each integral receives a symmetric error
bound valid on the full integration interval.
-/

@[expose] public section
noncomputable section
namespace Lobe.Fixed.Curvature
open Set Real Filter
open scoped Topology

open Lobe.Dual

theorem remainder {x : ℝ} (h : |x| ≤ 4) :
    |Real.exp x - ∑ i ∈ Finset.range 40, x^i/(i.factorial:ℝ)| ≤ 1/10^21 := by
  have hx : ‖(x:ℂ)‖ / ↑(40:ℕ).succ ≤ 1/2 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    norm_num
    linarith
  have he := Complex.exp_bound' hx
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  simp only [Complex.ofReal_sub,Complex.ofReal_exp,Complex.ofReal_sum,
    Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_natCast]
  apply he.trans
  rw [Complex.norm_real,Real.norm_eq_abs]
  apply (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h 40)
      (Nat.cast_nonneg _)) (by norm_num : (0:ℝ) ≤ 2)).trans
  norm_num [Nat.factorial]

def taylor (d : V) (n : ℕ) (m : Bool) :=
  V.sum (fun i => ((-d)^i / V.num i.factorial) *
    (bareV (n+2*i) m - bareV (n+2*i+2) m)) 40

theorem taylor_eq (d : V) (n : ℕ) (m : Bool) :
    (taylor d n m).v = ∫ x in (-1:ℝ)..1,
      (∑ i ∈ Finset.range 40, (-d.v*x^2)^i/(i.factorial:ℝ))*bas n m x := by
  simp only [taylor,V.sum_v,V.mul_v,V.pow_v,V.div_v,V.num_v,V.neg_v,V.sub_v,
    ← bas_int,Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum]
  swap
  · intro i _
    apply Continuous.intervalIntegrable
    apply Continuous.mul _ (bas_cont n m)
    fun_prop
  apply Finset.sum_congr rfl
  intro i _
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [bas,pow_add,pow_mul,mul_pow]
  ring

theorem taylor_bnd (d : V) (n : ℕ) (m : Bool) (hd : |d.v| ≤ 4) :
    |raw d.v n m - (taylor d n m).v| ≤ 8/10^21 := by
  rw [taylor_eq,raw,← intervalIntegral.integral_sub]
  case hf => apply Continuous.intervalIntegrable; apply Continuous.mul _ (bas_cont n m); fun_prop
  case hg => apply Continuous.intervalIntegrable; apply Continuous.mul _ (bas_cont n m); fun_prop
  rw [← Real.norm_eq_abs]
  apply le_trans (b := (4/10^21:ℝ)*|(1:ℝ)- -1|)
  · exact intervalIntegral.norm_integral_le_of_norm_le_const (C := 4/10^21) (by
      intro x h
      have hx : |x| ≤ 1 := by
        simp only [uIoc,min_eq_left (by norm_num : (-1:ℝ) ≤ 1),
          max_eq_right (by norm_num : (-1:ℝ) ≤ 1),mem_Ioc] at h
        exact abs_le.mpr ⟨h.1.le,h.2⟩
      have he : |-d.v*x^2| ≤ 4 := by
        rw [abs_mul,abs_neg,abs_pow]
        exact (mul_le_mul hd (pow_le_one₀ (abs_nonneg _) hx) (by positivity)
          (by norm_num)).trans (by norm_num)
      rw [Real.norm_eq_abs,← sub_mul,abs_mul]
      exact (mul_le_mul (remainder he) (bas_bnd n m hx) (abs_nonneg _)
        (by norm_num)).trans (by norm_num))
  · norm_num

def gaussian (d : V) (n : ℕ) (m : Bool) : V :=
 ((taylor d n m).restrict ((-4:V).below d && d.below 4)).blur 800000000000000000000000000000
   (raw d.v n m) (by
     intro h
     simp only [V.restrict,Bool.and_eq_true] at h
     have hd : |d.v| ≤ 4 := abs_le.mpr (by simpa using And.intro (V.le_of h.1.1) (V.le_of h.1.2))
     rw [abs_mul,abs_of_pos unitNpos]
     exact (mul_le_mul_of_nonneg_right (taylor_bnd d n m hd) unitNpos.le).trans
       (by norm_num [unitN]))
@[simp]
theorem gaussian_v (d : V) (n : ℕ) (m : Bool) : (gaussian d n m).v = raw d.v n m := rfl

end Lobe.Fixed.Curvature
end
