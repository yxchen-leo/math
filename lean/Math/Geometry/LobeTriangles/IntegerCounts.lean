module

public import Math.Geometry.LobeTriangles.LobeValue

/-!
# Exact polynomial mass and the number of test intervals

The full binomial sum gives the mass for every natural exponent.
The next-term estimate is written without division by a term,
so it remains meaningful even when a term vanishes.
-/

@[expose] public section
noncomputable section
namespace Lobe.Fixed.Curvature
open Set Real Filter
open scoped Topology

open Lobe.Dual IntegerOpt

theorem next_term {b : ℝ} {n : ℕ} (hb : 0 ≤ b) (hn : (n:ℝ)*b ≤ 2) (i : ℕ) :
    |(n.choose (i+1):ℝ)*(-b)^(i+1)| ≤
      2/((i:ℝ)+1) * |(n.choose i:ℝ)*(-b)^i| := by
  have hc : (n.choose (i+1):ℝ)*((i:ℝ)+1) = (n.choose i:ℝ)*↑(n-i) := by
    exact_mod_cast Nat.choose_succ_right_eq n i
  have hm : ((n-i:ℕ):ℝ)*b ≤ 2 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n i) hb).trans hn
  rw [abs_mul,abs_mul,abs_pow,abs_pow,abs_neg,abs_of_nonneg hb,abs_of_nonneg
    (Nat.cast_nonneg _),abs_of_nonneg (Nat.cast_nonneg _),
    div_mul_eq_mul_div,le_div_iff₀ (by positivity),pow_succ]
  calc
    _ = ((n.choose (i+1):ℝ)*((i:ℝ)+1))*b*b^i := by ring
    _ = (n.choose i:ℝ) * b^i * (↑(n-i)*b) := by rw [hc];ring
    _ ≤ _ := by rw [mul_comm (2:ℝ)];exact mul_le_mul_of_nonneg_left hm (by positivity)

theorem exact_part (n : ℕ) (b : ℝ) : part n n b = (1-b)^n := by
  rw [sub_eq_add_neg,add_comm,add_pow]
  simp only [part,one_pow,mul_one]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem polynomial_mass (A : ℝ) (n : ℕ) : den A n = total n n 0 1 (step A) := by
  rw [← integral_den,← trunk_int]
  apply intervalIntegral.integral_congr
  intro x _
  rw [trunk,exact_part]
  change _ * ((1 - 1*x^2)*(1-step A*x^2)^n) = _
  rw [mul_assoc]

theorem mass_ten (n : ℕ) :
    den 10 n = ∑ i ∈ Finset.range (n+1), 4*(n.choose i:ℝ) /
      ((-100:ℝ)^i*(2*(i:ℝ)+1)*(2*(i:ℝ)+3)) := by
  rw [polynomial_mass,total]
  apply Finset.sum_congr rfl
  intro i _
  rw [show -step 10 = (-100:ℝ)⁻¹ by norm_num [step], inv_pow]
  simp only [IntegerOpt.factor,Nat.zero_add,one_mul,Nat.cast_add,Nat.cast_one,
    Nat.cast_mul,Nat.cast_ofNat]
  rw [show 2*((i:ℝ)+1)+1=2*i+3 by ring]
  have ha : (-100:ℝ)^i ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp
  ring

def runLength {b c : V} {l u : ℕ} {xs : List (ℕ × ℕ)} (_ : run b c u l xs) := xs.length

theorem interval_counts :
    runLength run10_0 + runLength run10_1 = 25 ∧
    runLength run100_0 + runLength run100_1 = 52 ∧
    runLength run1000_0 + runLength run1000_1 = 87 := by
  exact ⟨rfl,rfl,rfl⟩

end Lobe.Fixed.Curvature
end
