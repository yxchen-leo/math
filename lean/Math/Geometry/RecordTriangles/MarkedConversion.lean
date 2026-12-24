module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.IsoBridge
public import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# The lattice correction in the grid count

The only counting function introduced here is defined from actual grid
shapes and the divisor sum H of the reduction. No extra geometric formula
is assumed in these conversion estimates.
-/

@[expose] public section
namespace LatticeTriangles
open Finset Real
open OMA.S_oeis_a372916
open OMA.R_oeis_a372916_R1_H2_R1

set_option autoImplicit false

variable {n : ℕ}

/-- The number represented by M after converting from oriented shapes.
Identifying it with the count of marked directions is a geometric step. -/
def adjusted (n : ℕ) : ℕ := oriented n + H n - 1

theorem H_lower (hn : 0 < n) : 2*n ≤ H n := by
  have h : 1 ∈ (2*n).divisors.filter clean :=
    mem_filter.mpr ⟨Nat.one_mem_divisors.mpr (by omega),by simp [clean]⟩
  have hi := single_le_sum (f := fun d => 2*n / d) (fun i _ => Nat.zero_le _) h
  simpa only [H,Nat.div_one] using hi

theorem H_upper (hn : 0 < n) : (H n : ℝ) ≤ 2*n*(1+log (2*n)) := by
  have h := harmonic_le_one_add_log (2*n)
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,
    Nat.cast_mul,Nat.cast_ofNat] at h
  rw [H,Nat.cast_sum]
  calc
    _ = ∑ d ∈ (2*n).divisors.filter clean, 2*(n:ℝ)*(d:ℝ)⁻¹ := by
      refine sum_congr rfl ?_
      intro d hd
      have h₀ := (mem_filter.mp hd).1
      rw [Nat.cast_div (Nat.dvd_of_mem_divisors h₀)
        (by exact_mod_cast (Nat.pos_of_mem_divisors h₀).ne'),Nat.cast_mul,
        Nat.cast_ofNat,div_eq_mul_inv]
    _ ≤ ∑ d ∈ Icc 1 (2*n), 2*(n:ℝ)*(d:ℝ)⁻¹ := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro d hd
        have h₀ := (mem_filter.mp hd).1
        exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors h₀,
          Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors h₀)⟩
      · intro i _ _
        positivity
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left h (by positivity)

/-- The exact adjustment formula holds at every positive index.
Only multiplication and addition of natural numbers occur in it. -/
theorem adjusted_exact (hn : 0 < n) :
    2*triangleCount n + H n = adjusted n + correction n := by
  have h : 2*triangleCount n + 1 = oriented n + correction n := count_with_product hn
  have := H_lower hn
  unfold adjusted
  omega

theorem conversion (hn : 0 < n) :
    (adjusted n:ℝ) - 2*n*(1+log (2*n)) ≤ 2*triangleCount n ∧
    2*(triangleCount n:ℝ) ≤ adjusted n := by
  have he := adjusted_exact hn
  have hlo := H_lower hn
  have hi := (correction_bounds n hn).2.trans (divisor_cap hn)
  have hu : 2*triangleCount n ≤ adjusted n := by omega
  have h₁ : adjusted n ≤ 2*triangleCount n + H n := by omega
  have h₂ : (adjusted n:ℝ) ≤ 2*(triangleCount n:ℝ) + H n := by exact_mod_cast h₁
  exact ⟨by linarith only [h₂,H_upper hn],by exact_mod_cast hu⟩

end LatticeTriangles
