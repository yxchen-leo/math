module

public import Math.Geometry.LobeTriangles.GaussianTails
public import Math.Geometry.LobeTriangles.InteriorTrials
public import Math.Geometry.LobeTriangles.IntegerGrid

/-!
# A second comparison for all three maximizing exponents

The Gaussian bounds control the tails. The interior proof uses
298 individual trials when A = 10. For A = 100 or A = 1000 it needs
only the immediate neighbors of the candidate, since strict concavity
on the entire remaining interval has already been established.
-/

@[expose] public section
noncomputable section
namespace Lobe.Fixed.Curvature
open Set Real Filter
open scoped Topology

open IntegerOpt
variable {A : ℝ} {n : ℕ}

theorem scaled_grid (A : ℝ) (n : ℕ) : Uniform.scale A n = n * step A := by
  unfold Uniform.scale step
  ring

theorem outside_10 (hn : 0 < n) (he : n ≤ 100 ∨ 400 ≤ n) :
    value 10 n < 895382200659438/10^15 := by
  have hs : Uniform.scale 10 n ≤ 1 ∨ 4 ≤ Uniform.scale 10 n := by
    unfold Uniform.scale
    rcases he with h|h
    · left
      rw [div_le_iff₀ (by norm_num : (0:ℝ) < 10^2)]
      norm_num
      exact_mod_cast h
    right
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 10^2)]
    norm_num
    exact_mod_cast h
  have hu : (994:ℝ)/1000 ≤ √(Uniform.factor 10) := by
    rw [Real.le_sqrt (by norm_num) (Uniform.factor_mem (by norm_num : (1:ℝ)<10)).1.le]
    norm_num [Uniform.factor,step]
  apply lt_of_le_of_lt (Uniform.sandwich (by norm_num : (1:ℝ)<10) hn).2
  rw [div_lt_iff₀ (by linarith)]
  exact (far_tails (Uniform.scale_nonneg _ _) hs).trans
    (lt_of_lt_of_le (by norm_num) (mul_le_mul_of_nonneg_left hu (by norm_num)))

theorem outside_large (ha : 100 ≤ A) (hn : 0 < n)
    (he : Uniform.scale A n ≤ 7/4 ∨ 2 ≤ Uniform.scale A n) :
    value A n < 8955294/10000000 := by
  have hA : 1 < A := by linarith
  have hu : (99994:ℝ)/100000 ≤ √(Uniform.factor A) := by
    rw [Real.le_sqrt (by norm_num) (Uniform.factor_mem hA).1.le]
    unfold Uniform.factor
    linarith [(large_step ha).2]
  apply lt_of_le_of_lt (Uniform.sandwich hA hn).2
  rw [div_lt_iff₀ (by linarith)]
  exact (near_tails (Uniform.scale_nonneg _ _) he).trans
    (lt_of_lt_of_le (by norm_num) (mul_le_mul_of_nonneg_left hu (by norm_num)))

theorem exterior (ha : 100 ≤ A) (hn : 0 < n) (he : ¬ interiorGrid A n) :
    value A n < 8955294/10000000 := by
  apply outside_large ha hn
  rw [scaled_grid]
  simp only [interiorGrid,mem_Icc] at he
  exact (not_and_or.mp he).imp (fun h => (lt_of_not_ge h).le) (fun h => (lt_of_not_ge h).le)

theorem second_10 : optimal 10 188 := by
  apply unique_best (by norm_num) (by norm_num)
  intro n hn he
  have ht : (895382200659438:ℝ)/10^15 < value 10 188 :=
    lt_trans (by norm_num) value_188.1
  by_cases h : n ≤ 100 ∨ 400 ≤ n
  · exact (outside_10 hn h).trans ht
  exact (competitors ⟨by omega,by omega⟩ he).trans ht

theorem second_100 : optimal 100 18803 := by
  apply unique_best (by norm_num) (by norm_num)
  intro n hn he
  by_cases h : interiorGrid 100 n
  · exact interior_100 hn he h
  exact (exterior (by norm_num) hn h).trans (lt_trans (by norm_num) value_18803.1)

theorem second_1000 : optimal 1000 1880215 := by
  apply unique_best (by norm_num) (by norm_num)
  intro n hn he
  by_cases h : interiorGrid 1000 n
  · exact interior_1000 hn he h
  exact (exterior (by norm_num) hn h).trans (lt_trans (by norm_num) value_1880215.1)

end Lobe.Fixed.Curvature
end
