module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Analysis.DyadicSeries.DyLarge

/-!
# Comparison estimates in the notation of Section 3

These statements use the direction of indexing and variable ranges
of the paper. The uniform remainder can also be taken with 633.
-/

@[expose] public section
noncomputable section
open Real Filter Finset Topology MeasureTheory
namespace MO94143.Dyadic.Correction

variable {x y : ℝ} {s k : ℕ}

theorem grid_bound (hx : 0 < x) (p : ℕ) (hp : 1 ≤ p) :
    (∑' j : ℤ, (x*2^(-j))^p * exp (-(x*2^(-j)))) ≤
      2^p * (∫ t in Set.Ioi (0:ℝ), t^(p-1) * exp (-t)) ∧
    2^p * (∫ t in Set.Ioi (0:ℝ), t^(p-1) * exp (-t)) =
      2^p * ((p-1).factorial:ℝ) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show p ≠ 0 by omega)
  have he := (kernel_integral k).2
  rw [show kernel k = fun t => t^k*exp (-t) by funext t;exact mul_comm _ _] at he
  rw [Nat.succ_sub_one,show (∫ t in Set.Ioi (0:ℝ), t^k * exp (-t)) = k.factorial from he]
  refine ⟨?_,rfl⟩
  refine le_trans (le_of_eq ?_) (moment_grid hx k).2
  rw [← (Equiv.neg ℤ).tsum_eq (fun j => moment (k+1) (grid x j))]
  exact tsum_congr fun j => by rw [show grid x ((Equiv.neg ℤ) j) = x*2^(-j) from mul_comm _ _,
    moment]

theorem logarithm_bounds (hs : 0 < s) (hy : 0 < y) (ht : y ≤ s/2) :
    y^2/(2*s) ≤ excess s y ∧ excess s y ≤ y^2/s ∧
    0 ≤ excess s y-y^2/(2*s) ∧ excess s y-y^2/(2*s) ≤ 2*y^3/(3*s^2) := by
  have hp : 0 < (s:ℝ) := Nat.cast_pos.mpr hs
  exact excess_bounds hs hy.le ht
    (log_quad (by positivity) ((div_le_iff₀ hp).mpr (by linarith)))

theorem delta_bounds (hs : 0 < s) (hy : 0 < y) (ht : y ≤ s/2) :
    0 < delta s y ∧ delta s y ≤ y^2*exp (-y)/s := by
  have hp : 0 < (s:ℝ) := Nat.cast_pos.mpr hs
  have he : 0 < excess s y :=
    lt_of_lt_of_le (by positivity) (logarithm_bounds hs hy ht).1
  have hu := single_approximation hs hy.le ht
    (log_quad (by positivity) ((div_le_iff₀ hp).mpr (by linarith)))
  refine ⟨?_,(le_div_iff₀ hp).mpr ((mul_comm _ _).trans_le hu.2.1)⟩
  rw [delta_exp hs ht]
  exact mul_pos (exp_pos _) (sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos he)))

theorem sharper_error (hs : 0 < s) :
    |offset s - F s - G s/s| ≤ 633/(s:ℝ)^2 := by
  have hp : 0 < (s:ℝ) := Nat.cast_pos.mpr hs
  rw [le_div_iff₀ (by positivity),← abs_of_pos (sq_pos_of_pos hp),← abs_mul]
  have he : (offset s - F s - G s/s)*(s:ℝ)^2 = (s:ℝ)^2*(offset s-F s)-s*G s := by
    field_simp
  rw [he]
  exact scaled_error hs
end MO94143.Dyadic.Correction
