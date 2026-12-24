module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.InformationTheory.SmoothGrouping.GroupingEntropy

@[expose] public section
open Finset
noncomputable section
namespace EntropyGrouping

variable {B n : ℕ} {d : ℝ}

private lemma invroot_square {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (-(1/2:ℝ)))^2 = x⁻¹ := by
  rw [← Real.rpow_mul_natCast hx, show -(1/2:ℝ)* ↑(2:ℕ) = -1 by norm_num, Real.rpow_neg_one]

theorem threshold_one (hB : 0 < B) {ε : ℝ} (he : 0 ≤ ε) (he' : ε < 1) :
    Equation86 B 1 ε ↔ B ≤ 11 := by
  rw [equation_86_iff hB zero_lt_one he he', one_add_one_eq_two]
  have hb := Nat.cast_pos (α := ℝ) |>.mpr hB
  have et := invroot_square (show (0:ℝ) ≤ 2 from zero_le_two)
  have ht := Real.rpow_nonneg (show (0:ℝ) ≤ 2 from zero_le_two) (-(1/2))
  have hn := neg_nonpos.mpr (div_nonneg (show (0:ℝ) ≤ 1 from zero_le_one) zero_le_two)
  refine ⟨fun h => by_contra fun h' => ?_,fun h => ?_⟩
  · have h12 : (12:ℝ) ≤ B := by exact_mod_cast Nat.lt_of_not_ge h'
    have h12' : (0:ℝ) < 12 := by norm_num
    have hle := Real.rpow_le_rpow_of_nonpos h12' h12 hn
    have eq := invroot_square h12'.le
    nlinarith only [h,hle,eq,et,sq_nonneg ((12:ℝ)^(-(1/2:ℝ)) - 29/100),
      sq_nonneg ((2:ℝ)^(-(1/2:ℝ)) - 71/100)]
  · have h11 : (B:ℝ) ≤ 11 := by exact_mod_cast h
    have hle := Real.rpow_le_rpow_of_nonpos hb h11 hn
    have h11' : (0:ℝ) ≤ 11 := by norm_num
    have e := invroot_square h11'
    have hx := Real.rpow_nonneg h11' (-(1/2))
    have lower : 3/10 ≤ (11:ℝ)^(-(1/2:ℝ)) := by nlinarith only [hx,e]
    have other : 7/10 ≤ (2:ℝ)^(-(1/2:ℝ)) := by nlinarith only [ht,et]
    linarith only [hle,lower,other]

/-- Order condition (3.4) for m uniform retained tail entries after the
leading coordinate in Example 3.2. -/
theorem fits_example {m N : ℕ} (hm : 0 < m) (hN : m+1 < N) :
    (1/4 : ℝ) / (N - (m + 1 : ℝ)) ≤ 3 / ((m:ℝ) * (m+4)) ↔
      (m+8)^2 ≤ 12*N + 52 := by
  have hp := (Nat.cast_pos (α := ℝ)).mpr hm
  have hs : (0:ℝ) < N - (m + 1 : ℝ) := sub_pos.mpr (by exact_mod_cast hN)
  rw [div_le_div_iff₀ hs (mul_pos hp (by positivity)), ← Nat.cast_le (α := ℝ)]
  push_cast
  exact ⟨fun h => by linarith only [h], fun h => by linarith only [h]⟩

end EntropyGrouping
