module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.InformationTheory.CirculantEntropy.ConditionalEntropy

-- Adapted and reorganized for Lean 4.35.0. See NOTICE for attribution.

@[expose] public section

/-!
# The size condition in the original question on partial circulant products

For n ≥ 2 the floor prescribed in MO 176987 is strictly less than n exactly
when n ≥ 22027. This identifies the whole range in the original question,
where the sampled matrix must have fewer rows than columns.
-/

noncomputable section
namespace Circulant.Conditional
open OMA.S_mo_176987 Real

lemma exp_ten : (22026:ℝ) < exp 10 ∧ exp 10 < (22027:ℝ) := by
  have h : exp 10 = exp 1 ^ 10 := by simp
  rw [h]
  constructor
  · exact lt_of_lt_of_le (by norm_num : (22026:ℝ) < 2.7182818283^10)
      (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le _)
  · exact lt_of_le_of_lt (pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le _)
      (by norm_num : (2.7182818286:ℝ)^10 < 22027)

theorem cutoff (n : ℕ) (hn : 2 ≤ n) : rows n < n ↔ 22027 ≤ n := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hl := log_pos (show (1:ℝ) < n by exact_mod_cast (by omega : 1 < n))
  have hlog : 10*(n:ℝ)/log n < n ↔ 10 < log n := by
    rw [div_lt_iff₀ hl]
    constructor
    · intro h
      by_contra! he
      linarith only [h,mul_le_mul_of_nonneg_left he hp.le,show 10*(n:ℝ)=(n:ℝ)*10 by ring]
    · intro h
      rw [mul_comm 10]
      exact mul_lt_mul_of_pos_left h hp
  rw [rows,Nat.floor_lt (by positivity),hlog,← exp_lt_exp,exp_log hp]
  constructor
  · intro h
    have he : 22026 < n := by exact_mod_cast exp_ten.1.trans h
    omega
  · intro h
    exact exp_ten.2.trans_le (by exact_mod_cast h)

lemma rows_pos {n : ℕ} (hn : 2 ≤ n) : 0 < rows n := by
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hn)
  have hl := Real.log_pos ((Nat.one_lt_cast (α := ℝ)).mpr hn)
  rw [rows, Nat.floor_pos, le_div_iff₀ hl, one_mul]
  linarith only [Real.log_le_sub_one_of_pos hp, hp]

/-- This explicit bound covers every n ≥ 2 meeting the original m < n. -/
theorem source (n : ℕ) (hn : 22027 ≤ n) :
    0 < rows n ∧ rows n < n ∧
    (n:ℝ)/10 ≤ given (bitsOut n (rows n) (by omega)) ∧
    (n:ℝ)/10 ≤ entropy (bitsOut n (rows n) (by omega)) := by
  have h₂ : 2 ≤ n := by omega
  have he := all_n n h₂
  exact ⟨rows_pos h₂, (cutoff n h₂).mpr hn, he.1, he.1.trans he.2⟩

end Circulant.Conditional
end
