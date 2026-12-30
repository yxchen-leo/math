/-
Developed by Chen Yanxi (@yxchen-leo) with OpenAI Codex.
Ported and extended from Left to Solve, PR #416684 (b2cf4b7c1c159aa7f17e7a892832dfd81b4f7642).
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Apache-2.0. See notices/left-to-solve/SOURCE.md for the statement and the changes.
-/
module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Power bounds for the divisor function

For every natural exponent R there is a constant A such that the R-th power of the divisor
count of N is at most A times N for all positive N. The constant is independent of the number
and size of the prime factors.
-/

@[expose] public section

open Finset

namespace DivisorPower

section
-- An elementary subpower bound on the divisor count, used with a fixed exponent.
open Real
theorem polynomial_power (R : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ a : ℕ, (a+1)^R ≤ C * 2^a := by
  obtain ⟨M,hM⟩ := (tendsto_pow_const_div_const_pow_of_one_lt R
    (show (1:ℝ) < 2 by norm_num)).bddAbove_range
  obtain ⟨C,hC⟩ := exists_nat_gt (max 1 (M*2))
  have h1 := lt_of_le_of_lt (le_max_left _ _) hC
  have h2 := lt_of_le_of_lt (le_max_right _ _) hC
  refine ⟨C,by exact_mod_cast h1.le,fun a => ?_⟩
  have h := hM (Set.mem_range_self (f := fun j : ℕ => (j:ℝ)^R / 2^j) (a+1))
  have ha := (div_le_iff₀ (by positivity : (0:ℝ) < 2^(a+1))).mp h
  have : ((a+1 : ℕ):ℝ)^R ≤ (C:ℝ)*2^a := by
    rw [pow_succ] at ha
    exact ha.trans (by nlinarith only [mul_le_mul_of_nonneg_right h2.le (by positivity : (0:ℝ) ≤ 2^a)])
  exact_mod_cast this

theorem prime_power (R C : ℕ) (h : ∀ a : ℕ, (a+1)^R ≤ C * 2^a) (a p : ℕ)
    (hp : 2 ≤ p) :
    (a+1)^R ≤ (if p < 2^R then C else 1) * p^a := by
  split
  · exact (h a).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp _))
  rename_i hh
  rw [one_mul]
  have ha : a+1 ≤ 2^a := Nat.lt_pow_self (by decide)
  apply (Nat.pow_le_pow_left ha R).trans
  rw [← pow_mul,mul_comm,pow_mul]
  exact Nat.pow_le_pow_left (le_of_not_gt hh) _

theorem tau_power (R : ℕ) :
    ∃ A : ℕ, 1 ≤ A ∧ ∀ N : ℕ, 0 < N → N.divisors.card ^ R ≤ A * N := by
  obtain ⟨C,hC,h⟩ := polynomial_power R
  refine ⟨C^(2^R),one_le_pow₀ hC,fun N hN => ?_⟩
  rw [Nat.card_divisors hN.ne', ← prod_pow]
  apply (prod_le_prod fun p hp => prime_power R C h (N.factorization p) p
    (Nat.prime_of_mem_primeFactors hp).two_le).trans
  rw [prod_mul_distrib,← prod_filter,prod_const, ← Nat.prod_primeFactors_pow_factorization hN.ne']
  apply Nat.mul_le_mul_right
  apply Nat.pow_le_pow_right hC
  have he : (N.primeFactors.filter fun p => p < 2^R) ⊆ range (2^R) :=
    fun _ hp => mem_range.mpr (mem_filter.mp hp).2
  exact (card_le_card he).trans (card_range _).le
end

end DivisorPower
