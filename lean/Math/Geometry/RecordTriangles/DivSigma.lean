module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.DivData
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
/-! Efficient positive certificates for the divisor-sum inequality.
   No numerical table of divisor sums is taken as an assumption. -/

namespace LatticeDivisors

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

abbrev Factors := List (ℕ × ℕ)

def product : Factors → ℕ
  | [] => 1
  | (p,e)::xs => p^e * product xs

def geometric (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e+1 => geometric p e + p^(e+1)

def value : Factors → ℕ
  | [] => 1
  | (p,e)::xs => geometric p e * value xs

def valid : Factors → Bool
  | [] => true
  | (p,_)::xs => decide (Nat.Prime p) && decide (Nat.Coprime p (product xs)) && valid xs

theorem geometric_eq (p e : ℕ) :
    geometric p e = ∑ k ∈ Finset.range (e+1), p^k := by
  induction e with
  | zero => simp [geometric]
  | succ e ih => rw [geometric,ih,Finset.sum_range_succ _ (e+1)]

theorem sigma_value (xs : Factors) (hv : valid xs = true) :
    σ 1 (product xs) = value xs := by
  induction xs with
  | nil => simp [product,value]
  | cons a xs ih =>
    rcases a with ⟨p,e⟩
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hv
    rw [product, isMultiplicative_sigma.map_mul_of_coprime (hv.1.2.pow_left e),
      sigma_one_apply_prime_pow hv.1.1, ih hv.2, value, geometric_eq]

theorem S_value {m : ℕ} {xs : Factors} (h : product xs = 2*m) (hv : valid xs = true) :
    S m = value xs := by
  unfold S
  rw [← sigma_one_apply, ← h]
  exact sigma_value xs hv

theorem S_prime_mul {p b : ℕ} (hp : p.Prime) (hb : 0 < b) (hs : 2*b < p) :
    S (b*p) = S b * (p+1) := by
  have hc : Nat.Coprime (2*b) p := by
    exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hs)).symm
  have hsp : σ 1 p = p+1 := by
    rw [sigma_one_apply,hp.divisors,Finset.sum_pair hp.ne_one.symm]
    omega
  unfold S
  rw [← mul_assoc, ← sigma_one_apply, ← sigma_one_apply,
    isMultiplicative_sigma.map_mul_of_coprime hc,hsp]

end LatticeDivisors
