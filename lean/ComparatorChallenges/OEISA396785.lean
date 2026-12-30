/-
Independent comparison statements for OEIS A396785. These are obligations only.
The proofs are in Math.NumberTheory.OEISA396785 and do not import this module.
The initial recurrence and membership condition adapt the statement by
Sudharsan Rajendiran from Left to Solve, PR #416684.
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Apache-2.0. See notices/left-to-solve/SOURCE.md.
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section
open Finset

namespace OEISA396785

def b : ℕ → ℕ
  | 0 => 4
  | n + 1 =>
    if Nat.gcd (b n) (n + 1) = 1 then b n + (n + 1) else (n + 1) / Nat.gcd (b n) (n + 1)

def InSeq (p : ℕ) : Prop := p.Prime ∧ ∀ k : ℕ, 1 < k → b (k * p) ≠ p

def d (n : ℕ) := (b (n-1)).gcd n

def advance (i x : ℕ) : ℕ :=
  if x.gcd i = 1 then x + i else i / x.gcd i

def scan (p : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | l+1, i, x =>
    let y := advance (i+1) x
    if y = p ∧ p < i+1 ∧ p ∣ i+1 then false else scan p l (i+1) y

def member (p : ℕ) : Bool :=
  decide (p.Prime) && scan p ((6*p-2)*p) 0 4

theorem infinite : Set.Infinite {p : ℕ | InSeq p} := by
  sorry

theorem strictly_more (p : ℕ) (_ : InSeq p) : ∃ q : ℕ, p < q ∧ InSeq q := by
  sorry

theorem least_greater (N : ℕ) :
    ∃ q : ℕ, N < q ∧ InSeq q ∧ ∀ p : ℕ, N < p → InSeq p → q ≤ p := by
  sorry

theorem member_correct (p : ℕ) : member p = true ↔ InSeq p := by
  sorry

theorem membership_iff (p : ℕ) :
    InSeq p ↔ p.Prime ∧ ∀ k ∈ Icc 2 (6*p-2), b (k*p) ≠ p := by
  sorry

theorem membership_square (p : ℕ) :
    InSeq p ↔ p.Prime ∧ ∀ k, 1 < k → k^2 ≤ 4000000*p → b (k*p) ≠ p := by
  sorry

theorem cube_d {n : ℕ} (hn : 0 < n) (hp : 1 < b n) :
    d n ^ 3 ≤ 4000000*n := by
  sorry

theorem enumeration :
    ∃ u : ℕ → ℕ, StrictMono u ∧ Set.range u = {p | InSeq p} ∧
      ∀ s : ℝ, Summable (fun i : ℕ => 1 / (u i : ℝ)^s) ↔ 1 < s := by
  sorry

theorem reciprocal_tail :
    ∃ a M : ℕ, 1 < M ∧ a.Coprime M ∧ ∀ N : ℕ, ∃ S : Finset ℕ,
      (∀ n ∈ S, N < n ∧ n ≡ a [MOD M] ∧ InSeq n) ∧
      1/(4*(M:ℝ)) < ∑ n ∈ S, 1/(n:ℝ) := by
  sorry

theorem reciprocal_not_summable :
    ¬ Summable (fun n : ℕ => if member n then 1/(n:ℝ) else 0) := by
  sorry

theorem product_addition {p q : ℕ} (hp : InSeq p) (hq : InSeq q) : d (p*q) = 1 := by
  sorry

theorem many_odd_semiprimes :
    Set.Infinite {n : ℕ | Odd n ∧ d n = 1 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ n = p*q} := by
  sorry

end OEISA396785
