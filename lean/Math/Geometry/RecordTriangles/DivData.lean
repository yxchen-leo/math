module

public import Mathlib.NumberTheory.Divisors

@[expose] public section
namespace LatticeDivisors

def S (a : ℕ) := ∑ d ∈ (2*a).divisors, d

def Witness (n : ℕ) : Prop :=
  ∃ b s v u k : ℕ, n = b*s*v ∧ 0 < b ∧ 0 < s ∧ 0 < v ∧ 0 < k ∧ k < s ∧
    u ∈ ([2,3,4,6,8,16] : List ℕ) ∧ u ∣ k ∧ Nat.Coprime u n ∧
    6 ∣ b*k*v ∧ 0 < S (b*s) ∧ 53*s*u*S (b*s) ≤ 50*k^2*S (b*u)

end LatticeDivisors
