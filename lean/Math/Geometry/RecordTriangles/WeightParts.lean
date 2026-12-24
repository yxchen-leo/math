module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.WeightMass
public import Mathlib.Data.Nat.Totient

/-!
# Splitting the index

The first factor retains exactly the powers of primes congruent to one
modulo four. The complementary factor keeps all other prime powers.
-/

@[expose] public section
namespace LatticeTriangles.Weight
open Finset
open ArithmeticFunction
open scoped ArithmeticFunction.sigma

set_option autoImplicit false

variable {m n p : ℕ}

def splitPart (n : ℕ) : ℕ :=
  n.factorization.prod fun p e => (if p % 4 = 1 then p else 1)^e

def core (n : ℕ) : ℕ :=
  n.factorization.prod fun p e => (if p % 4 = 1 then 1 else p)^e

theorem split_mul (hm : 0 < m) (hn : 0 < n) :
    splitPart (m*n) = splitPart m * splitPart n := by
  rw [splitPart,Nat.factorization_mul hm.ne' hn.ne']
  exact Finsupp.prod_add_index' (fun a => pow_zero _) (fun a i j => pow_add _ i j)

theorem core_mul (hm : 0 < m) (hn : 0 < n) : core (m*n) = core m * core n := by
  rw [core,Nat.factorization_mul hm.ne' hn.ne']
  exact Finsupp.prod_add_index' (fun a => pow_zero _) (fun a i j => pow_add _ i j)

theorem at_prime (hp : p.Prime) :
    splitPart p = (if p % 4 = 1 then p else 1) ∧
    core p = (if p % 4 = 1 then 1 else p) := by
  simp [splitPart,core,hp.factorization,Finsupp.prod_single_index]

theorem at_power (hp : p.Prime) (e : ℕ) :
    splitPart (p^e) = (if p % 4 = 1 then p else 1)^e ∧
    core (p^e) = (if p % 4 = 1 then 1 else p)^e := by
  induction e with
  | zero => simp [splitPart,core]
  | succ e ih =>
    rw [pow_succ,split_mul (pow_pos hp.pos e) hp.pos,core_mul (pow_pos hp.pos e) hp.pos,
      ih.1, ih.2,(at_prime hp).1,(at_prime hp).2,pow_succ,pow_succ]
    exact ⟨rfl,rfl⟩

theorem parts (hn : 0 < n) : splitPart n * core n = n := by
  unfold splitPart core
  rw [← Finsupp.prod_mul]
  conv => rhs; rw [← Nat.prod_factorization_pow_eq_self hn.ne']
  congr 1
  funext p e
  split <;> simp

theorem split_pos (hn : 0 < n) : 0 < splitPart n :=
  Nat.pos_of_mul_pos_right (show 0 < splitPart n * core n by rw [parts hn]; exact hn)

theorem core_pos (hn : 0 < n) : 0 < core n :=
  Nat.pos_of_mul_pos_left (show 0 < splitPart n * core n by rw [parts hn]; exact hn)

theorem split_dvd (hn : 0 < n) : splitPart n ∣ n := ⟨_,(parts hn).symm⟩

theorem core_dvd (hn : 0 < n) : core n ∣ n :=
  ⟨splitPart n,by rw [mul_comm,parts hn]⟩

/-- A prime of one type cannot occur in the other factor. -/
theorem prime_away (hp : p.Prime) (n : ℕ) :
    (p % 4 = 1 → p.Coprime (core n)) ∧ (p % 4 ≠ 1 → p.Coprime (splitPart n)) := by
  constructor <;> intro h <;> simp only [core,splitPart,Finsupp.prod] <;>
    apply Nat.Coprime.prod_right <;> intro q hq <;> apply Nat.Coprime.pow_right <;> split
  all_goals try exact Nat.coprime_one_right _
  all_goals
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    have hq' := Nat.prime_of_mem_primeFactors (show q ∈ n.primeFactors from hq)
    rcases (Nat.dvd_prime hq').mp hd with e|e
    · exact hp.ne_one e
    · subst p; contradiction

theorem parts_coprime (n : ℕ) : (splitPart n).Coprime (core n) := by
  apply Nat.coprime_of_dvd'
  intro p hp h₁ h₂
  by_cases h : p % 4 = 1
  · exact (hp.coprime_iff_not_dvd.mp ((prime_away hp n).1 h) h₂).elim
  · exact (hp.coprime_iff_not_dvd.mp ((prime_away hp n).2 h) h₁).elim

end LatticeTriangles.Weight
