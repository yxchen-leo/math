module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Support.NumberTheory.OEISA279609.RobinReduction

@[expose] public section

/-! # The count of primes in the initial heap -/
namespace A279609Sieve
open Finset

def primeBit (p : ℕ) : ℕ :=
  if p ≤ 256 then if p.Prime then 1 else 0
  else if p.Coprime (Nat.factorial 256) then 1 else 0

theorem primeBit_spec {p : ℕ} (hp : p ≤ 65536) :
    primeBit p = if p.Prime then 1 else 0 := by
  unfold primeBit
  split
  · rfl
  next h =>
    have he : p.Coprime (Nat.factorial 256) ↔ p.Prime := by
      constructor
      · intro hc
        refine Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩
        intro d hd hd' hdiv
        have hs : p.sqrt ≤ 256 := (Nat.sqrt_le_sqrt hp).trans (Nat.sqrt_eq 256).le
        have h₁ := Nat.eq_one_of_dvd_coprimes hc hdiv (Nat.dvd_factorial (by omega) (hd'.trans hs))
        omega
      · exact fun hq => hq.coprime_iff_not_dvd.mpr (fun h' => h (hq.dvd_factorial.mp h'))
    simp only [he]

def count : ℕ → ℕ → ℕ
  | 0, a => primeBit a
  | k+1, a => count k a + count k (a+2^k)

theorem count_spec (k a : ℕ) :
    count k a = ∑ i ∈ Ico a (a+2^k), primeBit i := by
  induction k generalizing a with
  | zero => simp [count]
  | succ k ih =>
    rw [count,ih,ih,sum_Ico_consecutive _ (Nat.le_add_right _ _) (Nat.le_add_right _ _),
      pow_succ, Nat.mul_two,add_assoc]

theorem sieve_bound {p : ℕ} (hp : 2 ≤ p) (hn : ¬p.Prime) :
    p.minFac.Prime ∧ p.minFac^2 ≤ p ∧ p.minFac ∣ p := by
  exact ⟨Nat.minFac_prime (by omega),by
    simpa only [pow_two] using Nat.minFac_sq_le_self (by omega) hn, Nat.minFac_dvd _⟩

set_option maxHeartbeats 8000000 in
theorem prime_count :
    ((Icc 1 65536).filter Nat.Prime).card = 6542 := by
  have h : count 16 1 = 6542 := by decide +kernel
  rw [count_spec,show (1:ℕ)+2^16 = 65537 by norm_num,
    show Ico 1 65537 = Icc (1:ℕ) 65536 by ext i; simp; omega] at h
  rw [← h,← Nat.cast_id ((Icc 1 65536).filter Nat.Prime).card,
    ← sum_boole Nat.Prime]
  exact sum_congr rfl fun i hi => (primeBit_spec (mem_Icc.mp hi).2).symm

end A279609Sieve

#print axioms A279609Sieve.prime_count
