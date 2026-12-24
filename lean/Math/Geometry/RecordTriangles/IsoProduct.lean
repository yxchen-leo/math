module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.IsoCount
public import Mathlib.NumberTheory.ArithmeticFunction.Zeta

/-!
# A prime product for the number of isosceles classes plus one

An exponent at a prime congruent to three modulo four must be even.
Every other exponent can be chosen independently over its full range.
-/

@[expose] public section
namespace LatticeTriangles
open ArithmeticFunction Finset
open scoped ArithmeticFunction.zeta
set_option autoImplicit false

variable {m n p : ℕ}

private def indicator : ArithmeticFunction ℕ :=
  ⟨fun k => if k ≠ 0 ∧ ∃ x y : ℕ, k = x^2 + y^2 then 1 else 0, by simp⟩

private theorem indicator_eq (k : ℕ) :
    indicator k = if k ≠ 0 ∧ ∃ x y : ℕ, k = x^2 + y^2 then 1 else 0 := rfl

private theorem norm_factor (hm : m ≠ 0) (hn : n ≠ 0) (hc : m.Coprime n)
    (h : ∃ x y : ℕ, m*n = x^2+y^2) : ∃ x y : ℕ, m = x^2+y^2 := by
  rw [Nat.eq_sq_add_sq_iff] at h ⊢
  intro q hq hq3
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hq
  let _ : Fact q.Prime := ⟨hp⟩
  have he : ¬ q ∣ n := by
    intro hdn
    exact hp.not_dvd_one (hc ▸ Nat.dvd_gcd hd hdn)
  have hh := h q (Nat.mem_primeFactors.mpr ⟨hp,dvd_mul_of_dvd_left hd n,mul_ne_zero hm hn⟩) hq3
  rw [padicValNat.mul hm hn, padicValNat.eq_zero_of_not_dvd he,add_zero] at hh
  exact hh

private theorem indicator_mul : indicator.IsMultiplicative := by
  constructor
  · rw [indicator_eq,ite_eq_left ⟨one_ne_zero,1,0,by norm_num⟩]
  intro m n hc
  by_cases hm : m = 0
  · simp [hm]
  by_cases hn : n = 0
  · simp [hn]
  have h : (∃ x y : ℕ, m*n = x^2+y^2) ↔
      (∃ x y : ℕ, m = x^2+y^2) ∧ ∃ x y : ℕ, n = x^2+y^2 := by
    constructor
    · intro h
      exact ⟨norm_factor hm hn hc h, norm_factor hn hm hc.symm (mul_comm m n ▸ h)⟩
    · rintro ⟨⟨x,y,hx⟩,⟨z,w,hz⟩⟩
      exact Nat.sq_add_sq_mul hx hz
  simp only [indicator_eq,hm,hn,mul_ne_zero hm hn, ne_eq, not_false_eq_true, true_and,h]
  split_ifs <;> simp_all

private theorem prime_indicator (hp : p.Prime) (k : ℕ) :
    indicator (p^k) = if p%4 = 3 then (if Even k then 1 else 0) else 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  by_cases hk : k = 0
  · simp [hk,indicator_mul.1]
  rw [indicator_eq,if_congr (show (p^k ≠ 0 ∧ ∃ x y : ℕ, p^k = x^2+y^2) ↔
      (p%4 = 3 → Even k) by
    rw [and_iff_right (pow_ne_zero _ hp.ne_zero),Nat.eq_sq_add_sq_iff,
      Nat.primeFactors_prime_pow hk hp]
    simp [padicValNat.pow,padicValNat_self]) rfl rfl]
  by_cases h : p%4 = 3 <;> simp [h]

private theorem prime_count (hp : p.Prime) (e : ℕ) :
    (ζ * indicator) (p^(2*e)) = if p%4 = 3 then e+1 else 2*e+1 := by
  rw [zeta_mul_apply,Nat.sum_divisors_prime_pow hp]
  simp_rw [prime_indicator hp]
  by_cases h : p%4 = 3
  · simp only [h, ite_true]
    induction e with
    | zero => decide
    | succ e ih =>
       rw [show 2*(e+1)+1 = 2*e+1+1+1 by omega,sum_range_succ,sum_range_succ,ih]
       simp [Nat.even_add]
  · simp [h]

/-- Local factor contributed by a prime whose exponent in n is e. -/
def normFactor (p e : ℕ) : ℕ := if p%4 = 3 then e+1 else 2*e+1

theorem norm_product (hn : 0 < n) :
    (normDivisors n).card = ∏ p ∈ n.primeFactors, normFactor p (n.factorization p) := by
  have h : (normDivisors n).card = (ζ * indicator) (n^2) := by
    rw [zeta_mul_apply,normDivisors,← Nat.cast_id (Finset.card _),← sum_boole]
    refine sum_congr rfl fun k hk => ?_
    simp only [indicator_eq,and_iff_right (Nat.pos_of_mem_divisors hk).ne']
  rw [h,(isMultiplicative_zeta.mul indicator_mul).multiplicative_factorization _
    (by positivity : n^2 ≠ 0)]
  refine prod_congr ((n^2).support_factorization.trans (Nat.primeFactors_pow n (by decide : 2 ≠ 0)))
    fun p hp => ?_
  have pp := Nat.prime_of_mem_primeFactors hp
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  exact prime_count pp _

/-- A closed product evaluated directly on the grid signatures. -/
theorem iso_product (hn : 0 < n) :
    (isosceles n).card + 1 = ∏ p ∈ n.primeFactors, normFactor p (n.factorization p) :=
  (iso_count hn).trans (norm_product hn)

end LatticeTriangles
