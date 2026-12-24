module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.UnsignedKernel

/-!
# The signed main term

The sum over contents yields the ordinary divisor sum before the two
Möbius factors are applied. At every split prime their action replaces
the divisor sum by the totient. The other prime powers are unchanged.
-/

@[expose] public section
namespace LatticeTriangles.Inversion
open Finset Real Weight ArithmeticFunction
set_option autoImplicit false
variable {p n : ℕ}

noncomputable def linear : ArithmeticFunction ℝ :=
  ⟨fun n => (n:ℝ),by simp⟩

theorem linear_apply (n : ℕ) : linear n = (n:ℝ) := rfl

theorem linear_mult : IsMultiplicative linear :=
  ⟨by rw [linear_apply,Nat.cast_one],fun {_ _} _ => Nat.cast_mul _ _⟩

noncomputable def divisorMass : ArithmeticFunction ℝ := allDiv * linear

theorem divisorMass_mult : IsMultiplicative divisorMass := allDiv_mult.mul linear_mult

theorem divisorMass_apply (n : ℕ) : divisorMass n = mass n := by
  rw [divisorMass,mul_comm,convolution,mass_sum]
  apply sum_congr rfl
  intro i hi
  have hdiv := Nat.mem_divisors.mp hi
  rw [linear_apply,allDiv_apply (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hdiv.2)
    hdiv.1) (Nat.pos_of_mem_divisors hi)),mul_one]

noncomputable def signedSum : ArithmeticFunction ℝ :=
  signed * (signed * divisorMass)

theorem signedSum_mult : IsMultiplicative signedSum :=
  signed_mult.mul (signed_mult.mul divisorMass_mult)

theorem first_signed (hp : p.Prime) (hs : p % 4 = 1) (e : ℕ) :
    (signed * divisorMass) (p^e) = (p:ℝ)^e := by
  cases e with
  | zero => rw [pow_zero,pow_zero,(signed_mult.mul divisorMass_mult).1]
  | succ e =>
    rw [two_term hp signed_mult.1 (signed_vanish hp), signed_at hp,
      ite_eq_left hs,divisorMass_apply,divisorMass_apply,mass_pow hp,mass_pow hp,
      sum_range_succ _ (e+1)]
    ring

theorem signed_power (hp : p.Prime) (e : ℕ) :
    signedSum (p^e) = (splitPart (p^e)).totient * mass (core (p^e)) := by
  rw [(at_power hp e).1,(at_power hp e).2]
  cases e with
  | zero => simp only [pow_zero,signedSum_mult.1,Nat.totient_one,Nat.cast_one,mass_one,mul_one]
  | succ e =>
    rw [signedSum,two_term hp signed_mult.1 (signed_vanish hp),signed_at hp]
    by_cases h : p % 4 = 1
    · rw [ite_eq_left h,ite_eq_left h,ite_eq_left h,one_pow,mass_one,mul_one,
        Nat.totient_prime_pow_succ hp,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub hp.one_le,
        Nat.cast_one,first_signed hp h,first_signed hp h,pow_succ]
      ring
    · rw [ite_eq_right h,ite_eq_right h,ite_eq_right h,one_pow,Nat.totient_one,
        Nat.cast_one,one_mul,zero_mul,add_zero,two_term hp signed_mult.1 (signed_vanish hp),
        signed_at hp,ite_eq_right h,zero_mul,add_zero,divisorMass_apply]

theorem signed_value (hn : 0 < n) :
    signedSum n = (splitPart n).totient * mass (core n) := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => simp [core,splitPart,mass_one,signedSum_mult.1]
  | prime_pow p k hp _ => exact signed_power hp k
  | coprime a b ha hb hc ia ib =>
    have ha' : 0 < a := by omega
    have hb' : 0 < b := by omega
    rw [signedSum_mult.2 hc,ia ha',ib hb',split_mul ha' hb',core_mul ha' hb',
      Nat.totient_mul (hc.of_dvd (split_dvd ha') (split_dvd hb')),Nat.cast_mul,
      mass_mul (hc.of_dvd (core_dvd ha') (core_dvd hb')),mul_mul_mul_comm]

end LatticeTriangles.Inversion
end
