module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.WeightAverage

/-!
# The exact increment of an area average

Passing from exponent e to e+1 transfers mass only at the last
two exponents. These identities use finite sums, including e = 0.
-/

@[expose] public section
namespace LatticeTriangles.Weight
open Finset
open ArithmeticFunction
open scoped ArithmeticFunction.sigma

set_option autoImplicit false

variable {p t : ℕ} {A : ℕ → ℝ}

noncomputable def localSum (B : ℕ → ℝ) (p e : ℕ) : ℝ :=
  ∑ i ∈ range (e+1), ((p^(e-i)).totient:ℝ) * B i

theorem local_step (B : ℕ → ℝ) (hp : p.Prime) (e : ℕ) :
    localSum B p (e+1) = p * localSum B p e + (B (e+1) - B e) := by
  rw [localSum,localSum,sum_range_succ _ (e+1),sum_range_succ _ e,sum_range_succ _ e]
  have h : (∑ i ∈ range e, ((p^(e+1-i)).totient:ℝ) * B i) =
      p * ∑ i ∈ range e, ((p^(e-i)).totient:ℝ) * B i := by
    rw [mul_sum]
    refine sum_congr rfl ?_
    intro i hi
    have := mem_range.mp hi
    have he : e+1-i = e-i+1 := by omega
    rw [he,pow_succ',Nat.totient_mul_of_prime_of_dvd hp (dvd_pow_self _ (by omega)),
      Nat.cast_mul,mul_assoc]
  rw [h]
  simp only [Nat.sub_self,Nat.add_sub_cancel_left,pow_zero,Nat.totient_one,
    Nat.cast_one,one_mul,pow_one,Nat.totient_prime hp,Nat.cast_sub hp.one_le]
  ring

theorem weighted_local (A : ℕ → ℝ) (hp : p.Prime) (ht : 0 < t)
    (hc : p.Coprime t) (e : ℕ) :
    weightedSum A (p^e*t) =
      ∑ d ∈ t.divisors, ((t/d).totient:ℝ) * localSum (fun i => A (p^i*d)) p e := by
  rw [weightedSum,divisor_sum (pow_pos hp.pos e) ht (hc.pow_left e),
    Nat.sum_divisors_prime_pow hp,sum_comm]
  refine sum_congr rfl ?_
  intro d hd
  rw [localSum,mul_sum]
  refine sum_congr rfl ?_
  intro i hi
  have hie : i ≤ e := Nat.le_of_lt_succ (mem_range.mp hi)
  have hd' := Nat.dvd_of_mem_divisors hd
  have hpi : p^i ∣ p^e := pow_dvd_pow p hie
  have cp : (p^e / p^i).Coprime (t/d) :=
    Nat.Coprime.of_dvd (Nat.div_dvd_of_dvd hpi) (Nat.div_dvd_of_dvd hd') (hc.pow_left e)
  rw [← Nat.div_mul_div_comm hpi hd',Nat.totient_mul cp,Nat.cast_mul,
    Nat.div_eq_of_eq_mul_left (pow_pos hp.pos i)
      (show p^e = p^(e-i)*p^i by rw [← pow_add,Nat.sub_add_cancel hie])]
  ring

theorem increment (A : ℕ → ℝ) (hp : p.Prime) (ht : 0 < t)
    (hc : p.Coprime t) (e : ℕ) :
    weightedSum A (p^(e+1)*t) - p * weightedSum A (p^e*t) =
      ∑ d ∈ t.divisors, ((t/d).totient:ℝ) * (A (p^(e+1)*d) - A (p^e*d)) := by
  rw [weighted_local A hp ht hc,weighted_local A hp ht hc,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro d _
  rw [local_step _ hp]
  ring

theorem increment_bounds (ha : AreaBounds A) (hp : p.Prime) (ht : 0 < t)
    (hc : p.Coprime t) (e : ℕ) :
    0 ≤ weightedSum A (p^(e+1)*t) - p * weightedSum A (p^e*t) ∧
    weightedSum A (p^(e+1)*t) - p * weightedSum A (p^e*t) ≤ 4 / 7 * t := by
  rw [increment A hp ht hc e]
  constructor
  · refine sum_nonneg ?_
    intro d hd
    have hd' := Nat.pos_of_mem_divisors hd
    exact mul_nonneg (by positivity) (sub_nonneg.mpr
      (ha.2 _ _ (mul_pos (pow_pos hp.pos _) hd')
        (mul_dvd_mul (pow_dvd_pow p (Nat.le_succ e)) (dvd_refl d))))
  · rw [mul_comm,← totient_total t,sum_mul]
    refine sum_le_sum ?_
    intro d hd
    have hd' := Nat.pos_of_mem_divisors hd
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith only [(ha.1 _ (mul_pos (pow_pos hp.pos e) hd')).1,
      (ha.1 _ (mul_pos (pow_pos hp.pos (e+1)) hd')).2]

end LatticeTriangles.Weight
