module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.DivSigma
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-!
# Marginal changes in the divisor sum

For a fixed prime, the ratio of the divisor sums at p n and n
decreases with the exponent of p. No coprimality between the
initial integer and either multiplier is required.
-/

@[expose] public section
namespace LatticeTriangles.Weight
open Finset
open ArithmeticFunction
open scoped ArithmeticFunction.sigma

set_option autoImplicit false

variable {a b n p s v : ℕ}

/-- The sum of the divisors, viewed in the reals. -/
def mass (n : ℕ) : ℝ := (σ 1 n : ℕ)

theorem mass_sum (n : ℕ) : mass n = ∑ d ∈ n.divisors, (d : ℝ) := by
  simp [mass,sigma_apply]

theorem mass_pos (hn : 0 < n) : 0 < mass n := by
  rw [mass_sum]
  exact sum_pos (fun i hi => by exact_mod_cast Nat.pos_of_mem_divisors hi)
    ⟨n,Nat.mem_divisors.mpr ⟨dvd_refl _,hn.ne'⟩⟩

theorem mass_mul (hc : a.Coprime b) : mass (a*b) = mass a * mass b := by
  simp only [mass,isMultiplicative_sigma.map_mul_of_coprime hc,Nat.cast_mul]

theorem mass_one : mass 1 = 1 := by simp [mass]

theorem mass_pow (hp : p.Prime) (e : ℕ) :
    mass (p^e) = ∑ i ∈ range (e+1), (p:ℝ)^i := by
  rw [mass_sum,Nat.sum_divisors_prime_pow hp]
  simp

theorem next_mass (hp : p.Prime) (e : ℕ) :
    mass (p^(e+1)) = p * mass (p^e) + 1 := by
  rw [mass_pow hp,mass_pow hp,sum_range_succ' _ (e+1),mul_sum]
  simp [pow_succ,mul_comm]

theorem mass_geometric (hp : p.Prime) (e : ℕ) :
    mass (p^e) * ((p:ℝ)-1) = (p:ℝ)^(e+1)-1 := by
  induction e with
  | zero => simp [mass_one]
  | succ e ih =>
    rw [next_mass hp,pow_succ _ (e+1)]
    linear_combination (p:ℝ)*ih

private theorem mass_pow_mono (hp : p.Prime) (e j : ℕ) :
    mass (p^e) ≤ mass (p^(e+j)) := by
  rw [mass_pow hp,mass_pow hp]
  exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun i _ _ => by positivity)

theorem ratio_prime (hp : p.Prime) {t : ℕ} (ht : 0 < t) (hc : p.Coprime t) (e : ℕ) :
    mass (p*(p^e*t)) / mass (p^e*t) = p + 1 / mass (p^e) := by
  rw [← mul_assoc,← pow_succ',mass_mul (hc.pow_left (e+1)),mass_mul (hc.pow_left e),
    next_mass hp]
  have hm := mass_pos ht
  have h := mass_pos (pow_pos hp.pos e)
  field_simp

theorem ratio_drops (hp : p.Prime) (hn : 0 < n) (hv : 0 < v) :
    mass (p*(n*v)) / mass (n*v) ≤ mass (p*n) / mass n ∧
      (p.Coprime v → mass (p*(n*v)) / mass (n*v) = mass (p*n) / mass n) := by
  obtain ⟨e,t,hpt,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hp.ne_one
  obtain ⟨j,w,hpw,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hv.ne' p hp.ne_one
  have ht : 0 < t := Nat.pos_of_mul_pos_left hn
  have hw : 0 < w := Nat.pos_of_mul_pos_left hv
  have hc := hp.coprime_iff_not_dvd.mpr hpt
  have hd := hp.coprime_iff_not_dvd.mpr hpw
  rw [show p^e*t*(p^j*w) = p^(e+j)*(t*w) by rw [pow_add]; ring,
    ratio_prime hp (mul_pos ht hw) (hc.mul_right hd) (e+j),ratio_prime hp ht hc e]
  constructor
  · exact add_le_add le_rfl (one_div_le_one_div_of_le (mass_pos (pow_pos hp.pos e))
      (mass_pow_mono hp e j))
  · intro h
    have hj : j = 0 := by
      by_contra hj
      exact hp.coprime_iff_not_dvd.mp h (dvd_mul_of_dvd_left (dvd_pow_self _ hj) _)
    simp [hj]

/-- The gain from adjoining an arbitrary factor cannot increase with the base.
It is unchanged when that factor is coprime to the extra part. -/
theorem ratio_mul (hn : 0 < n) (hv : 0 < v) (hs : 0 < s) :
    mass (s*(n*v)) / mass (n*v) ≤ mass (s*n) / mass n ∧
      (s.Coprime v → mass (s*(n*v)) / mass (n*v) = mass (s*n) / mass n) := by
  induction s using Nat.recOnMul generalizing n with
  | zero => omega
  | one => simp [(mass_pos (mul_pos hn hv)).ne',(mass_pos hn).ne']
  | prime p hp => exact ratio_drops hp hn hv
  | mul i j hi hj =>
    have hi0 : 0 < i := Nat.pos_of_mul_pos_right hs
    have hj0 : 0 < j := Nat.pos_of_mul_pos_left hs
    have factor (x : ℕ) (hx : 0 < x) :
        mass (i*j*x) / mass x = (mass (i*(j*x)) / mass (j*x)) * (mass (j*x) / mass x) := by
      rw [mul_assoc,div_mul_div_cancel₀ (mass_pos (mul_pos hj0 hx)).ne']
    rw [factor _ (mul_pos hn hv),factor _ hn]
    have h₁ := hi (mul_pos hj0 hn) hi0
    rw [mul_assoc j n v] at h₁
    have h₂ := hj hn hj0
    constructor
    · exact mul_le_mul h₁.1 h₂.1
        (div_nonneg (mass_pos (mul_pos hj0 (mul_pos hn hv))).le (mass_pos (mul_pos hn hv)).le)
        (div_nonneg (mass_pos (mul_pos hi0 (mul_pos hj0 hn))).le (mass_pos (mul_pos hj0 hn)).le)
    · intro hc
      rw [h₁.2 hc.coprime_mul_right,h₂.2 hc.coprime_mul_left]

end LatticeTriangles.Weight
