module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.SplitKernel

/-!
# Absolute weights for the Möbius expansion

The two unrestricted residual factors correspond to g and the
complementary divisor of the residual lattice index. Thus their
convolution counts the admissible contents without a coprimality
restriction.
-/

@[expose] public section
namespace LatticeTriangles.Inversion
open ArithmeticFunction Finset Real ErrorSum
open scoped ArithmeticFunction.zeta
set_option autoImplicit false

variable {p d : ℕ}

noncomputable def allDiv : ArithmeticFunction ℝ := (ζ : ArithmeticFunction ℝ)

theorem allDiv_apply (hd : 0 < d) : allDiv d = 1 := by
  simp [allDiv, zeta_apply,hd.ne']

theorem allDiv_mult : IsMultiplicative allDiv :=
  isMultiplicative_zeta.natCast

theorem unrestricted_power (hp : p.Prime) (e : ℕ) :
    (allDiv * allDiv) (p^e) = (e:ℝ) + 1 := by
  rw [convolution_power hp]
  have hi : ∀ i : ℕ, allDiv (p^i) = 1 := fun i => allDiv_apply (pow_pos hp.pos i)
  simp [hi]

theorem first_power (hp : p.Prime) (e : ℕ) :
    (unsigned * radial) (p^(e+1)) = 2 * parameter p ^ (e+1) := by
  rw [two_term hp unsigned_mult.1 (unsigned_vanish hp),unsigned_at hp,
    radial_at hp,radial_at hp,pow_succ]
  ring

theorem both_power (hp : p.Prime) (e : ℕ) :
    (unsigned * (unsigned * radial)) (p^e) = coefficient e * parameter p ^ e := by
  cases e with
  | zero =>
    rw [pow_zero,(unsigned_mult.mul (unsigned_mult.mul radial_mult)).1]
    simp [coefficient]
  | succ e =>
    rw [two_term hp unsigned_mult.1 (unsigned_vanish hp),unsigned_at hp,first_power hp]
    cases e with
    | zero =>
      rw [pow_zero,(unsigned_mult.mul radial_mult).1]
      norm_num [coefficient]
      ring
    | succ e =>
      rw [first_power hp, pow_succ _ (e+1)]
      simp only [coefficient,Nat.succ_ne_zero,Nat.succ_inj,↓reduceIte]
      ring

noncomputable def absoluteSum : ArithmeticFunction ℝ :=
  (unsigned * (unsigned * radial)) * (allDiv * allDiv)

theorem absolute_mult : IsMultiplicative absoluteSum :=
  (unsigned_mult.mul (unsigned_mult.mul radial_mult)).mul (allDiv_mult.mul allDiv_mult)

theorem local_cost (hp : p.Prime) (e : ℕ) :
    absoluteSum (p^e) = cost (parameter p) e := by
  rw [absoluteSum,convolution_power hp,cost_sum]
  apply sum_congr rfl
  intro j hj
  have h : j ≤ e := by have := mem_range.mp hj; omega
  rw [both_power hp,unrestricted_power hp,Nat.cast_sub h]
  ring

theorem absolute_product (hd : 0 < d) : absoluteSum d = productBound d := by
  rw [absolute_mult.multiplicative_factorization _ hd.ne',Finsupp.prod,productBound]
  refine prod_congr rfl ?_
  intro p hp
  exact local_cost (Nat.prime_of_mem_primeFactors hp) _

theorem absolute_bound (hd : 0 < d) : absoluteSum d ≤ 9 * base d :=
  (absolute_product hd).le.trans (product_bound hd)

end LatticeTriangles.Inversion
end
