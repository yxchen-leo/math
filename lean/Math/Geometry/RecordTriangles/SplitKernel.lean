module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.ErrorProduct
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# The two split Möbius factors

The two copies of the Möbius function allow a rational split prime to
be chosen on either side of a conjugate pair, on both sides or on neither.
The coefficient for the area term retains the signs. For the estimate of
the error we take absolute values and include the reciprocal square root
of the norm.
-/

@[expose] public section
namespace LatticeTriangles.Inversion
open ArithmeticFunction Finset Real Weight ErrorSum
open scoped ArithmeticFunction.Moebius
set_option autoImplicit false

variable {p m n : ℕ}

noncomputable def signed : ArithmeticFunction ℝ :=
  ⟨fun n => if core n = 1 then (μ n:ℝ) else 0, by simp⟩

noncomputable def radial : ArithmeticFunction ℝ :=
  ⟨fun n => if core n = 1 then 1 / √(n:ℝ) else 0, by simp⟩

noncomputable def unsigned : ArithmeticFunction ℝ :=
  ⟨fun n => |signed n| * radial n, by simp⟩

theorem signed_apply (n : ℕ) :
    signed n = if core n = 1 then (μ n:ℝ) else 0 := rfl

theorem radial_apply (n : ℕ) :
    radial n = if core n = 1 then 1 / √(n:ℝ) else 0 := rfl

theorem unsigned_apply (n : ℕ) : unsigned n = |signed n| * radial n := rfl

theorem unit_product {a b : ℕ} : a*b = 1 ↔ a = 1 ∧ b = 1 := by
  constructor
  · intro he
    exact ⟨Nat.eq_one_of_dvd_one ⟨b,he.symm⟩,
      Nat.eq_one_of_dvd_one ⟨a,by rw [mul_comm,he]⟩⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem signed_mult : IsMultiplicative signed := by
  rw [IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [signed_apply,core],?_⟩
  intro m n hm hn h
  rw [signed_apply,signed_apply,signed_apply,core_mul (Nat.pos_of_ne_zero hm)
    (Nat.pos_of_ne_zero hn),isMultiplicative_moebius.2 h,Int.cast_mul]
  simp only [unit_product]
  by_cases h₁ : core m = 1 <;> by_cases h₂ : core n = 1 <;> simp [h₁,h₂]

theorem radial_mult : IsMultiplicative radial := by
  rw [IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [radial_apply,core],?_⟩
  intro m n hm hn _
  rw [radial_apply,radial_apply,radial_apply,core_mul (Nat.pos_of_ne_zero hm)
    (Nat.pos_of_ne_zero hn),Nat.cast_mul,Real.sqrt_mul (by positivity)]
  simp only [unit_product]
  by_cases h₁ : core m = 1 <;> by_cases h₂ : core n = 1 <;>
    simp [h₁,h₂,mul_comm]

theorem unsigned_mult : IsMultiplicative unsigned := by
  refine ⟨by rw [unsigned_apply,signed_mult.1,radial_mult.1]; norm_num,?_⟩
  intro m n h
  rw [unsigned_apply,unsigned_apply,unsigned_apply,signed_mult.2 h,radial_mult.2 h,
    abs_mul,mul_mul_mul_comm]

theorem signed_at (hp : p.Prime) :
    signed p = if p % 4 = 1 then -1 else 0 := by
  rw [signed_apply,(at_prime hp).2,moebius_apply_prime hp]
  split <;> simp [hp.ne_one]

theorem signed_vanish (hp : p.Prime) {e : ℕ} (he : 2 ≤ e) :
    signed (p^e) = 0 := by
  rw [signed_apply,moebius_apply_prime_pow hp (by omega),ite_eq_right (by omega : e ≠ 1)]
  simp

theorem radial_at (hp : p.Prime) (e : ℕ) :
    radial (p^e) = parameter p ^ e := by
  have sq : √((p:ℝ)^e) = (√(p:ℝ))^e := by
    induction e with
    | zero => simp
    | succ e ih => rw [pow_succ,Real.sqrt_mul (by positivity),ih,pow_succ]
  rw [radial_apply,(at_power hp e).2,Nat.cast_pow,sq,parameter]
  by_cases h : p % 4 = 1
  · simp [h]
  · cases e with
    | zero => simp
    | succ e => simp [h,hp.ne_one]

theorem unsigned_at (hp : p.Prime) : unsigned p = parameter p := by
  have h := radial_at hp 1
  rw [pow_one,pow_one] at h
  rw [unsigned_apply,signed_at hp,h,parameter]
  split <;> norm_num

theorem unsigned_vanish (hp : p.Prime) {e : ℕ} (he : 2 ≤ e) :
    unsigned (p^e) = 0 := by
  rw [unsigned_apply,signed_vanish hp he,abs_zero,zero_mul]

theorem convolution (f g : ArithmeticFunction ℝ) (n : ℕ) :
    (f*g) n = ∑ i ∈ n.divisors, f i * g (n/i) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun i j => f i * g j)]

theorem convolution_power (hp : p.Prime) (f g : ArithmeticFunction ℝ) (e : ℕ) :
    (f*g) (p^e) = ∑ j ∈ range (e+1), f (p^j) * g (p^(e-j)) := by
  rw [convolution,Nat.sum_divisors_prime_pow hp]
  apply sum_congr rfl
  intro j hj
  rw [Nat.pow_div (by have := mem_range.mp hj; omega : j ≤ e) hp.pos]

theorem two_term (hp : p.Prime) {f : ArithmeticFunction ℝ}
    (h₁ : f 1 = 1) (h₂ : ∀ {i : ℕ}, 2 ≤ i → f (p^i) = 0)
    (g : ArithmeticFunction ℝ) (e : ℕ) :
    (f*g) (p^(e+1)) = g (p^(e+1)) + f p * g (p^e) := by
  rw [convolution_power hp,sum_range_succ',sum_range_succ']
  have hz : (∑ i ∈ range e, f (p^(i+1+1)) * g (p^(e+1-(i+1+1)))) = 0 := by
    exact sum_eq_zero fun i _ => by rw [h₂ (by omega),zero_mul]
  rw [hz,zero_add,pow_zero,h₁,one_mul,Nat.sub_zero,Nat.zero_add,pow_one,
    Nat.add_sub_cancel,add_comm]

end LatticeTriangles.Inversion
end
