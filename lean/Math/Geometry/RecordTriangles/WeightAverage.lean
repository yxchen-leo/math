module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.WeightParts

/-!
# Averaging over the divisors of the split part

The coefficient of A(f) is the proportion of residues whose greatest
common divisor with the modulus is f. In particular the weights sum to one.
-/

@[expose] public section
namespace LatticeTriangles.Weight
open Finset
open ArithmeticFunction
open scoped ArithmeticFunction.sigma

set_option autoImplicit false

variable {m n p : ℕ} {A : ℕ → ℝ}

/-- The area assumptions used in the arithmetic part of the argument. -/
def AreaBounds (A : ℕ → ℝ) : Prop :=
  (∀ n, 0 < n → 1 ≤ A n ∧ A n ≤ 11 / 7) ∧
    ∀ m n, 0 < n → m ∣ n → A m ≤ A n

noncomputable def weightedSum (A : ℕ → ℝ) (s : ℕ) : ℝ :=
  ∑ f ∈ s.divisors, ((s/f).totient : ℝ) * A f

noncomputable def average (A : ℕ → ℝ) (s : ℕ) : ℝ := weightedSum A s / s

theorem totient_total (s : ℕ) : (∑ f ∈ s.divisors, ((s/f).totient : ℝ)) = s := by
  norm_cast
  rw [Nat.sum_div_divisors _ Nat.totient,Nat.sum_totient]

theorem average_bounds (ha : AreaBounds A) (hn : 0 < n) :
    1 ≤ average A n ∧ average A n ≤ 11 / 7 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [average,le_div_iff₀ hn',div_le_iff₀ hn']
  constructor
  · rw [one_mul,← totient_total n,weightedSum]
    exact sum_le_sum fun i hi =>
      le_mul_of_one_le_right (by positivity) (ha.1 i (Nat.pos_of_mem_divisors hi)).1
  · rw [mul_comm,← totient_total n,sum_mul,weightedSum]
    exact sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (ha.1 i (Nat.pos_of_mem_divisors hi)).2 (by positivity)

theorem average_formula (A : ℕ → ℝ) (hn : 0 < n) :
    average A n = ∑ f ∈ n.divisors, A f / f *
      ∏ p ∈ (n/f).primeFactors, (1 - (p:ℝ)⁻¹) := by
  rw [average,weightedSum,div_eq_mul_inv,sum_mul]
  refine sum_congr rfl ?_
  intro f hf
  have hf₀ : (f:ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hf).ne'
  have hn₀ : (n:ℝ) ≠ 0 := by positivity
  have tot (t : ℕ) : (t.totient:ℝ) = (t:ℝ) *
      ∏ p ∈ t.primeFactors, (1 - (p:ℝ)⁻¹) := by
    have eq := congrArg (fun z : ℚ => (z:ℝ)) (Nat.totient_eq_mul_prod_factors t)
    push_cast at eq
    exact eq
  rw [tot,Nat.cast_div (Nat.dvd_of_mem_divisors hf) hf₀]
  field_simp

private theorem factor_gcd {i j : ℕ} (hi : i ∣ m) (hc : j.Coprime m) :
    (i*j).gcd m = i := by
  obtain ⟨k,rfl⟩ := hi
  rw [Nat.gcd_mul_left,hc.coprime_mul_left_right.gcd_eq_one,mul_one]

/-- A divisor factors uniquely across two coprime moduli. -/
theorem divisor_sum (hm : 0 < m) (hn : 0 < n) (hc : m.Coprime n) (F : ℕ → ℝ) :
    (∑ t ∈ (m*n).divisors, F t) =
      ∑ i ∈ m.divisors, ∑ j ∈ n.divisors, F (i*j) := by
  rw [← sum_product']
  symm
  refine sum_nbij' (fun u => u.1*u.2) (fun d => (d.gcd m,d.gcd n)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨i,j⟩ h
    rcases mem_product.mp h with ⟨hi,hj⟩
    exact Nat.mem_divisors.mpr ⟨mul_dvd_mul (Nat.dvd_of_mem_divisors hi)
      (Nat.dvd_of_mem_divisors hj),(mul_pos hm hn).ne'⟩
  · intro d _
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,hm.ne'⟩,
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,hn.ne'⟩⟩
  · rintro ⟨i,j⟩ h
    rcases mem_product.mp h with ⟨hi,hj⟩
    have hd := Nat.dvd_of_mem_divisors hi
    have he := Nat.dvd_of_mem_divisors hj
    exact Prod.ext (factor_gcd hd (hc.symm.coprime_dvd_left he))
      (by change (i*j).gcd n = j; rw [mul_comm,factor_gcd he (hc.coprime_dvd_left hd)])
  · intro d hd
    exact (hc.gcd_mul d).symm.trans (Nat.gcd_eq_left (Nat.dvd_of_mem_divisors hd))
  · intro u _
    rfl

end LatticeTriangles.Weight
