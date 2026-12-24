module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.WeightIncrement

/-!
# Relative growth of the average

For a prime at least five, multiplying the modulus by that prime
increases the average by at most the relative increase of σ₋₁.
-/

@[expose] public section
namespace LatticeTriangles.Weight
open Finset
open ArithmeticFunction
open scoped ArithmeticFunction.sigma

set_option autoImplicit false

variable {A : ℕ → ℝ} {m n p t : ℕ}

/-- Reciprocal divisor sum. -/
noncomputable def reciprocal (n : ℕ) : ℝ := mass n / n

theorem reciprocal_pos (hn : 0 < n) : 0 < reciprocal n :=
  div_pos (mass_pos hn) (by positivity)

theorem reciprocal_mul (hc : m.Coprime n) :
    reciprocal (m*n) = reciprocal m * reciprocal n := by
  rw [reciprocal,reciprocal,reciprocal,Nat.cast_mul,mass_mul hc,div_mul_div_comm]

theorem reciprocal_sum (hn : 0 < n) :
    reciprocal n = ∑ d ∈ n.divisors, 1 / (d:ℝ) := by
  unfold reciprocal
  rw [mass_sum,← Nat.sum_div_divisors n (fun k => (k:ℝ)),div_eq_mul_inv,sum_mul]
  refine sum_congr rfl ?_
  intro d hd
  have hd₀ : (d:ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
  have hn₀ : (n:ℝ) ≠ 0 := by positivity
  rw [Nat.cast_div (Nat.dvd_of_mem_divisors hd) hd₀]
  field_simp

theorem reciprocal_mono (hm : 0 < m) (hn : 0 < n) (h : m ∣ n) :
    reciprocal m ≤ reciprocal n := by
  rw [reciprocal_sum hm,reciprocal_sum hn]
  exact sum_le_sum_of_subset_of_nonneg
    (fun i hi => Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hi).trans h,hn.ne'⟩)
    (fun _ _ _ => by positivity)

theorem average_change (ha : AreaBounds A) (hp : p.Prime) (ht : 0 < t)
    (hc : p.Coprime t) (e : ℕ) :
    0 ≤ average A (p^(e+1)*t) - average A (p^e*t) ∧
    (p:ℝ)^(e+1) * (average A (p^(e+1)*t) - average A (p^e*t)) ≤ 4/7 := by
  have h (j : ℕ) : weightedSum A (p^j*t) = (p:ℝ)^j * t * average A (p^j*t) := by
    have := hp.pos
    unfold average
    push_cast
    field_simp
  obtain ⟨hl,hu⟩ := increment_bounds ha hp ht hc e
  have eq : weightedSum A (p^(e+1)*t) - p * weightedSum A (p^e*t) =
      (p:ℝ)^(e+1) * (average A (p^(e+1)*t) - average A (p^e*t)) * t := by
    rw [h (e+1),h e,pow_succ (p:ℝ)]
    ring
  rw [eq] at hl hu
  have ht' : (0:ℝ) < t := by positivity
  have hp' : (0:ℝ) < p := by exact_mod_cast hp.pos
  exact ⟨nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_left hl ht') (by positivity),
    le_of_mul_le_mul_right hu ht'⟩

private theorem prime_limit (hp : p.Prime) (h5 : 5 ≤ p) (e : ℕ) :
    (4/7:ℝ) * p * mass (p^e) ≤ (p:ℝ)^(e+1) := by
  have hp' : (5:ℝ) ≤ p := by exact_mod_cast h5
  have hm := mass_pos (pow_pos hp.pos e)
  calc
    _ ≤ ((p:ℝ)-1) * mass (p^e) := mul_le_mul_of_nonneg_right (by linarith) hm.le
    _ ≤ _ := by rw [mul_comm,mass_geometric hp]; linarith

theorem average_step (ha : AreaBounds A) (hp : p.Prime) (h5 : 5 ≤ p) (hn : 0 < n) :
    average A n ≤ average A (p*n) ∧
    average A (p*n) / reciprocal (p*n) ≤ average A n / reciprocal n := by
  obtain ⟨e,t,hpt,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hp.ne_one
  have ht : 0 < t := Nat.pos_of_mul_pos_left hn
  have hc := hp.coprime_iff_not_dvd.mpr hpt
  have hp' := hp.pos
  obtain ⟨hl,hu⟩ := average_change ha hp ht hc e
  rw [← mul_assoc,← pow_succ']
  refine ⟨sub_nonneg.mp hl,?_⟩
  have hprod : ((p:ℝ) * mass (p^e)) * (average A (p^(e+1)*t) - average A (p^e*t))
      ≤ average A (p^e*t) := by
    have hm := mass_pos (pow_pos hp.pos e)
    apply le_trans _ (average_bounds ha hn).1
    have hd : (p:ℝ) * mass (p^e) ≤ (p:ℝ)^(e+1) * (7/4) := by
      linarith only [prime_limit hp h5 e]
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_right hd hl
      _ = ((p:ℝ)^(e+1) * (average A (p^(e+1)*t) - average A (p^e*t))) * (7/4) := by ring
      _ ≤ 1 := by linarith only [hu]
  rw [div_le_div_iff₀ (reciprocal_pos (mul_pos (pow_pos hp.pos _) ht)) (reciprocal_pos hn),
    reciprocal_mul (hc.pow_left e),reciprocal_mul (hc.pow_left (e+1)),
    ← mul_assoc,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (reciprocal_pos ht).le
  rw [reciprocal, reciprocal, next_mass hp, Nat.cast_pow, Nat.cast_pow, pow_succ (p:ℝ)]
  field_simp
  linarith only [hprod]

end LatticeTriangles.Weight
