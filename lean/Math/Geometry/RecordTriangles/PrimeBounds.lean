module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.PrimeCost

/-!
# Explicit bounds at all prime powers

We compare cubes at the six exceptional primes, so every finite
comparison uses rational numbers only. A uniform bound for the next
increment treats every exponent larger than five.
-/

@[expose] public section
namespace LatticeTriangles.ErrorSum
open Real Finset
set_option autoImplicit false

noncomputable def parameter (p : ℕ) : ℝ :=
  if p % 4 = 1 then 1 / √(p:ℝ) else 0

noncomputable def base (p : ℕ) : ℝ := (p:ℝ)^(1/3:ℝ)

noncomputable def margin (p : ℕ) : ℝ :=
  if p = 2 then 2 else if p = 3 then 145/100 else if p = 5 then 223/100
  else if p = 7 then 105/100 else if p = 13 then 121/100
  else if p = 17 then 107/100 else 1

theorem margin_one (p : ℕ) : 1 ≤ margin p := by
  unfold margin
  split_ifs <;> norm_num

theorem base_pos {p : ℕ} (hp : 0 < p) : 0 < base p := by
  unfold base
  positivity

theorem base_cube (p : ℕ) : base p ^ 3 = p := by
  unfold base
  rw [← Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ p)]
  norm_num

theorem base_ge {p : ℕ} {y : ℝ} (h : y^3 ≤ p) : y ≤ base p := by
  apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0)
  · unfold base
    positivity
  · rw [base_cube]; exact h

theorem parameter_nonneg (p : ℕ) : 0 ≤ parameter p := by
  unfold parameter
  split <;> positivity

theorem parameter_upper {p : ℕ} (hp : 0 < p) {r : ℝ} (hr : 0 ≤ r)
    (h : 1 ≤ r^2*p) : parameter p ≤ r := by
  unfold parameter
  split
  · apply (div_le_iff₀ (Real.sqrt_pos.mpr (by positivity : (0:ℝ)<p))).mpr
    apply le_of_sq_le_sq _ (by positivity)
    rwa [mul_pow, sq_sqrt (by positivity : (0:ℝ)≤p), one_pow]
  · exact hr

theorem bound_from_cubes {p : ℕ} {y : ℝ} (hp : 0 < p)
    (hu : parameter p ≤ y) (hy : y ≤ 9/20)
    (hc : ∀ j : ℕ, j ≤ 5 → cost y j ^ 3 ≤ (margin p)^3 * (p:ℝ)^j)
    (ht : (parameter p = 0 ∧ 7/6 ≤ base p) ∨ 5/3 ≤ base p)
    (e : ℕ) : cost (parameter p) e ≤ margin p * base p ^ e := by
  have hn := parameter_nonneg p
  have h₀ := base_pos hp
  have h₁ := margin_one p
  have low (j : ℕ) (hj : j ≤ 5) : cost (parameter p) j ≤ margin p * base p ^ j := by
    apply (cost_mono hn hu j).trans
    apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0)
    · exact mul_nonneg (by linarith) (by positivity)
    rw [mul_pow, ← pow_mul, Nat.mul_comm j 3, pow_mul, base_cube]
    exact hc j hj
  induction e with
  | zero => exact low _ (by decide)
  | succ j ih =>
    by_cases hj : j+1 ≤ 5
    · exact low _ hj
    have h5 : (5:ℝ) ≤ j := by exact_mod_cast (show 5 ≤ j by omega)
    rw [pow_succ, ← mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih h₀.le)
    rcases ht with ⟨he,ht⟩|ht
    · rw [he, nonsplit, nonsplit, Nat.cast_succ]
      nlinarith
    · have hb := cost_lower hn (hu.trans hy) j
      have hs := (step_bounds hn (hu.trans hy) (j+1)).2
      rw [cost]
      nlinarith

theorem nonsplit_large {p : ℕ} (hp : 8 ≤ p) (hx : p % 4 ≠ 1) (e : ℕ) :
    cost (parameter p) e ≤ margin p * base p ^ e := by
  have h₂ : 2 ≤ base p := base_ge (by exact_mod_cast (show 2^3 ≤ p by omega))
  have hm := margin_one p
  rw [parameter, ite_eq_right hx, nonsplit]
  induction e with
  | zero => simpa using hm
  | succ e ih =>
    rw [Nat.cast_succ, pow_succ, ← mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by linarith))
    nlinarith

theorem split_large {p : ℕ} (hp : 27 ≤ p) (e : ℕ) :
    cost (parameter p) e ≤ margin p * base p ^ e := by
  have h₃ : 3 ≤ base p := base_ge (by exact_mod_cast (show 3^3 ≤ p by omega))
  have hm := margin_one p
  have hn := parameter_nonneg p
  have hu : parameter p ≤ 1/3 := by
    apply parameter_upper (by omega) (by norm_num)
    have : (27:ℝ) ≤ p := by exact_mod_cast hp
    linarith
  induction e with
  | zero => simpa [cost] using hm
  | succ j ih =>
    rw [pow_succ, ← mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by linarith))
    cases j with
    | zero => simp only [cost, step]; linarith
    | succ j =>
      have hy : parameter p ≤ 9/20 := by linarith
      have hb := cost_lower hn hy (j+1)
      rw [Nat.cast_succ] at hb
      have hs := (step_bounds hn hy (j+1+1)).2
      rw [cost]
      nlinarith

theorem small_two (e : ℕ) : cost (parameter 2) e ≤ margin 2 * base 2 ^ e := by
  apply bound_from_cubes (y := 0) (by decide) (by norm_num [parameter]) (by norm_num)
  · intro j hj
    rw [nonsplit]
    interval_cases j <;> norm_num [margin]
  · exact Or.inl ⟨by norm_num [parameter],base_ge (by norm_num)⟩

theorem small_three (e : ℕ) : cost (parameter 3) e ≤ margin 3 * base 3 ^ e := by
  apply bound_from_cubes (y := 0) (by decide) (by norm_num [parameter]) (by norm_num)
  · intro j hj
    rw [nonsplit]
    interval_cases j <;> norm_num [margin]
  · exact Or.inl ⟨by norm_num [parameter],base_ge (by norm_num)⟩

theorem small_seven (e : ℕ) : cost (parameter 7) e ≤ margin 7 * base 7 ^ e := by
  apply bound_from_cubes (y := 0) (by decide) (by norm_num [parameter]) (by norm_num)
  · intro j hj
    rw [nonsplit]
    interval_cases j <;> norm_num [margin]
  · exact Or.inl ⟨by norm_num [parameter],base_ge (by norm_num)⟩

theorem small_five (e : ℕ) : cost (parameter 5) e ≤ margin 5 * base 5 ^ e := by
  apply bound_from_cubes (y := 4473/10000) (by decide)
    (parameter_upper (by decide) (by norm_num) (by norm_num)) (by norm_num)
  · intro j hj
    interval_cases j <;> norm_num [cost,step,margin]
  · exact Or.inr (base_ge (by norm_num))

theorem small_thirteen (e : ℕ) : cost (parameter 13) e ≤ margin 13 * base 13 ^ e := by
  apply bound_from_cubes (y := 2774/10000) (by decide)
    (parameter_upper (by decide) (by norm_num) (by norm_num)) (by norm_num)
  · intro j hj
    interval_cases j <;> norm_num [cost,step,margin]
  · exact Or.inr (base_ge (by norm_num))

theorem small_seventeen (e : ℕ) : cost (parameter 17) e ≤ margin 17 * base 17 ^ e := by
  apply bound_from_cubes (y := 2426/10000) (by decide)
    (parameter_upper (by decide) (by norm_num) (by norm_num)) (by norm_num)
  · intro j hj
    interval_cases j <;> norm_num [cost,step,margin]
  · exact Or.inr (base_ge (by norm_num))

theorem prime_bound {p : ℕ} (hp : p.Prime) (e : ℕ) :
    cost (parameter p) e ≤ margin p * base p ^ e := by
  by_cases h : 27 ≤ p
  · exact split_large h e
  by_cases ht : 8 ≤ p ∧ p % 4 ≠ 1
  · exact nonsplit_large ht.1 ht.2 e
  have hs : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 13 ∨ p = 17 := by
    have hn : 2 ≤ p := hp.two_le
    have H : p ≠ 4 ∧ p ≠ 6 ∧ p ≠ 9 ∧ p ≠ 21 ∧ p ≠ 25 := by
      refine ⟨?_,?_,?_,?_,?_⟩ <;> intro he <;> subst p <;> revert hp <;> decide
    omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl
  · exact small_two e
  · exact small_three e
  · exact small_five e
  · exact small_seven e
  · exact small_thirteen e
  · exact small_seventeen e

end LatticeTriangles.ErrorSum
end
