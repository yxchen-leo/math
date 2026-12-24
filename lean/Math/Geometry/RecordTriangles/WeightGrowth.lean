module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.WeightBounds

/-!
# Divisibility and the main-term weight

The normalized weight divided by the reciprocal divisor sum depends
only on the split part. This proves the equality case without requiring
the multiplier to be coprime to the original index.
-/

@[expose] public section
namespace LatticeTriangles.Weight
open Finset
open ArithmeticFunction
open scoped ArithmeticFunction.sigma

set_option autoImplicit false

variable {A : ℕ → ℝ} {m n p : ℕ}

noncomputable def W (A : ℕ → ℝ) (n : ℕ) : ℝ :=
  reciprocal (core n) * average A (splitPart n)

theorem W_pos (ha : AreaBounds A) (hn : 0 < n) : 0 < W A n :=
  mul_pos (reciprocal_pos (core_pos hn))
    (lt_of_lt_of_le zero_lt_one (average_bounds ha (split_pos hn)).1)

theorem normalized (A : ℕ → ℝ) (hn : 0 < n) :
    W A n / reciprocal n = average A (splitPart n) / reciprocal (splitPart n) := by
  have h : reciprocal n = reciprocal (splitPart n) * reciprocal (core n) :=
    (congrArg reciprocal (parts hn)).symm.trans (reciprocal_mul (parts_coprime n))
  have hc := reciprocal_pos (core_pos hn)
  have hs := reciprocal_pos (split_pos hn)
  rw [W,h]
  field_simp

theorem growth_prime (ha : AreaBounds A) (hp : p.Prime) (hn : 0 < n) :
    W A n ≤ W A (p*n) ∧ W A (p*n) / reciprocal (p*n) ≤ W A n / reciprocal n := by
  rw [normalized A (mul_pos hp.pos hn),normalized A hn]
  unfold W
  rw [split_mul hp.pos hn,core_mul hp.pos hn,(at_prime hp).1,(at_prime hp).2]
  by_cases h : p % 4 = 1
  · have h5 : 5 ≤ p := by have := hp.two_le; omega
    simp only [ite_eq_left h,one_mul]
    have g := average_step ha hp h5 (split_pos hn)
    exact ⟨mul_le_mul_of_nonneg_left g.1 (reciprocal_pos (core_pos hn)).le,g.2⟩
  · simp only [ite_eq_right h,one_mul]
    exact ⟨mul_le_mul_of_nonneg_right
      (reciprocal_mono (core_pos hn) (mul_pos hp.pos (core_pos hn)) (dvd_mul_left _ _))
      (zero_le_one.trans (average_bounds ha (split_pos hn)).1),le_rfl⟩

theorem growth_multi (ha : AreaBounds A) (hm : 0 < m) (hn : 0 < n) :
    W A n ≤ W A (m*n) ∧ W A (m*n) / reciprocal (m*n) ≤ W A n / reciprocal n := by
  induction m using Nat.recOnMul generalizing n with
  | zero => omega
  | one => simp
  | prime p hp => exact growth_prime ha hp hn
  | mul a b ia ib =>
    have hb : 0 < b := Nat.pos_of_mul_pos_left hm
    have left := ia (Nat.pos_of_mul_pos_right hm) (mul_pos hb hn)
    have right := ib hb hn
    rw [mul_assoc]
    exact ⟨right.1.trans left.1,left.2.trans right.2⟩

theorem normalized_eq (A : ℕ → ℝ) (hm : 0 < m) (hn : 0 < n) (h : splitPart m = 1) :
    W A (m*n) / reciprocal (m*n) = W A n / reciprocal n := by
  rw [normalized A (mul_pos hm hn),normalized A hn,split_mul hm hn,h,one_mul]

/-- The divisibility comparison, including its nonsplit equality case. -/
theorem growth (ha : AreaBounds A) (hm : 0 < m) (hn : 0 < n) (h : m ∣ n) :
    1 ≤ W A n / W A m ∧ W A n / W A m ≤ reciprocal n / reciprocal m ∧
      (splitPart (n/m) = 1 → W A n / W A m = reciprocal n / reciprocal m) := by
  obtain ⟨k,rfl⟩ := h
  have hk : 0 < k := Nat.pos_of_mul_pos_left hn
  rw [Nat.mul_div_cancel_left _ hm,mul_comm m k]
  obtain ⟨h₁,h₂⟩ := growth_multi ha hk hm
  have hw := W_pos ha hm
  have hp := reciprocal_pos hm
  have hq := reciprocal_pos (mul_pos hk hm)
  rw [one_le_div hw,div_le_div_iff₀ hw hp,div_eq_div_iff hw.ne' hp.ne']
  rw [div_le_div_iff₀ hq hp] at h₂
  refine ⟨h₁,by simpa only [mul_comm (reciprocal (k*m))] using h₂,?_⟩
  intro heq
  have hu := normalized_eq A hk hm heq
  rw [div_eq_div_iff hq.ne' hp.ne'] at hu
  simpa only [mul_comm (reciprocal (k*m))] using hu

theorem W_even (ha : AreaBounds A) (hn : 0 < n) : 3 / 2 ≤ W A (2*n) := by
  have h₀ : 3 / 2 ≤ W A 2 := by
    rw [W,(at_prime Nat.prime_two).1,(at_prime Nat.prime_two).2]
    have h₂ : reciprocal 2 = 3/2 := by
      have h₁ : mass 2 = 3 := by
        have h := next_mass Nat.prime_two 0
        norm_num [mass_one] at h
        exact h
      norm_num [reciprocal,h₁]
    simp only [show 2%4 ≠ 1 by decide,ite_false,h₂]
    exact le_mul_of_one_le_right (by norm_num) (average_bounds ha (by decide : 0 < 1)).1
  rw [mul_comm 2 n]
  exact h₀.trans (growth_multi ha hn (by decide : 0 < 2)).1

end LatticeTriangles.Weight
