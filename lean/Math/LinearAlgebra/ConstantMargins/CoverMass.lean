module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.LinearAlgebra.ConstantMargins.CoverDefinitions
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.NormNum

@[expose] public section
/-!
# Factorial coefficient identity

All statements here are over the rationals. In the last theorem one may take
the index type to be Fin k × Fin k, with a and b the entries of A and B.
The constraints on the complementary entries follow from the row sums.
-/

namespace CoverMass
open Finset
set_option autoImplicit false

theorem choose_value {n m : ℕ} (hm : m ≤ n) :
    (n.choose m : ℚ) = n.factorial /
      ((m.factorial : ℚ) * (n-m).factorial) := by
  have h₁ : (0 : ℚ) < m.factorial := by exact_mod_cast Nat.factorial_pos _
  have h₂ : (0 : ℚ) < (n-m).factorial := by exact_mod_cast Nat.factorial_pos _
  apply (eq_div_iff (mul_pos h₁ h₂).ne').2
  rw [← mul_assoc]
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial hm

theorem edge {a b m n : ℕ} (hab : a ≤ b) (hma : a ≤ m)
    (h : m-a ≤ n-b) :
    factor m a * factor (n-m) (b-a) / factor n b =
      (b.choose a : ℚ) / ((n-b).choose (m-a) : ℚ) := by
  rw [choose_value hab, choose_value h]
  unfold factor
  rw [show n-m-(b-a) = n-b-(m-a) by omega]
  have hp (k : ℕ) : 0 < (k.factorial : ℚ) := by exact_mod_cast Nat.factorial_pos k
  have h₁ := hp (m-a)
  have h₂ := hp (n-b-(m-a))
  have h₃ := hp b
  have h₄ := hp a
  have h₅ := hp (b-a)
  have h₆ := hp (n-b)
  field_simp

variable {I : Type*} [Fintype I]

theorem profile (k m n : ℕ) (a b : I → ℕ) (hm : m ≤ n)
    (hab : ∀ i, a i ≤ b i) (hma : ∀ i, a i ≤ m)
    (h : ∀ i, m-a i ≤ n-b i) :
    coeff k m a * coeff k (n-m) (fun i => b i-a i) / coeff k n b =
      (n.choose m : ℚ) ^ ((k : ℤ)^2-2*(k : ℤ)) *
        ∏ i, ( (b i).choose (a i) : ℚ) / ((n-b i).choose (m-a i) : ℚ) := by
  have hprod :
      (∏ i, factor m (a i)) * (∏ i, factor (n-m) (b i-a i)) / (∏ i, factor n (b i)) =
        ∏ i, ( (b i).choose (a i) : ℚ) / ((n-b i).choose (m-a i) : ℚ) := by
    rw [← prod_mul_distrib, ← prod_div_distrib]
    exact prod_congr rfl (fun i _ => edge (hab i) (hma i) (h i))
  have hfac :
      ((m.factorial : ℚ) ^ (2*(k : ℤ)-(k : ℤ)^2)) *
        ((↑(n-m).factorial : ℚ) ^ (2*(k : ℤ)-(k : ℤ)^2)) /
        ((n.factorial : ℚ) ^ (2*(k : ℤ)-(k : ℤ)^2)) =
        (n.choose m : ℚ) ^ ((k : ℤ)^2-2*(k : ℤ)) := by
    rw [choose_value hm, ← mul_zpow, ← div_zpow,
        show (k : ℤ)^2-2*(k : ℤ) = -(2*(k : ℤ)-(k : ℤ)^2) by ring,
        zpow_neg, ← inv_zpow, inv_div]
  rw [← hprod, ← hfac]
  unfold coeff
  ring

end CoverMass
