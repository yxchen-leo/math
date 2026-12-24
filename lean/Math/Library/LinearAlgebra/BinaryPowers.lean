module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Ring

/-!
# Powers of binary linear forms

Each row of the coefficient matrix is one power in decreasing degree
of the second variable. The determinant test includes points at infinity
and also records the binomial obstruction in positive characteristic.
-/

@[expose] public section

namespace BinaryPowers

open Matrix

variable {K : Type*} {n : ℕ}

section Ring

variable [CommRing K]

/-- Coefficients of the powers of the linear forms with rows `(a i, b i)`. -/
def coeffMatrix (a b : Fin (n + 1) → K) : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  projVandermonde a b * diagonal (fun j => (n.choose j.val : K))

theorem coeffMatrix_apply (a b : Fin (n + 1) → K) (i j : Fin (n + 1)) :
    coeffMatrix a b i j = a i ^ j.val * b i ^ (n - j.val) * (n.choose j.val : K) := by
  rw [coeffMatrix, Matrix.mul_diagonal, projVandermonde_apply, Fin.val_rev, Nat.succ_sub_succ_eq_sub]

/-- The determinant factors as a product of brackets and binomial coefficients. -/
theorem det_coeffMatrix (a b : Fin (n + 1) → K) :
    (coeffMatrix a b).det =
      (∏ i, ∏ j ∈ Finset.Ioi i, (a j * b i - a i * b j)) *
      ∏ j : Fin (n + 1), (n.choose j.val : K) := by
  rw [coeffMatrix, det_mul, det_projVandermonde, det_diagonal]

/-- Evaluating a row combination is the same as combining the powers. -/
theorem eval_vecMul (a b u : Fin (n + 1) → K) (x y : K) :
    (∑ j : Fin (n + 1), (u ᵥ* coeffMatrix a b) j * x ^ j.val * y ^ (n - j.val)) =
      ∑ i, u i * (a i * x + b i * y) ^ n := by
  simp only [vecMul_apply, dotProduct, Matrix.col, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [add_pow, Finset.sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeffMatrix_apply, mul_pow, mul_pow]
  ring

end Ring

section Field

variable [Field K]

/-- Exact criterion for unique expansion of all coefficient vectors, in any characteristic. -/
theorem bijective_iff (a b : Fin (n + 1) → K) :
    Function.Bijective (fun u => u ᵥ* coeffMatrix a b) ↔
    (∀ i j : Fin (n + 1), i < j → a j * b i ≠ a i * b j) ∧
      ∀ j : Fin (n + 1), (n.choose j.val : K) ≠ 0 := by
  rw [Function.Bijective, vecMul_injective_iff_isUnit, vecMul_surjective_iff_isUnit,
    and_self, isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_coeffMatrix, mul_ne_zero_iff]
  simp only [Finset.prod_ne_zero_iff, Finset.mem_univ, Finset.mem_Ioi,
    sub_ne_zero, forall_const]

/-- In characteristic zero, distinct projective directions give a basis of binary forms. -/
theorem existsUnique [CharZero K] (a b : Fin (n + 1) → K)
    (h : ∀ i j : Fin (n + 1), i < j → a j * b i ≠ a i * b j)
    (c : Fin (n + 1) → K) :
    ∃! u, u ᵥ* coeffMatrix a b = c := by
  have hb : Function.Bijective (fun u => u ᵥ* coeffMatrix a b) := by
    refine (bijective_iff a b).2 ⟨h, fun j => ?_⟩
    exact Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_of_lt_succ j.isLt)).ne'
  obtain ⟨u, hu⟩ := hb.surjective c
  exact ⟨u, hu, fun v hv => hb.injective (hv.trans hu.symm)⟩

/-- Express a homogeneous binary polynomial as a sum of powers from the chosen directions. -/
theorem expand [CharZero K] (a b : Fin (n + 1) → K)
    (h : ∀ i j : Fin (n + 1), i < j → a j * b i ≠ a i * b j)
    (c : Fin (n + 1) → K) :
    ∃ u : Fin (n + 1) → K, ∀ x y : K,
      (∑ j : Fin (n + 1), c j * x ^ j.val * y ^ (n - j.val)) =
        ∑ i, u i * (a i * x + b i * y) ^ n := by
  obtain ⟨u, hu, _⟩ := existsUnique a b h c
  exact ⟨u, fun x y => hu ▸ eval_vecMul a b u x y⟩

end Field

end BinaryPowers
