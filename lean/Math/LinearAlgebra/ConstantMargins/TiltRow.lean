module

public import Math.LinearAlgebra.ConstantMargins.TiltCount

/-!
# Sharp comparison for the contribution of one row

The product of the local masses in a row dominates the number of its
possible layer choices times C. The comparison is strict for every
split when at least one entry lies strictly between zero and n.
-/

@[expose] public section
noncomputable section
namespace Margin.Tilt
open Finset Real
set_option autoImplicit false

open Cross
variable {k m n : ℕ} {B : Table k} {A : Box k m}


def row (n : ℕ) (B : Table k) (A : Box k m) (i : Fin k) : ℚ :=
  ∏ j, localMass m n (B i j) (A i j).val

def denom (n : ℕ) (B : Table k) (A : Box k m) (i : Fin k) : ℕ :=
  ∏ j, (n-B i j).choose (m-(A i j).val)

def pureRow (n : ℕ) (B : Table k) (i : Fin k) : Prop :=
  ∀ j, B i j = 0 ∨ B i j = n

theorem row_pos (hm : m ≤ n) (hb : hasMargins n B) (ha : A ∈ lowerMatrices m B)
    (i : Fin k) : 0 < row n B A i :=
  prod_pos fun j _ => mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hm))
    (div_pos (Nat.cast_pos.mpr (Nat.choose_pos (((legal_iff _).mp ha).2 i j)))
      (Nat.cast_pos.mpr (positiveDenom hm hb ha i j)))

theorem cancel_row (hm : m ≤ n) (hb : hasMargins n B) (ha : A ∈ lowerMatrices m B)
    (i : Fin k) :
    row n B A i * denom n B A i =
      (n.choose m : ℚ) ^ (k-1) * ((n.choose m : ℚ) * choices B A i) := by
  have h (j : Fin k) :
      localMass m n (B i j) (A i j).val * ((n-B i j).choose (m-(A i j).val) : ℚ) =
        (n.choose m : ℚ) * (B i j).choose (A i j).val := by
    rw [localMass,mul_assoc,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr
      (positiveDenom hm hb ha i j).ne')]
  rw [row,denom,Nat.cast_prod,← prod_mul_distrib]
  simp only [h,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
    choices,Nat.cast_prod]
  rw [← mul_assoc,← pow_succ,Nat.sub_add_cancel i.pos]

theorem row_comparison (hm : 0 < m) (hn : m < n) (hb : hasMargins n B)
    (ha : A ∈ lowerMatrices m B) (i : Fin k) :
    (n.choose m : ℚ) * choices B A i ≤ row n B A i ∧
    ((n.choose m : ℚ) * choices B A i = row n B A i ↔ pureRow n B i) := by
  have hp := row_pos hn.le hb ha i
  have hc : 0 < (n.choose m : ℚ) ^ (k-1) := pow_pos (Nat.cast_pos.mpr (Nat.choose_pos hn.le)) _
  have ht := complement_product hm hn hb ha i
  have h : (denom n B A i:ℚ) ≤ (n.choose m : ℚ) ^ (k-1) := by
    unfold denom;exact_mod_cast ht.1
  have e : (denom n B A i:ℚ) = (n.choose m : ℚ) ^ (k-1) ↔ pureRow n B i := by
    rw [← Nat.cast_pow,Nat.cast_inj]
    exact ht.2
  constructor
  · apply le_of_mul_le_mul_left _ hc
    rw [← cancel_row hn.le hb ha,mul_comm _ (row n B A i)]
    exact mul_le_mul_of_nonneg_left h hp.le
  · rw [← mul_right_inj' hc.ne',← cancel_row hn.le hb ha,mul_comm _ (row n B A i),
      mul_right_inj' hp.ne']
    exact e

end Margin.Tilt
