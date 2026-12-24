module

public import Math.LinearAlgebra.ConstantMargins.CrossLoss

/-!
# From a non-strict bound in twice the order to strictness

The input is needed only at a specific double cover. The separate
Lean 4.33.1 verification instantiates the input with the prior result
of yukiiqwq245. No external coefficient theorem is assumed by the
switch loss or the one-exceptional-row theorem.
-/

@[expose] public section
noncomputable section
namespace Margin.Cross
open Finset
set_option autoImplicit false

open Tilt
variable {k m n : ℕ}
variable {B : Fin k → Fin k → ℕ}


def Z (m n : ℕ) (B : Table k) : ℚ := W m n B / reference k m n

def baseline (k m n : ℕ) :=
  (n.choose m : ℚ) ^ (2*(k:ℤ)-(k:ℤ)^2)

theorem ref_pos (hm : m ≤ n) (k : ℕ) : 0 < reference k m n :=
  pow_pos (Nat.cast_pos.mpr (Nat.choose_pos hm)) _

theorem ref_double (m n k : ℕ) :
    reference (2*k) m n = reference k m n ^ 2 := by
  rw [reference,reference,← pow_mul]
  ring_nf

theorem ratio_total (hm : m ≤ n) (B : Table k) :
    Z m n B = total m n B / baseline k m n := by
  have hp : 0 < (n.choose m:ℚ)^(k*k) := pow_pos (Nat.cast_pos.mpr (Nat.choose_pos hm)) _
  rw [Z,ref_value hm,W_eq,mul_div_mul_left _ _ hp.ne',baseline]

theorem Z_perm (hm : m ≤ n) (p : Equiv.Perm (Fin k)) : Z m n (scaled p n) = 1 := by
  rw [Z,W_perm hm,div_self (ref_pos hm k).ne']

theorem normalized_gap (hm : 0 < m) (hn : m < n) (hb : hasMargins n B)
    (e : Cell k) (hp : 0 < B e.1 e.2) (hu : B e.1 e.2 < n) :
    Z m n (lift e B) + 2 / reference k m n ≤ Z m n B ^ 2 := by
  have h := ref_pos hn.le k
  rw [Z,Z,ref_double,div_pow]
  have hh := div_le_div_of_nonneg_right (switch_gap hm hn hb e hp hu)
    (sq_nonneg (reference k m n))
  rw [add_div,show 2*reference k m n / reference k m n ^ 2 = 2 / reference k m n by
    field_simp] at hh
  exact hh

theorem strict_at_cell (hm : 0 < m) (hn : m < n) (hb : hasMargins n B)
    (e : Cell k) (hp : 0 < B e.1 e.2) (hu : B e.1 e.2 < n)
    (h : baseline (2*k) m n ≤ total m n (lift e B)) :
    baseline k m n < total m n B ∧
      1 + 2 / reference k m n ≤ Z m n B ^ 2 := by
  have h₀ : 0 < (n.choose m : ℚ) := Nat.cast_pos.mpr (Nat.choose_pos hn.le)
  have h₁ : 1 ≤ Z m n (lift e B) := by
    rw [ratio_total hn.le,baseline,le_div_iff₀ (zpow_pos h₀ _),one_mul]
    exact h
  have h₂ := (add_le_add_left h₁ (2 / reference k m n)).trans
    (normalized_gap hm hn hb e hp hu)
  refine ⟨?_,h₂⟩
  have h₃ : 1 < Z m n B ^ 2 :=
    lt_of_lt_of_le (lt_add_of_pos_right _ (div_pos (by norm_num) (ref_pos hn.le k))) h₂
  have h₄ : 1 < Z m n B := by
    by_contra! hu'
    have hn' : 0 ≤ Z m n B := div_nonneg (W_nonneg hn.le hb) (ref_pos hn.le k).le
    exact (not_lt.mpr (pow_le_one₀ hn' hu')) h₃
  rw [ratio_total hn.le,baseline,lt_div_iff₀ (zpow_pos h₀ _),one_mul] at h₄
  exact h₄

end Margin.Cross
