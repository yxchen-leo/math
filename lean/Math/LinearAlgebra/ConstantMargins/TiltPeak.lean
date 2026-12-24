module

public import Math.LinearAlgebra.ConstantMargins.TiltWindow

/-!
# The unique maximizing complement

Take q = (2r+1)/(2m+2r+1). In a row of the binomial array with
lower index m, the tilted log increments are positive up to r and
negative after r. This choice avoids a tie at the mode.
-/

@[expose] public section
noncomputable section
namespace Margin.Tilt
open Finset Real
set_option autoImplicit false

variable {m n r x y : ℕ} {q : ℝ}


def tilt (m r : ℕ) : ℝ := (2*(r:ℝ)+1)/(2*m+2*r+1)

theorem tilt_pos (m r : ℕ) : 0 < tilt m r := by unfold tilt; positivity

theorem tilt_lt (hm : 0 < m) (r : ℕ) : tilt m r < 1 := by
  have h : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  rw [tilt,div_lt_one (by positivity)]
  linarith

theorem before (hm : 0 < m) {i : ℕ} (hi : 0 < i) (hir : i ≤ r) :
    0 < raw (tilt m r) (i/m) := by
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have h : (i:ℝ) ≤ r := Nat.cast_le.mpr hir
  rw [kernel_at (tilt_pos _ _) hm hi]
  apply log_pos
  rw [tilt]
  field_simp
  linarith only [hp,mul_le_mul_of_nonneg_left h hp.le]

theorem after (hm : 0 < m) {i : ℕ} (hi : r < i) :
    raw (tilt m r) (i/m) < 0 := by
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have h : (r:ℝ)+1 ≤ i := by exact_mod_cast hi
  have hi' : 0 < i := by omega
  rw [kernel_at (tilt_pos _ _) hm hi']
  apply log_neg (by have := tilt_pos m r;positivity)
  rw [tilt]
  field_simp
  linarith only [hp,mul_le_mul_of_nonneg_left h hp.le]

theorem at_mode (hm : 0 < m) (r : ℕ) :
    window (tilt m r) m r = value (tilt m r) m r := by
  rw [value_eq (tilt_pos _ _) hm]
  refine sum_congr rfl ?_
  intro j hj
  have h := before hm (Nat.succ_pos j) (show j+1 ≤ r from mem_range.mp hj)
  rw [Nat.cast_succ] at h
  exact max_eq_right h.le

theorem saturate (hm : 0 < m) (hr : r ≤ y) :
    window (tilt m r) m y = value (tilt m r) m r := by
  rw [← at_mode hm]
  symm
  refine sum_subset (range_mono hr) ?_
  intro j hj he
  have ht := after hm (show r < j+1 from Nat.lt_succ_of_le
    (le_of_not_gt (fun hl => he (mem_range.mpr hl))))
  rw [Nat.cast_succ] at ht
  exact max_eq_left ht.le

theorem unique_mode (hm : 0 < m) (hne : y ≠ r) :
    value (tilt m r) m y < value (tilt m r) m r := by
  have up (j : ℕ) (hj : j < r) :
      value (tilt m r) m j < value (tilt m r) m (j+1) := by
    have h := before hm (Nat.succ_pos j) (show j+1 ≤ r from hj)
    rw [Nat.cast_succ] at h
    rw [step (tilt_pos _ _) hm]
    exact lt_add_of_pos_right _ h
  have down (j : ℕ) (hj : r ≤ j) :
      value (tilt m r) m (j+1) < value (tilt m r) m j := by
    have h := after hm (Nat.lt_succ_of_le hj)
    rw [Nat.cast_succ] at h
    rw [step (tilt_pos _ _) hm]
    exact add_lt_of_neg_right _ h
  rcases lt_or_gt_of_ne hne with h|h
  · have he (i : ℕ) (hi : y < i) (hir : i ≤ r) :
        value (tilt m r) m y < value (tilt m r) m i := by
      induction i,hi using Nat.le_induction with
      | base => exact up y h
      | succ t ht ih => exact (ih (by omega)).trans (up t hir)
    exact he r h le_rfl
  · induction y,h using Nat.le_induction with
    | base => exact down r le_rfl
    | succ t ht ih => exact (down t (by omega)).trans (ih (by omega))

theorem strong_average (hm : x < m) (hx : 0 < x) (hr : 0 < r)
    {L : ℕ} (hL : 0 < L) :
    average (tilt m r) x L < average (tilt m r) m L := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  have he := before (Nat.succ_pos t) (show 0 < 1 by omega) hr
  rw [Nat.cast_one,Nat.cast_succ] at he
  exact (average_mono _ _ hx (show x ≤ t by omega)).trans_lt
    (average_strict hL (show 0 < t by omega) he)

end Margin.Tilt
