module

public import Math.LinearAlgebra.ConstantMargins.TiltPeak

/-!
# A supporting plane for the log binomial array

For m,r positive, the plane touches precisely at (0,0) and (m,r).
Only the first input x is confined to a strip. There is no restriction
on the number y of remaining slots.
-/

@[expose] public section
noncomputable section
namespace Margin.Tilt
open Finset Real
set_option autoImplicit false

variable {m n r x y : ℕ} {q : ℝ}


def slack (m r x y : ℕ) :=
  (x:ℝ)*(value (tilt m r) m r / m) - value (tilt m r) x y

theorem strict_middle (hx : 0 < x) (hxm : x < m) (hr : 0 < r) (y : ℕ) :
    0 < slack m r x y := by
  let L := y+r
  have hm := hx.trans hxm
  have hu : y ≤ L*x := (show y ≤ L by unfold L;omega).trans (Nat.le_mul_of_pos_right _ hx)
  have hv : r ≤ L*m := (show r ≤ L by unfold L;omega).trans (Nat.le_mul_of_pos_right _ hm)
  have hL : 0 < L := by unfold L;omega
  have h₁ := (value_le (tilt_pos m r) hx y).trans (window_mono (tilt m r) x hu)
  have h₂ := strong_average hxm hx hr hL
  rw [average,average,saturate hm hv] at h₂
  exact sub_pos.mpr (h₁.trans_lt ((div_lt_iff₀' (Nat.cast_pos.mpr hx)).mp h₂))

theorem strict_boundary (hm : 0 < m) (hne : y ≠ r) : 0 < slack m r m y := by
  rw [slack,mul_div_cancel₀ _ (Nat.cast_pos.mpr hm : (0:ℝ)<m).ne']
  exact sub_pos.mpr (unique_mode hm hne)

theorem strict_zero (hm : 0 < m) (r : ℕ) (hy : 0 < y) :
    0 < slack m r 0 y := by
  have hh := mul_neg_of_pos_of_neg (show 0 < (y:ℝ) by positivity)
    (Real.log_neg (tilt_pos _ _) (tilt_lt hm r))
  simpa [slack,value] using hh

theorem slack_strict (hm : 0 < m) (hr : 0 < r) (hx : x ≤ m)
    (h₀ : ¬(x = 0 ∧ y = 0)) (h₁ : ¬(x = m ∧ y = r)) : 0 < slack m r x y := by
  rcases eq_or_lt_of_le (Nat.zero_le x) with h|h
  · subst x
    exact strict_zero hm _ (by omega)
  rcases eq_or_lt_of_le hx with e|e
  · subst x
    exact strict_boundary hm (by omega)
  exact strict_middle h e hr y

theorem slack_plane (hm : 0 < m) (hr : 0 < r) (hx : x ≤ m) (y : ℕ) :
    0 ≤ slack m r x y ∧ (slack m r x y = 0 ↔ x = 0 ∧ y = 0 ∨ x = m ∧ y = r) := by
  by_cases h : x = 0 ∧ y = 0 ∨ x = m ∧ y = r
  · have he : slack m r x y = 0 := by
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · simp [slack,value]
      · rw [slack,mul_div_cancel₀ _ (Nat.cast_pos.mpr hm : (0:ℝ)<x).ne',sub_self]
    exact ⟨he.ge,iff_of_true he h⟩
  · have hs := slack_strict hm hr hx (fun e => h (.inl e)) (fun e => h (.inr e))
    exact ⟨hs.le,iff_of_false hs.ne' h⟩

end Margin.Tilt
