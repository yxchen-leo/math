module

public import Math.LinearAlgebra.ConstantMargins.TiltBlock

/-!
# From binomial coefficients to right sums

The finite number L of whole unit intervals can be chosen freely,
as long as it covers the partial sum in question. No infinite limit
is used in this comparison.
-/

@[expose] public section
noncomputable section
namespace Margin.Tilt
open Finset Real
set_option autoImplicit false

variable {m n r x y : ℕ} {q : ℝ}


def value (q : ℝ) (x y : ℕ) : ℝ := log ((x+y).choose x) + y*log q

def window (q : ℝ) (x y : ℕ) := ∑ j ∈ range y, clipped q (((j:ℝ)+1)/x)

def average (q : ℝ) (x L : ℕ) := window q x (L*x)/x

theorem choose_ratio (x y : ℕ) :
    (((x+(y+1)).choose x : ℕ) : ℝ) =
      (x+y).choose x * (((x:ℝ)+(y+1))/(y+1)) := by
  have h : (x+y).choose x*(x+y+1) = (x+y+1).choose x*(y+1) := by
    simpa only [show x+y+1-x = y+1 by omega] using Nat.choose_mul_succ_eq (x+y) x
  rw [← mul_div_assoc,eq_div_iff (by positivity),← Nat.add_assoc,← add_assoc]
  exact_mod_cast h.symm

theorem step (hq : 0 < q) (hx : 0 < x) (y : ℕ) :
    value q x (y+1) = value q x y + raw q (((y:ℝ)+1)/x) := by
  have h : 0 < (((x+y).choose x : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have he := kernel_at hq hx (Nat.succ_pos y)
  rw [Nat.cast_succ] at he
  rw [value,value,choose_ratio,Nat.cast_succ,he,mul_div_assoc q,Real.log_mul h.ne'
    (by positivity),Real.log_mul hq.ne' (by positivity)]
  ring

theorem value_eq (hq : 0 < q) (hx : 0 < x) (y : ℕ) :
    value q x y = ∑ j ∈ range y, raw q (((j:ℝ)+1)/x) := by
  induction y with
  | zero => simp [value]
  | succ y ih => rw [step hq hx,ih,sum_range_succ]

theorem window_mono (q : ℝ) (x : ℕ) : Monotone (window q x) :=
  fun _ _ hu => sum_le_sum_of_subset_of_nonneg (range_mono hu)
    (fun _ _ _ => le_max_left _ _)

theorem value_le (hq : 0 < q) (hx : 0 < x) (y : ℕ) :
    value q x y ≤ window q x y := by
  rw [value_eq hq hx]
  exact sum_le_sum (fun _ _ => le_max_right _ _)

theorem window_blocks (q : ℝ) (hx : 0 < x) (L : ℕ) :
    window q x (L*x) = ∑ a ∈ range L, block q a x := by
  induction L with
  | zero => simp [window]
  | succ L ih =>
    rw [Nat.succ_mul,window,sum_range_add,sum_range_succ,← ih]
    apply congrArg (_ + ·)
    refine sum_congr rfl ?_
    intro j _
    apply congrArg (clipped q)
    unfold node
    push_cast
    have hp : 0 < (x:ℝ) := Nat.cast_pos.mpr hx
    field_simp
    ring

theorem average_order (q : ℝ) (L : ℕ) (hx : 0 < x) :
    average q x L ≤ average q (x+1) L := by
  rw [average,average,window_blocks q hx,window_blocks q (Nat.succ_pos x),
    div_le_div_iff₀ (by positivity) (by positivity),Nat.cast_succ,
    mul_comm _ ((x:ℝ)+1),mul_comm _ (x:ℝ),mul_sum,mul_sum]
  exact sum_le_sum (fun a _ => block_order q a hx)

theorem average_strict {L : ℕ} (hL : 0 < L) (hx : 0 < x)
    (hq : 0 < raw q (1/((x:ℝ)+1))) :
    average q x L < average q (x+1) L := by
  rw [average,average,window_blocks q hx,window_blocks q (Nat.succ_pos x),
    div_lt_div_iff₀ (by positivity) (by positivity),Nat.cast_succ,
    mul_comm _ ((x:ℝ)+1),mul_comm _ (x:ℝ),mul_sum,mul_sum]
  exact sum_lt_sum (fun a _ => block_order q a hx) ⟨0,mem_range.mpr hL,first_strict hx hq⟩

theorem average_mono (q : ℝ) (L : ℕ) (hx : 0 < x) (hm : x ≤ m) :
    average q x L ≤ average q m L := by
  induction m,hm using Nat.le_induction with
  | base => exact le_rfl
  | succ i hi ih => exact ih.trans (average_order q L (hx.trans_le hi))

end Margin.Tilt
