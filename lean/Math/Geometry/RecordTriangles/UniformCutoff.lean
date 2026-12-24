module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr

/-!
# A uniform cutoff for the two counting errors

Let r² = max(5000000,x) / 5000000. A linear upper bound for the
logarithm in r gives one estimate covering both sides of the cutoff.
-/

@[expose] public section
namespace LatticeTriangles
open Real

set_option autoImplicit false

noncomputable def discrepancy (x : ℝ) : ℝ :=
  ((9:ℕ):ℝ) * (((2:ℕ):ℝ)*x)^(1 / ((3:ℕ):ℝ)) * x * (((7:ℕ):ℝ)+((3:ℕ):ℝ)*log x)

private theorem scale (x : ℝ) :
    ∃ r : ℝ, 1 ≤ r ∧ max 5000000 x = 5000000 * r^2 := by
  let y := max 5000000 x / 5000000
  have h : 1 ≤ y := (one_le_div (by norm_num : (0:ℝ) < 5000000)).mpr (le_max_left _ _)
  have hr : (√y)^2 = y := sq_sqrt (zero_le_one.trans h)
  exact ⟨√y,by nlinarith [sqrt_nonneg y],by rw [hr]; unfold y; ring⟩

private theorem log_scale {x r : ℝ} (hx : 1 ≤ x) (hr : 1 ≤ r)
    (h : x ≤ 5000000 * r^2) : log x ≤ 16*r ∧ log (2*x) ≤ 17*r := by
  have hp : 0 < x := by linarith
  have hr' : 0 < r := by linarith
  have hlog : log 5000000 < 16 := by
    have h₁ := log_le_log (by norm_num : (0:ℝ) < 5000000)
      (by norm_num : (5000000:ℝ) ≤ 2^23)
    rw [log_pow] at h₁
    norm_num at h₁
    linarith only [h₁,log_two_lt_d9]
  have hi := log_le_log hp h
  rw [log_mul (by norm_num) (by positivity),log_pow] at hi
  norm_num at hi
  rw [log_mul (by norm_num) hp.ne']
  constructor <;> linarith only [hr,hi,hlog,log_le_sub_one_of_pos hr',log_two_lt_d9]

private theorem root_scale {x r : ℝ} (hx : 1 ≤ x) (hr : 1 ≤ r)
    (h : x ≤ 5000000 * r^2) : (2*x)^(1/3:ℝ) ≤ 216*r := by
  have hr' : 0 < r := by linarith
  have hp : 0 ≤ 2*x := by linarith
  apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
  have h₀ : ((2*x)^(1/3:ℝ))^3 = 2*x := by
    rw [← Real.rpow_mul_natCast hp]
    norm_num
  rw [h₀]
  nlinarith only [h,mul_le_mul_of_nonneg_right hr (sq_nonneg r),sq_nonneg r]

theorem uniform_errors {x : ℝ} (hx : 1 ≤ x) :
    discrepancy x ≤ 106920/5000000 * (max 5000000 x)^2 ∧
    2*x*(1+log (2*x)) ≤ 36/5000000 * (max 5000000 x)^2 := by
  obtain ⟨r,hr,he⟩ := scale x
  have hp : 0 < x := by linarith
  have hr' : 0 < r := by linarith
  have hb : x ≤ 5000000*r^2 := (le_max_right _ _).trans_eq he
  obtain ⟨hl,hl'⟩ := log_scale hx hr hb
  have hu := root_scale hx hr hb
  have h₁ : 7+3*log x ≤ 55*r := by linarith
  have h₂ : 1+log (2*x) ≤ 18*r^2 := by nlinarith
  have h₃ := log_nonneg hx
  have h₄ := log_nonneg (by linarith : 1 ≤ 2*x)
  rw [he,discrepancy]
  simp only [Nat.cast_ofNat]
  constructor
  · calc
      _ ≤ 9*(216*r)*(5000000*r^2)*(55*r) := by gcongr
      _ = _ := by ring
  · calc
      _ ≤ 2*(5000000*r^2)*(18*r^2) := by gcongr
      _ = _ := by ring

theorem error_cutoff {x : ℝ} (hx : 1 ≤ x) :
    discrepancy x + 2*x*(1+log (2*x)) ≤ (max 5000000 x)^2 / 40 ∧
    2*discrepancy x + 2*x*(1+log (2*x)) < 43/1000 * (max 5000000 x)^2 := by
  obtain ⟨h₁,h₂⟩ := uniform_errors hx
  have h : 0 < max 5000000 x := lt_max_of_lt_left (by norm_num)
  constructor <;> linarith only [h₁,h₂,sq_pos_of_pos h]

end LatticeTriangles
