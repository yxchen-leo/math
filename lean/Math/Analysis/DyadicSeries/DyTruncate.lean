module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Analysis.DyadicSeries.DyProfile
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The nineteen-product truncation in Lemma 5.1

At t = 64x the first k factors of P(t,k) have exponents 5 down to
6-k. For k = 1,...,19 these are precisely the nineteen products in H.
The tail after the empty product and those nineteen terms is the
twentieth product times B at the remaining scale.
-/

@[expose] public section
noncomputable section
open Real Filter Finset Topology MeasureTheory
namespace MO94143.Dyadic.Correction

variable {x y : ℝ} {s k : ℕ}

theorem H_terms (x : ℝ) :
    H x = (∑ i ∈ range 19, P (64*x) (i+1)) - 5 - log x/log 2 := by
  rw [H,finiteCore,show 20=19+1 by decide,sum_range_succ',P]
  ring

theorem B_prefix (hx : 0 < x) (n : ℕ) :
    B x = (∑ i ∈ range n, P x i) + P x n * B (x/2^n) := by
  induction n with
  | zero => simp [P]
  | succ n ih =>
    have h : x/2^n = 2*(x/2^(n+1)) := by rw [pow_succ];ring
    rw [ih,sum_range_succ,h,doubling (by positivity),P,neg_div]
    ring

theorem P_step_bound (hx : 0 < x) (n : ℕ) :
    P x (n+1) ≤ P x n * (x/2^(n+1)) := by
  rw [P,neg_div]
  exact mul_le_mul_of_nonneg_left (by linarith only [Real.add_one_le_exp (-(x/2^(n+1)))])
    (P_unit hx.le _).1

theorem shifted_bound (hx : 0 < x) (hu : x ≤ 128) (n : ℕ) :
    P x (7+n) ≤ (2:ℝ)⁻¹^(∑ i ∈ range n, (i+1)) := by
  induction n with
  | zero => simpa using (P_unit hx.le 7).2
  | succ n ih =>
    rw [← Nat.add_assoc, sum_range_succ, pow_add]
    have he : x/2^(7+n+1) ≤ (2:ℝ)⁻¹^(n+1) := by
      rw [Nat.add_assoc,pow_add,inv_pow]
      field_simp
      linarith only [hu]
    exact (P_step_bound hx _).trans (mul_le_mul ih he (by positivity) (by positivity))

theorem finite_tail (hx : 1 ≤ x) (hu : x ≤ 2) :
    0 ≤ B (64*x)-finiteCore x 20 ∧ B (64*x)-finiteCore x 20 ≤ 2/2^91 := by
  have hp : 0 < 64*x := by linarith
  have h : P (64*x) 20 ≤ (2:ℝ)⁻¹^91 := by
    simpa only [show (∑ i ∈ range 13, (i+1)) = 91 by decide] using
      shifted_bound hp (by linarith) 13
  obtain ⟨hb,hb'⟩ := B_bounds (show 0 ≤ 64*x/2^20 by positivity)
  have he : B (64*x)-finiteCore x 20 = P (64*x) 20 * B (64*x/2^20) := by
    rw [B_prefix hp 20,finiteCore,add_sub_cancel_left]
  rw [he]
  refine ⟨mul_nonneg (P_unit hp.le 20).1 (zero_le_one.trans hb),?_⟩
  exact (mul_le_mul h (show B (64*x/2^20) ≤ 2 by linarith) (zero_le_one.trans hb)
    (by positivity)).trans_eq (by norm_num)

end MO94143.Dyadic.Correction
