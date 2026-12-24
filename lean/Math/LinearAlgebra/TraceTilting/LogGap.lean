module

public import Mathlib

/-!
# A quantitative comparison of the logarithmic and geometric means

The first two positive terms of the hyperbolic sine series suffice.
The parameter M is an upper bound for the two eigenvalues.
-/

@[expose] public section
namespace TraceGap
open Real

lemma lower_sinh {u : ℝ} (hu : 0 ≤ u) : u + u ^ 3 / 6 ≤ sinh u := by
  have h := (Real.hasSum_sinh u).summable.sum_le_tsum (Finset.range 2)
    (fun _ _ => by positivity)
  rw [(Real.hasSum_sinh u).tsum_eq] at h
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  exact h

lemma sinh_half_log {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    2 * sinh ((log a - log b) / 2) = (a - b) / √(a*b) := by
  have hx := Real.sqrt_pos_of_pos ha
  have hy := Real.sqrt_pos_of_pos hb
  rw [show (log a - log b) / 2 = log (√a) - log (√b) by
        rw [Real.log_sqrt ha.le, Real.log_sqrt hb.le]; ring,
      Real.sinh_eq, neg_sub, Real.exp_sub, Real.exp_sub, Real.exp_log hx, Real.exp_log hy,
      Real.sqrt_mul ha.le]
  field_simp
  nlinarith only [Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]

/-- A strict lower bound on the off-diagonal deficit in terms of spectral separation. -/
theorem log_gap {a b M : ℝ} (hb : 0 < b) (hba : b < a) (haM : a ≤ M) :
    (a - b)^2 / (24 * M^3) < 1 / √(a*b) - (log a - log b)/(a-b) := by
  have ha := hb.trans hba
  have hm := ha.trans_le haM
  have hab := sub_pos.mpr hba
  let t := (log a - log b)/2
  have hu : (a-b)/(2*M) < t := by
    have hx := Real.log_lt_sub_one_of_pos (div_pos hb ha) (ne_of_lt ((div_lt_one ha).mpr hba))
    rw [Real.log_div hb.ne' ha.ne'] at hx
    calc
      (a-b)/(2*M) ≤ (a-b)/(2*a) :=
        div_le_div_of_nonneg_left hab.le (by positivity) (by gcongr)
      _ = (1-b/a)/2 := by field_simp
      _ < t := by unfold t; linarith
  have hu0 : 0 ≤ (a-b)/(2*M) := by positivity
  have hv := pow_lt_pow_left₀ hu hu0 (by decide : (3 : ℕ) ≠ 0)
  have hw := lower_sinh (hu0.trans hu.le)
  have hz : (a-b)^3 / (24*M^3) < 2*sinh t - (log a-log b) := by
    rw [show (a-b)^3 / (24*M^3) = ((a-b)/(2*M))^3 / 3 by field_simp; ring]
    linarith only [hw, hv, show log a - log b = 2*t by unfold t; ring]
  rw [show 2*sinh t = (a-b) / √(a*b) from sinh_half_log ha hb] at hz
  apply (mul_lt_mul_iff_left₀ hab).mp
  rw [sub_mul, div_mul_cancel₀ _ hab.ne']
  convert hz using 1 <;> ring

end TraceGap
