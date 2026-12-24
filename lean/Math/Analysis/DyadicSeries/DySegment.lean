module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Analysis.DyadicSeries.DyCut

/-!
# An upward recurrence for the correction

At the next scale the running value is multiplied by 1 - exp(-y).
The common factor Q at the upper endpoint accounts for all omitted
factors. This avoids computing a different product for each summand.
-/

@[expose] public section
noncomputable section
open Real Filter Finset Topology MeasureTheory
namespace MO94143.Dyadic.Correction

variable {x y : ℝ} {s k : ℕ}

def segment (u : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 =>
    let y := grow u n
    (1-exp (-y))*segment u n + moment 2 y/2 * B y

theorem grow_succ (x : ℝ) (k : ℕ) : grow x (k+1) = 2*grow x k := by
  rw [grow,grow,pow_succ',mul_assoc]

theorem tail_step (hx : 0 < x) :
    rightTail x = basis x + rightTail (2*x) := by
  have h (i : ℕ) : grow x (i+1) = grow (2*x) i := by
    rw [grow,grow,pow_succ,mul_assoc]
  rw [rightTail,((G_split hx).1).tsum_eq_zero_add]
  simp only [h,show grow x 0 = x by simp [grow],rightTail]

theorem segment_exact (hx : 0 < x) (k : ℕ) :
    G x = leftTail x + Q (grow x k)*segment x k + rightTail (grow x k) := by
  induction k with
  | zero =>
    simp only [segment,show grow x 0 = x by simp [grow],mul_zero,add_zero,leftTail,rightTail]
    exact (G_split hx).2.2.trans (add_comm _ _)
  | succ k ih =>
    rw [ih,tail_step (grow_pos hx k),Q_double (grow_pos hx k),grow_succ,segment]
    unfold basis
    ring

theorem segment_nonneg (hx : 0 < x) (k : ℕ) : 0 ≤ segment x k := by
  induction k with
  | zero => simp [segment]
  | succ k ih =>
    have h := grow_pos hx k
    rw [segment]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr
      (exp_le_one_iff.mpr (neg_nonpos.mpr h.le))) ih)
      (mul_nonneg (half_pos (moment_pos h 2)).le (zero_le_one.trans (B_bounds h.le).1))

theorem truncation (hx : 0 < x) (hl : x ≤ 1/10^12) (hu : 128 ≤ grow x k)
    (hb : segment x k ≤ 2) :
    |G x - segment x k| ≤ 3/10^12 := by
  obtain ⟨ha,ha'⟩ := low_tail hx (by linarith)
  obtain ⟨hc,hc'⟩ := high_tail hu
  have hg := sub_nonneg.mpr (Q_le_one (grow_pos hx k))
  have hp := segment_nonneg hx k
  have e := mul_le_mul (high_product hu) hb hp (by norm_num)
  rw [segment_exact hx k]
  exact abs_le.mpr ⟨by linarith only [e,ha,hc],by
    linarith only [ha',hc',hl,mul_nonneg hg hp]⟩

end MO94143.Dyadic.Correction
