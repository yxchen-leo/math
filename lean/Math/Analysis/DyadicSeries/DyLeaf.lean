module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Analysis.DyadicSeries.DyBell

/-!
# Product derivatives on the positive unit interval

Use the ordinary product rule at finite order. The empty product
is included so the estimate applies directly to the truncation.
-/

@[expose] public section
noncomputable section
open Real Filter Finset Topology MeasureTheory
namespace MO94143.Dyadic.Correction

variable {x y : ℝ} {s k : ℕ}

def leaf (z x : ℝ) := 1 - exp (-z*x)
def qterm (k : ℕ) (x : ℝ) := P (64*x) k

theorem leaf_bound (hx : 1 ≤ x) (hz : 0 < y) (r : ℕ) :
    |iteratedDeriv r (leaf y) x| ≤ scaleBound y r := by
  cases r with
  | zero =>
    simp only [iteratedDeriv_zero,leaf,scaleBound,ite_true]
    have h : exp (-y*x) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact sub_le_self _ (exp_pos _).le
  | succ r =>
    unfold leaf
    rw [iteratedDeriv_const_sub (f:=fun t => exp (-y*t)) (Nat.succ_pos r) 1,
      iteratedDeriv_neg,iteratedDeriv_exp_const_mul,abs_neg,abs_mul,abs_pow,abs_neg,
      abs_of_pos hz,abs_of_pos (exp_pos _)]
    change y^(r+1)*exp (-y*x) ≤ y^(r+1)*exp (-y)
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith)) (by positivity)

theorem qterm_succ (k : ℕ) :
    qterm (k+1) = qterm k * leaf (shrink 64 k) := by
  funext z
  simp only [qterm,P,Pi.mul_apply,leaf,shrink]
  rw [show -(64*z)/2^(k+1) = -(64 / 2^(k+1))*z by ring]

theorem qterm_smooth (k : ℕ) {r : ℕ} (x : ℝ) :
    ContDiffAt ℝ r (qterm k) x := by
  induction k with
  | zero => simpa only [show qterm 0 = fun _ => 1 by rfl] using
      (contDiffAt_const (c:=(1:ℝ)) (n:=r) (x:=x) (𝕜:=ℝ))
  | succ k h =>
    rw [qterm_succ]
    exact h.mul (by unfold leaf;fun_prop)

theorem qterm_bound (hx : 1 ≤ x) (k : ℕ) {r : ℕ} (hr : r ≤ 4) :
    |iteratedDeriv r (qterm k) x| ≤ bell (partialMoments k) r := by
  induction k generalizing r with
  | zero =>
    change |iteratedDeriv r (fun _ : ℝ => (1:ℝ)) x| ≤ _
    rw [iteratedDeriv_const]
    interval_cases r <;> norm_num [bell,partialMoments]
  | succ k ih =>
    rw [qterm_succ,iteratedDeriv_mul (qterm_smooth k x) (by unfold leaf; fun_prop)]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans (bell_step k hr))
    intro i hi
    have h := ih ((Nat.le_of_lt_succ (mem_range.mp hi)).trans hr)
    rw [abs_mul,abs_mul,Nat.abs_cast]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h (by positivity))
      (leaf_bound hx (shrink_pos (by norm_num) k) _) (abs_nonneg _)
      (mul_nonneg (by positivity) ((abs_nonneg _).trans h))

theorem product_four (hx : 1 ≤ x) (k : ℕ) :
    |iteratedDeriv 4 (qterm k) x| ≤ 384 :=
  (qterm_bound hx k le_rfl).trans (bell_four k)
end MO94143.Dyadic.Correction
