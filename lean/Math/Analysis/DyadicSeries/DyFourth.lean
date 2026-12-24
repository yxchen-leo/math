module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Analysis.DyadicSeries.DyLeaf
public import Mathlib.Analysis.Calculus.IteratedDeriv.WithinZpow
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Uniform error pair for Lemma 5.1

The fourth derivative bound below is deliberately conservative. Both
bounds have explicit uniform slack, including at the two endpoints.
-/

@[expose] public section
noncomputable section
open Real Filter Finset Topology MeasureTheory
namespace MO94143.Dyadic.Correction

variable {x y : ℝ} {s k : ℕ}

theorem log_four (x : ℝ) :
    iteratedDeriv 4 log x = -6 / x^4 := by
  have h := iteratedDerivWithin_one_div 3 (isOpen_univ (X:=ℝ)) (Set.mem_univ x)
  change iteratedDeriv (3+1) log x = _
  rw [iteratedDeriv_succ',Real.deriv_log']
  norm_num [iteratedDerivWithin_univ,one_div,Nat.factorial,zpow_neg,div_eq_mul_inv] at h ⊢
  exact h

theorem log2_four (hx : 1 ≤ x) :
    |iteratedDeriv 4 (fun t => log t/log 2) x| ≤ 12 := by
  have hl : 1/2 ≤ log 2 := by linarith only [Real.log_two_gt_d9]
  have hp : 0 < x := zero_lt_one.trans_le hx
  have hz : 0 < log 2 := Real.log_pos one_lt_two
  rw [iteratedDeriv_div_const log,log_four,abs_div,abs_div,abs_neg,abs_of_pos
    (by norm_num : (0:ℝ) < 6),abs_of_pos (by positivity : 0 < x^4),abs_of_pos hz]
  calc
    _ ≤ (6:ℝ)/1/(1/2) := by gcongr;exact one_le_pow₀ hx
    _ = 12 := by norm_num

theorem core_smooth (n : ℕ) {r : ℕ} (x : ℝ) :
    ContDiffAt ℝ r (fun u => finiteCore u n) x := by
  exact ContDiffAt.sum (f:=qterm) (s:=range n) (fun i _ => qterm_smooth i x)

theorem core_four (hx : 1 ≤ x) :
    |iteratedDeriv 4 (fun u => finiteCore u 20) x| ≤ 7680 := by
  rw [show (fun u => finiteCore u 20) = fun u => ∑ i ∈ range 20, qterm i u by rfl,
    iteratedDeriv_fun_sum (f:=qterm) (fun i _ => qterm_smooth i x)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  exact (sum_le_sum (s:=range 20) (fun i _ => product_four hx i)).trans_eq
    (by norm_num)

theorem H_four (hx : 1 ≤ x) :
    |iteratedDeriv 4 H x| ≤ 7692 := by
  have hp : 0 < x := zero_lt_one.trans_le hx
  have hl : ContDiffAt ℝ 4 (fun t => log t/log 2) x :=
    (Real.contDiffAt_log.mpr hp.ne').div_const _
  have h₀ : ContDiffAt ℝ 4 (fun _ => (6:ℝ)) x := contDiffAt_const
  have hf := core_smooth 20 (r:=4) x
  unfold H
  rw [iteratedDeriv_fun_sub (hf.sub h₀) hl,iteratedDeriv_fun_sub hf h₀,
    iteratedDeriv_const,ite_eq_right (by decide : (4:ℕ) ≠ 0), sub_zero]
  exact (abs_sub _ _).trans ((add_le_add (core_four hx) (log2_four hx)).trans_eq
    (by norm_num))

theorem truncation_bounds :
    ∃ a b : ℝ, a < 1/10^24 ∧ b < 21000 ∧ ∀ x ∈ Set.Icc (1:ℝ) 2,
      |F x-H x| ≤ a ∧ |iteratedDeriv 4 H x| ≤ b := by
  refine ⟨3/10^25,7692,by norm_num,by norm_num,?_⟩
  intro x hx
  refine ⟨?_,H_four hx.1⟩
  have h := finite_tail hx.1 hx.2
  have hl := (loss_bounds (show 0 < 64*x by linarith [hx.1])).1
  have hu := loss_tiny hx.1 hx.2
  rw [F_doubled (zero_lt_one.trans_le hx.1),H]
  exact abs_le.mpr ⟨by linarith only [h.1,hu],by linarith only [h.2,hl]⟩
end MO94143.Dyadic.Correction
