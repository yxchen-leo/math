module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Analysis.DyadicSeries.DyMoment
public import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
public import Mathlib.Tactic.FunProp

/-!
# The product Q

Local uniform convergence is proved on each compact positive interval.
The geometric bound for omitted factors also controls the replacement
of a finite prefix by the infinite product.
-/

@[expose] public section
noncomputable section
open Real Filter Finset Topology MeasureTheory
namespace MO94143.Dyadic.Correction

variable {x y : ℝ} {s k : ℕ}

theorem dyadic_exp_bound (hx : 0 < x) (n : ℕ) :
    exp (-grow x n) ≤ exp (-x) * exp (-x)^n := by
  have h : (n:ℝ)+1 ≤ (2:ℝ)^n := by exact_mod_cast (show n+1 ≤ 2^n from Nat.lt_two_pow_self)
  rw [← Real.exp_nat_mul,← Real.exp_add]
  refine exp_le_exp.mpr ?_
  unfold grow
  linarith only [mul_le_mul_of_nonneg_right h hx.le]

theorem dyadic_exp (hx : 0 < x) :
    Summable (fun n => exp (-grow x n)) ∧ (∑' n, exp (-grow x n)) ≤ 1/x := by
  have h1 : exp (-x) < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos hx)
  have hg := (summable_geometric_of_lt_one (exp_pos _).le h1).mul_left (exp (-x))
  have ht := Summable.of_nonneg_of_le (fun i => (exp_pos (-grow x i)).le)
    (dyadic_exp_bound hx) hg
  refine ⟨ht,(ht.tsum_le_tsum (dyadic_exp_bound hx) hg).trans ?_⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one (exp_pos _).le h1,← div_eq_mul_inv,
    div_le_div_iff₀ (sub_pos.mpr h1) hx,Real.exp_neg]
  have h := Real.add_one_le_exp x
  field_simp
  linarith only [h]

theorem Q_converges (hx : 0 < x) : Multipliable (fun n : ℕ => 1-exp (-grow x n)) := by
  simp only [sub_eq_add_neg]
  exact Real.multipliable_one_add_of_summable (dyadic_exp hx).1.neg

theorem Q_positive (hx : 0 < x) : 0 < Q x := by
  have h (i : ℕ) : 0 < 1+ -exp (-grow x i) := by
    have ht : exp (-grow x i) < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos (grow_pos hx i))
    linarith
  unfold Q
  simp only [sub_eq_add_neg]
  rw [← Real.rexp_tsum_eq_tprod h (Real.summable_log_one_add_of_summable (dyadic_exp hx).1.neg)]
  exact exp_pos _

theorem Q_le_one (hx : 0 < x) : Q x ≤ 1 := by
  refine le_of_tendsto (Q_converges hx).hasProd (Eventually.of_forall ?_)
  intro t
  exact prod_le_one₀ (fun i _ => sub_nonneg.mpr
    (exp_le_one_iff.mpr (neg_nonpos.mpr (grow_pos hx i).le)))
    (fun i _ => sub_le_self _ (exp_pos _).le)

theorem Q_double (hx : 0 < x) : Q x = (1-exp (-x))*Q (2*x) := by
  have he (n : ℕ) : grow x (n+1) = grow (2*x) n := by
    unfold grow
    rw [pow_succ,mul_assoc]
  have hm : Multipliable (fun n : ℕ => 1-exp (-grow x (n+1))) := by
    simp only [he]
    exact Q_converges (by positivity)
  have e := tprod_eq_zero_mul' (f := fun n : ℕ => 1-exp (-grow x n)) hm
  simp only [he,show grow x 0 = x by simp [grow]] at e
  exact e

theorem Q_le_arg (hx : 0 < x) : Q x ≤ x := by
  have ha : 0 ≤ 1-exp (-x) := sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
  rw [Q_double hx]
  exact (mul_le_of_le_one_right ha (Q_le_one (by positivity))).trans
    (by linarith only [Real.add_one_le_exp (-x)])

theorem Q_tail (hx : 0 < x) : 1-Q x ≤ ∑' n, exp (-grow x n) := by
  have hn := (dyadic_exp hx).1
  have h (t : Finset ℕ) : 1 - ∏ i ∈ t, (1-exp (-grow x i)) ≤ ∑ i ∈ t, exp (-grow x i) := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [prod_insert ha, sum_insert ha]
      have he : ∏ i ∈ s, (1-exp (-grow x i)) ≤ 1 :=
        prod_le_one₀ (fun i _ => sub_nonneg.mpr
          (exp_le_one_iff.mpr (neg_nonpos.mpr (grow_pos hx i).le)))
          (fun i _ => sub_le_self _ (exp_pos _).le)
      linarith only [ih,mul_le_mul_of_nonneg_left he (exp_pos (-grow x a)).le]
  exact le_of_tendsto_of_tendsto (tendsto_const_nhds.sub (Q_converges hx).hasProd) hn.hasSum
    (Eventually.of_forall h)

theorem Q_error (hx : 0 < x) : 1-Q x ≤ 1/x :=
  (Q_tail hx).trans (dyadic_exp hx).2

theorem Q_continuous {a b : ℝ} (ha : 0 < a) : ContinuousOn Q (Set.Icc a b) := by
  let f (n : ℕ) (x : ℝ) := -exp (-grow x n)
  have hc (n : ℕ) : ContinuousOn (f n) (Set.Icc a b) := by
    unfold f grow
    fun_prop
  have hf := Summable.hasProdUniformlyOn_nat_one_add (f := f)
    (isCompact_Icc (a := a) (b := b)) (dyadic_exp ha).1 (Eventually.of_forall (by
      intro n x hx
      simp only [f,norm_neg,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
      exact exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hx.1 (by positivity)))))
    hc
  have ht := hf.tendstoUniformlyOn.continuousOn (Frequently.of_forall fun t =>
    continuousOn_finsetProd t fun j _ => continuousOn_const.add (hc j))
  unfold Q
  simp only [sub_eq_add_neg]
  exact ht

theorem Q_at (hx : 0 < x) : ContinuousAt Q x := by
  have h : 0 < x/2 := by positivity
  exact (Q_continuous (b := 2*x) h).continuousAt (Icc_mem_nhds (by linarith) (by linarith))

end MO94143.Dyadic.Correction
