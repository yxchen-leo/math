module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Separating a finite leading part of a moment expansion

Suppose the high moments of a functional on the unit interval differ
from a finite sum of exponentials by at most r^n, and every exponential
base is larger than r. The bounded polynomials 1 - (1 - x^k)^m recover
the sum of the coefficients to arbitrary precision. The coefficients
may have either sign. In particular, for moments of a finite signed
measure the absolute sum after cancellation is bounded by the total
variation. No moment determinacy or analytic continuation is needed.

The construction arose in the bounded variation reading of
G. Alkauskas, arXiv:1609.09842, Problem 12.
-/

@[expose] public section

noncomputable section
namespace MomentSeparation
open Finset Filter

/- These bounded polynomials separate a long prefix of exponential
terms from the residual moments. Only finite sums are involved. -/

def probe (k i m : ℕ) (x : ℝ) := x^i * (1 - (1-x^k)^m)

def monoPow (i : ℕ) := fun x : ℝ => x^i

structure TestLaw (F : (ℝ → ℝ) → ℝ) : Prop where
  zero : ∀ k i, F (probe k i 0) = 0
  step : ∀ k i m, F (probe k i (m+1)) =
    F (monoPow (i+k)) + F (probe k i m) - F (probe k (i+k) m)

variable {k i m : ℕ} {x b r : ℝ} {F G : (ℝ → ℝ) → ℝ}

lemma probe_step (k i m : ℕ) (x : ℝ) :
    probe k i (m+1) x = monoPow (i+k) x + probe k i m x - probe k (i+k) m x := by
  simp only [probe,monoPow,pow_add,pow_one]
  ring

lemma TestLaw.diff (f : TestLaw F) (g : TestLaw G) :
    TestLaw (fun h => F h - G h) where
  zero k i := by rw [f.zero,g.zero,sub_zero]
  step k i m := by rw [f.step,g.step]; ring

lemma probe_unit (hx : 0 ≤ x) (hx' : x ≤ 1) (k m : ℕ) :
    0 ≤ probe k 0 m x ∧ probe k 0 m x ≤ 1 := by
  have s := sub_nonneg.mpr (pow_le_one₀ hx hx' (n:=k))
  have e := pow_le_one₀ s (sub_le_self _ (pow_nonneg hx k)) (n:=m)
  simp only [probe,pow_zero,one_mul]
  exact ⟨sub_nonneg.mpr e,sub_le_self _ (pow_nonneg s _)⟩

/-- A high-moment error propagates through the polynomial recurrence. -/
lemma probe_error (law : TestLaw F) (hr : 0 ≤ r)
    (e : ∀ n, k ≤ n → |F (monoPow n)| ≤ r^n)
    (m : ℕ) (small : 2*(m:ℝ)*r^k ≤ 1) (i : ℕ) :
    |F (probe k i m)| ≤ 2*(m:ℝ)*r^(i+k) := by
  induction m generalizing i with
  | zero => simp [law.zero]
  | succ m ih =>
    push_cast at small
    have rr := pow_nonneg hr k
    have ss : 2*(m:ℝ)*r^k ≤ 1 := by linarith only [small,rr]
    have v : 2*(m:ℝ)*r^(i+k+k) ≤ r^(i+k) := by
      rw [pow_add r (i+k) k]
      linarith only [mul_le_mul_of_nonneg_right ss (pow_nonneg hr (i+k))]
    rw [law.step]
    refine (abs_sub _ _).trans ?_
    refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
    push_cast
    linarith only [e (i+k) (by omega),ih ss i,ih ss (i+k),v]

/-- Real coefficients on a finite list of bases. Repetitions are allowed. -/
def points {ι : Type*} (s : Finset ι) (w x : ι → ℝ) (f : ℝ → ℝ) :=
  ∑ i ∈ s, w i * f (x i)

variable {ι : Type*} {s : Finset ι} {w z : ι → ℝ}

lemma points_law (s : Finset ι) (w z : ι → ℝ) : TestLaw (points s w z) where
  zero k i := by simp [points,probe]
  step k i m := by simp only [points,probe_step,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib]

lemma geometric_small (hy : 0 ≤ x) (hy' : x ≤ 1) (m : ℕ) :
    (1+(m:ℝ)*x)*(1-x)^m ≤ 1 := by
  have f : 1+(m:ℝ)*x ≤ (1+x)^m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ,pow_succ]
      linarith only [mul_le_mul_of_nonneg_right ih (show 0 ≤ 1+x by positivity),
        mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (sq_nonneg x)]
  apply (mul_le_mul_of_nonneg_right f (pow_nonneg (sub_nonneg.mpr hy') _)).trans
  rw [← mul_pow]
  apply pow_le_one₀ (mul_nonneg (by positivity) (sub_nonneg.mpr hy'))
  linarith only [sq_nonneg x]

lemma close_to_one {ε : ℝ} (he : 0 < ε) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hm : 1/ε ≤ (m:ℝ)*x^k) : |1-probe k 0 m x| ≤ ε := by
  have h := pow_nonneg hx k
  have t := pow_le_one₀ hx hx' (n:=k)
  have p := pow_nonneg (sub_nonneg.mpr t) m
  simp only [probe,pow_zero,one_mul,sub_sub_cancel,abs_of_nonneg p]
  have u := mul_le_mul_of_nonneg_right hm p
  have g := geometric_small h t m
  rw [one_div,inv_mul_le_iff₀ he] at u
  exact u.trans ((mul_le_of_le_one_right he.le) (by linarith only [p,g]))

lemma choose_parameters {ε : ℝ} (hb : 0 < b) (hb1 : b ≤ 1)
    (hr : 0 ≤ r) (h : r < b) (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∃ m : ℕ, 1/ε ≤ (m:ℝ)*b^k ∧ 2*(m:ℝ)*r^k ≤ ε := by
  let A := 1/ε
  have hA : 0 < A := by unfold A; positivity
  have g : 0 < 2*(A+1) := by positivity
  have v := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hr hb.le)
    ((div_lt_one hb).mpr h)
  filter_upwards [v.eventually (Iio_mem_nhds (div_pos he g))] with k e
  have e' : (r/b)^k < ε/(2*(A+1)) := e
  rw [div_pow,div_lt_div_iff₀ (pow_pos hb k) g] at e'
  have pos := pow_pos hb k
  let m := ⌈A/b^k⌉₊
  have top : (m:ℝ) < A/b^k + 1 := Nat.ceil_lt_add_one (by positivity)
  have bot : A/b^k ≤ (m:ℝ) := Nat.le_ceil _
  have l : (m:ℝ)*b^k ≤ A+1 := by
    have a := mul_lt_mul_of_pos_right top pos
    rw [add_mul,div_mul_cancel₀ _ pos.ne'] at a
    linarith only [a,pow_le_one₀ hb.le hb1 (n:=k)]
  refine ⟨m,(div_le_iff₀ pos).mp bot,?_⟩
  apply le_of_mul_le_mul_left _ (show 0 < A+1 by positivity)
  linarith only [mul_le_mul_of_nonneg_right e'.le (Nat.cast_nonneg (α:=ℝ) m),
    mul_le_mul_of_nonneg_right l he.le]

/-- The value of a probe differs from the total weight by at most ε
times one plus the sum of the absolute weights. -/
theorem extract (law : TestLaw F) (hr : 0 ≤ r) (gap : r < b) (b1 : b ≤ 1)
    (support : ∀ i ∈ s, b ≤ z i ∧ z i ≤ 1)
    (approx : ∀ᶠ n : ℕ in atTop, |F (monoPow n) - ∑ i ∈ s, w i * z i ^ n| ≤ r^n)
    {ε : ℝ} (he : 0 < ε) (he1 : ε ≤ 1) :
    ∃ k m : ℕ, |(∑ i ∈ s, w i) - F (probe k 0 m)| ≤
      (1 + ∑ i ∈ s, |w i|)*ε := by
  obtain ⟨N,tail⟩ := eventually_atTop.mp approx
  have bp := hr.trans_lt gap
  obtain ⟨k,hk,m,t,q⟩ := ((eventually_ge_atTop N).and
    (choose_parameters bp b1 hr gap he)).exists
  have g := probe_error (law.diff (points_law s w z)) hr
    (fun n hn => tail n (hk.trans hn)) m (q.trans he1) 0
  rw [zero_add] at g
  refine ⟨k,m,?_⟩
  let A := points s w z (probe k 0 m)
  have h : |A - F (probe k 0 m)| ≤ ε := by
    rw [abs_sub_comm]; exact g.trans q
  have e : |(∑ i ∈ s, w i) - A| ≤ (∑ i ∈ s, |w i|)*ε := by
    unfold A points
    rw [← sum_sub_distrib,sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
    obtain ⟨l,u⟩ := support i hi
    rw [show w i - w i * probe k 0 m (z i) =
      w i * (1-probe k 0 m (z i)) by ring,abs_mul]
    exact mul_le_mul_of_nonneg_left (close_to_one he (bp.le.trans l) u
      (t.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ bp.le l _) (Nat.cast_nonneg m))))
      (abs_nonneg _)
  exact (abs_sub_le _ A _).trans (by linarith only [h,e])

/-- Sharp cutoff bound for any bounded functional satisfying the test law. -/
theorem weight_bound (law : TestLaw F) {C : ℝ}
    (bound : ∀ k m, |F (probe k 0 m)| ≤ C)
    (hr : 0 ≤ r) (gap : r < b) (b1 : b ≤ 1)
    (support : ∀ i ∈ s, b ≤ z i ∧ z i ≤ 1)
    (approx : ∀ᶠ n : ℕ in atTop, |F (monoPow n) - ∑ i ∈ s, w i * z i ^ n| ≤ r^n) :
    |∑ i ∈ s, w i| ≤ C := by
  by_contra! bad
  let D := 1 + ∑ i ∈ s, |w i|
  have dp : 0 < D := add_pos_of_pos_of_nonneg zero_lt_one
    (sum_nonneg fun i _ => abs_nonneg (w i))
  let ε := min 1 ((|∑ i ∈ s, w i|-C)/(2*D))
  have ep : 0 < ε := lt_min zero_lt_one (div_pos (sub_pos.mpr bad) (by positivity))
  obtain ⟨k,m,l⟩ := extract law hr gap b1 support approx ep (min_le_left _ _)
  have e : ε ≤ (|∑ i ∈ s, w i|-C)/(2*D) := min_le_right _ _
  have h := (le_div_iff₀ (by positivity : 0 < 2*D)).mp e
  have a := abs_sub_abs_le_abs_sub (∑ i ∈ s, w i) (F (probe k 0 m))
  change _ ≤ D*ε at l
  linarith only [a,l,h,bad,bound k m]

open MeasureTheory

abbrev UnitSegment := Set.Icc (0:ℝ) 1

/-- Evaluation by a finite signed measure on the unit interval. -/
def evaluate (ν : SignedMeasure UnitSegment) (f : ℝ → ℝ) :=
  ∫ᵛ x, f (x:ℝ) ∂<•ν

lemma finite_variation (ν : SignedMeasure UnitSegment) :
    IsFiniteMeasure ν.variation := by
  rw [← ν.totalVariation_eq_variation]
  infer_instance

lemma integ (ν : SignedMeasure UnitSegment) {f : ℝ → ℝ} (hf : Continuous f) :
    ν.Integrable (fun x => f (x:ℝ)) := by
  let := finite_variation ν
  exact (hf.comp continuous_subtype_val).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

lemma continuous_test (k i m : ℕ) : Continuous (probe k i m) :=
  (continuous_id.pow i).mul (continuous_const.sub
    ((continuous_const.sub (continuous_id.pow k)).pow m))

lemma evaluate_law (ν : SignedMeasure UnitSegment) : TestLaw (evaluate ν) where
  zero k i := by simp [evaluate,probe]
  step k i m := by
    have h := integ ν (show Continuous (monoPow (i+k)) from continuous_id.pow _)
    have c := integ ν (continuous_test k i m)
    have d := integ ν (continuous_test k (i+k) m)
    have g : ν.Integrable (fun x : UnitSegment => monoPow (i+k) (x:ℝ) +
        probe k i m (x:ℝ)) := h.add c
    unfold evaluate
    simp only [probe_step]
    rw [VectorMeasure.integral_fun_sub g d, VectorMeasure.integral_fun_add h c]

lemma eval_bound (ν : SignedMeasure UnitSegment) (k m : ℕ) :
    |evaluate ν (probe k 0 m)| ≤ ν.totalVariation.real Set.univ := by
  let := finite_variation ν
  let B : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := (ContinuousLinearMap.lsmul ℝ ℝ).flip
  have h : ∀ᵐ x : UnitSegment ∂ν.variation, ‖probe k 0 m (x:ℝ)‖ ≤ 1 := by
    apply Filter.Eventually.of_forall
    intro x
    have t := probe_unit x.property.1 x.property.2 k m
    rw [Real.norm_eq_abs,abs_of_nonneg t.1]
    exact t.2
  have v := VectorMeasure.norm_integral_le_of_norm_le_const (μ:=ν) (B:=B)
    (f:=fun x : UnitSegment => probe k 0 m (x:ℝ)) h
  have nb : ‖B‖ = 1 := by
    unfold B
    rw [ContinuousLinearMap.opNorm_flip,ContinuousLinearMap.opNorm_lsmul]
  rw [Real.norm_eq_abs,nb,one_mul,one_mul] at v
  rw [ν.totalVariation_eq_variation]
  exact v

/-- Any leading finite family of exponential terms has total coefficient
bounded in absolute value by the variation of the representing measure. -/
theorem signed_bound (ν : SignedMeasure UnitSegment)
    (hr : 0 ≤ r) (gap : r < b) (b1 : b ≤ 1)
    (support : ∀ i ∈ s, b ≤ z i ∧ z i ≤ 1)
    (approx : ∀ᶠ n : ℕ in atTop,
      |(∫ᵛ x, (x:ℝ)^n ∂<•ν) - ∑ i ∈ s, w i * z i ^ n| ≤ r^n) :
    |∑ i ∈ s, w i| ≤ ν.totalVariation.real Set.univ :=
  weight_bound (evaluate_law ν) (eval_bound ν) hr gap b1 support approx

end MomentSeparation
end
