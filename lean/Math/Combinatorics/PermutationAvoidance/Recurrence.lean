module

public import Mathlib

/-!
# Polynomial recurrences and formal differential equations

A coefficient at index n in the i-th derivative carries the rising factorial
(n+1)...(n+i). We apply a polynomial in the Euler derivative to supply the
missing factors up to r. This gives a homogeneous equation with no boundary terms.
-/

@[expose] public section

noncomputable section
open Finset

namespace RecurrenceSeries

variable {K : Type*} [Field K]

abbrev PS (K : Type*) [Field K] := PowerSeries K

/-- The formal k-th derivative. -/
def deriv (k : ℕ) (f : PS K) : PS K :=
  (PowerSeries.derivative (R := K))^[k] f

/-- A finite sum of polynomial multiples of derivatives, on all series. -/
def Operator (F : PS K → PS K) : Prop :=
  ∃ b : ℕ, ∀ d ≥ b, ∃ p : ℕ → Polynomial K, ∀ f,
    F f = ∑ j ∈ range (d+1), (p j : PS K) * deriv j f

theorem Operator.single (i : ℕ) (a : Polynomial K) :
    Operator (fun f => (a : PS K) * deriv i f) := by
  refine ⟨i, fun d hd => ⟨fun j => if j = i then a else 0, fun f => ?_⟩⟩
  simp [ite_mul, apply_ite (fun a : Polynomial K => (a : PS K)),
    Nat.lt_succ_of_le hd]

theorem Operator.add {F G : PS K → PS K} (hf : Operator F) (hg : Operator G) :
    Operator (fun f => F f + G f) :=
  hf.elim fun b hb => hg.elim fun c hc =>
    ⟨max b c, fun d h =>
      (hb d (le_trans (le_max_left b c) h)).elim fun p hp =>
      (hc d (le_trans (le_max_right b c) h)).elim fun q hq =>
      ⟨fun j => p j + q j, fun f => by
        simp only [hp f, hq f, Polynomial.coe_add, add_mul, sum_add_distrib]⟩⟩

theorem Operator.zero : Operator (fun _ : PS K => 0) := by
  simpa using (single 0 (0 : Polynomial K))

theorem Operator.sum {ι : Type*} (s : Finset ι) (F : ι → PS K → PS K)
    (h : ∀ i, Operator (F i)) : Operator (fun f => ∑ i ∈ s, F i f) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using (zero (K := K))
  | @insert i s hi ih => simpa only [sum_insert hi] using (h i).add ih

theorem Operator.mul {F : PS K → PS K} (h : Operator F) (a : Polynomial K) :
    Operator (fun f => (a : PS K) * F f) :=
  h.elim fun b hb =>
    ⟨b, fun d hd => (hb d hd).elim fun p hp =>
      ⟨fun j => a * p j, fun f => by
        simp only [hp f, Finset.mul_sum, Polynomial.coe_mul, mul_assoc]⟩⟩

theorem Operator.derivative_single (i : ℕ) (a : Polynomial K) :
    Operator (fun f => PowerSeries.derivative ((a : PS K) * deriv i f)) := by
  simpa only [Derivation.leibniz, smul_eq_mul, PowerSeries.derivative_coe, deriv,
    Function.iterate_succ_apply', mul_comm] using
      (single (i+1) a).add (single i (Polynomial.derivative a))

theorem Operator.derivative {F : PS K → PS K} (h : Operator F) :
    Operator (fun f => PowerSeries.derivative (F f)) :=
  h.elim fun b hb => (hb b le_rfl).elim fun p hp => by
    simpa only [hp, map_sum] using
      (sum (range (b+1)) (fun i f => PowerSeries.derivative ((p i : PS K) * deriv i f))
        (fun i => derivative_single i (p i)))

theorem coeff_euler (n : ℕ) (g : PS K) :
    PowerSeries.coeff n (PowerSeries.X * PowerSeries.derivative g) =
      (n : K) * PowerSeries.coeff n g :=
  match n with
  | 0 => by simp
  | m+1 => by simp only [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
      Nat.cast_add, Nat.cast_one, mul_comm]

/-- Weight each output coefficient by the value of p at its index. -/
def weight (p : Polynomial K) (F : PS K → PS K) (f : PS K) : PS K :=
  PowerSeries.mk fun n => p.eval (n : K) * PowerSeries.coeff n (F f)

theorem coeff_weight (n : ℕ) (p : Polynomial K) (F : PS K → PS K) (f : PS K) :
    PowerSeries.coeff n (weight p F f) = p.eval (n : K) * PowerSeries.coeff n (F f) :=
  PowerSeries.coeff_mk _ _

theorem weight_X (p : Polynomial K) (F : PS K → PS K) :
    weight (p * Polynomial.X) F =
      fun f => PowerSeries.X * PowerSeries.derivative (weight p F f) :=
  funext fun f => PowerSeries.ext fun n => by
    simp only [coeff_weight, coeff_euler, Polynomial.eval_mul, Polynomial.eval_X,
      mul_comm, mul_assoc]

theorem weight_add (p q : Polynomial K) (F : PS K → PS K) :
    weight (p + q) F = fun f => weight p F f + weight q F f :=
  funext fun f => PowerSeries.ext fun n => by
    simp only [coeff_weight, map_add, Polynomial.eval_add, add_mul]

theorem weight_C (a : K) (F : PS K → PS K) :
    weight (Polynomial.C a) F = fun f => PowerSeries.C a * F f :=
  funext fun f => PowerSeries.ext fun n => by
    simp only [coeff_weight, Polynomial.eval_C, PowerSeries.coeff_C_mul]

theorem Operator.weighted {F : PS K → PS K} (h : Operator F) (p : Polynomial K) :
    Operator (weight p F) :=
  Polynomial.induction_on (motive := fun q => Operator (weight q F)) p
    (fun a => by simpa only [weight_C, Polynomial.coe_C] using h.mul (Polynomial.C a))
    (fun _ _ hp hq => by simpa only [weight_add] using hp.add hq)
    (fun _ _ hp => by simpa only [pow_succ, ← mul_assoc, weight_X, Polynomial.coe_X]
      using hp.derivative.mul (Polynomial.X : Polynomial K))

theorem Operator.iterate (i : ℕ) : Operator (deriv i (K := K)) := by
  simpa using (single i (1 : Polynomial K))

/-- A recurrence valid at every nonnegative index, including order zero. -/
def Recurs (u : ℕ → K) : Prop :=
  ∃ (r : ℕ) (p : ℕ → Polynomial K), p r ≠ 0 ∧
    ∀ n : ℕ, ∑ i ∈ range (r+1), (p i).eval (n : K) * u (n+i) = 0

/-- A homogeneous linear differential equation with polynomial coefficients. -/
def DFinite (f : PS K) : Prop :=
  ∃ (r : ℕ) (p : ℕ → Polynomial K), p r ≠ 0 ∧
    ∑ i ∈ range (r+1), (p i : PS K) * deriv i f = 0

/-- The factors missing from the i-th derivative, up to order r. -/
def pad (K : Type*) [Field K] (r i : ℕ) : Polynomial K :=
  ∏ v ∈ range (r-i), (Polynomial.X + Polynomial.C ((1+i+v : ℕ) : K))

theorem pad_eval (n r i : ℕ) (hi : i ≤ r) :
    (pad K r i).eval (n : K) * ((n+1).ascFactorial i : K) =
      ((n+1).ascFactorial r : K) := by
  conv => rhs; rw [← Nat.add_sub_of_le hi]
  rw [pad, Polynomial.eval_prod, Nat.ascFactorial_eq_prod_range,
    Nat.ascFactorial_eq_prod_range, prod_range_add, Nat.cast_mul, Nat.cast_prod,
    Nat.cast_prod, mul_comm]
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, Nat.cast_add, add_assoc]

/-- The differential operator obtained from a recurrence of order r. -/
def transform (r : ℕ) (p : ℕ → Polynomial K) (f : PS K) : PS K :=
  ∑ i ∈ range (r+1), weight (p i * pad K r i) (deriv i) f

theorem transform_operator (r : ℕ) (p : ℕ → Polynomial K) :
    Operator (transform r p) :=
  Operator.sum (range (r+1)) (fun i => weight (p i * pad K r i) (deriv i))
    (fun i => (Operator.iterate i).weighted _)

theorem coeff_transform (r : ℕ) (p : ℕ → Polynomial K) (f : PS K) (n : ℕ) :
    PowerSeries.coeff n (transform r p f) =
      ((n+1).ascFactorial r : K) *
        ∑ i ∈ range (r+1), (p i).eval (n : K) * PowerSeries.coeff (n+i) f := by
  rw [transform, map_sum, Finset.mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [coeff_weight, Polynomial.eval_mul, deriv, PowerSeries.coeff_iterate_derivative,
    ← pad_eval n r i (Nat.le_of_lt_succ (mem_range.mp hi))]
  ac_rfl

variable [CharZero K]

theorem some_nonroot (p : Polynomial K) (hp : p ≠ 0) :
    ∃ n : ℕ, p.eval (n : K) ≠ 0 :=
  Classical.byContradiction fun h => hp
    (p.eq_zero_of_infinite_isRoot
      ((Set.infinite_range_of_injective (Nat.cast_injective (R := K))).mono
        (Set.range_subset_iff.mpr fun n => Classical.byContradiction fun h' => h ⟨n, h'⟩)))

theorem transform_nonzero (r : ℕ) (p : ℕ → Polynomial K) (hp : p r ≠ 0) :
    ∃ g : PS K, transform r p g ≠ 0 := by
  obtain ⟨n, hn⟩ := some_nonroot (p r) hp
  refine ⟨PowerSeries.X ^ (n+r), fun h => ?_⟩
  have hz := congrArg (PowerSeries.coeff n) h
  simp [coeff_transform, PowerSeries.coeff_X_pow,
    Nat.ne_of_gt (Nat.ascFactorial_pos n r), hn] at hz

omit [CharZero K] in
theorem trim (f g : PS K) (p : ℕ → Polynomial K) (d : ℕ)
    (hf : ∑ i ∈ range (d+1), (p i : PS K) * deriv i f = 0)
    (hg : ∑ i ∈ range (d+1), (p i : PS K) * deriv i g ≠ 0) :
    DFinite f := by
  induction d with
  | zero => exact ⟨0, p, fun e => hg (by simp [e]), hf⟩
  | succ d ih =>
    by_cases he : p (d+1) = 0
    · exact ih (by simpa only [sum_range_succ _ (d+1), he, Polynomial.coe_zero, zero_mul,
        add_zero] using hf)
        (by simpa only [sum_range_succ _ (d+1), he, Polynomial.coe_zero, zero_mul,
          add_zero] using hg)
    · exact ⟨d+1, p, he, hf⟩

omit [CharZero K] in
theorem Operator.dfinite {F : PS K → PS K} (h : Operator F) {f : PS K}
    (hf : F f = 0) (hne : ∃ g, F g ≠ 0) : DFinite f :=
  h.elim fun d hd => (hd d le_rfl).elim fun p hp => hne.elim fun g hg =>
    trim f g p d ((hp f).symm.trans hf) (fun e => hg ((hp g).trans e))

/-- No truncation or inhomogeneous correction is needed in this direction. -/
theorem of_recurrence (f : PS K) (h : Recurs (fun n => PowerSeries.coeff n f)) :
    DFinite f :=
  h.elim fun r hr => hr.elim fun p hp =>
    (transform_operator r p).dfinite
      (PowerSeries.ext fun n => by simp only [coeff_transform, hp.2 n, mul_zero, map_zero])
      (transform_nonzero r p hp.1)

open Polynomial

omit [CharZero K] in
/-- An eventual recurrence can be made valid at the finitely many missing indices. -/
theorem from_tail {u : ℕ → K} (N r : ℕ) (p : ℕ → Polynomial K) (hp : p r ≠ 0)
    (h : ∀ n : ℕ, N ≤ n → ∑ i ∈ range (r+1), (p i).eval (n : K) * u (n+i) = 0) :
    Recurs u := by
  let b : Polynomial K := ∏ j ∈ range N, (X - C (j : K))
  have hb : b ≠ 0 := prod_ne_zero_iff.mpr fun _ _ => X_sub_C_ne_zero _
  refine ⟨r,fun i => b*p i, mul_ne_zero hb hp,?_⟩
  intro n
  simp only [eval_mul,mul_assoc,← Finset.mul_sum]
  by_cases hn : N ≤ n
  · rw [h n hn,mul_zero]
  have he : b.eval (n : K) = 0 := by
    unfold b
    rw [eval_prod]
    exact prod_eq_zero (mem_range.mpr (lt_of_not_ge hn)) (by simp)
  rw [he,zero_mul]

theorem extend_eval (p : Polynomial ℚ) (n : ℕ) :
    eval (n : K) (map (algebraMap ℚ K) p) = algebraMap ℚ K (eval (n : ℚ) p) := by
  simpa only [map_natCast] using eval_map_apply (p := p) (algebraMap ℚ K) (n : ℚ)

theorem extend_recurs (a : ℕ → ℕ) (h : Recurs (fun n => (a n : ℚ))) :
    Recurs (fun n => (a n : K)) :=
  h.elim fun r hr => hr.elim fun p hp =>
    ⟨r, fun i => (p i).map (algebraMap ℚ K), Polynomial.map_ne_zero hp.1, fun n => by
      simpa only [extend_eval, map_sum, map_mul, map_natCast, map_zero]
        using congrArg (algebraMap ℚ K) (hp.2 n)⟩

/-- The ordinary generating series of a sequence of natural numbers. -/
def series (K : Type*) [Field K] (a : ℕ → ℕ) : PS K :=
  PowerSeries.mk fun n => (a n : K)

theorem from_rational (a : ℕ → ℕ) (h : Recurs (fun n => (a n : ℚ))) :
    DFinite (series K a) :=
  of_recurrence _ (by simpa only [series, PowerSeries.coeff_mk] using extend_recurs (K := K) a h)

section Descent

private lemma shorten {u : ℕ → ℚ} (k : ℕ) (p : ℕ → Polynomial ℚ)
    (hp : ∃ i ≤ k, p i ≠ 0)
    (h : ∀ n : ℕ, ∑ i ∈ range (k+1), (p i).eval (n : ℚ) * u (n+i) = 0) :
    Recurs u := by
  induction k with
  | zero =>
    obtain ⟨i,hi,hp⟩ := hp
    exact ⟨0,p,by simpa [Nat.eq_zero_of_le_zero hi] using hp,h⟩
  | succ k ih =>
    by_cases hx : p (k+1) = 0
    · obtain ⟨i,hi,hi'⟩ := hp
      refine ih ⟨i,?_,hi'⟩ (fun n => ?_)
      · exact Nat.le_of_lt_succ (lt_of_le_of_ne hi (by
        intro h0
        exact hi' (by rw [h0,hx])))
      · simpa only [sum_range_succ _ (k+1),hx,eval_zero,zero_mul,add_zero] using h n
    exact ⟨k+1,p,hx,h⟩

/-- A derivative of order i, multiplied by X^j, contributes this factor
to the coefficient at position n+d. -/
private def rise (d i j : ℕ) : Polynomial ℚ :=
  ∏ v ∈ range i, (X + C ((d-j+1+v : ℕ) : ℚ))

private lemma rise_eval (n d i j : ℕ) :
    (rise d i j).eval (n : ℚ) = ((n+(d-j)+1).ascFactorial i : ℚ) := by
  rw [rise, eval_prod,Nat.ascFactorial_eq_prod_range,Nat.cast_prod]
  apply prod_congr rfl
  intro v _
  simp only [eval_add,eval_X,eval_C]
  push_cast
  ring

private def collected (r d : ℕ) (b : ℕ → ℕ → ℚ) (k : ℕ) : Polynomial ℚ :=
  ∑ i ∈ range (r+1), ∑ j ∈ range (d+1),
    if d-j+i = k then C (b i j) * rise d i j else 0

private lemma surviving_term (r d : ℕ) (b : ℕ → ℕ → ℚ)
    (hb : ∃ i ≤ r, ∃ j ≤ d, b i j ≠ 0) :
    ∃ k ≤ d+r, collected r d b k ≠ 0 := by
  classical
  let m := Nat.find hb
  obtain ⟨hm,q,hq,hbq⟩ := (show m ≤ r ∧ ∃ q ≤ d, b m q ≠ 0 from Nat.find_spec hb)
  let x : ℚ := -((d-q : ℕ) : ℚ)
  have top : (rise d m q).eval x ≠ 0 := by
    rw [rise,eval_prod]
    apply prod_ne_zero_iff.mpr
    intro v _
    simp only [eval_add,eval_X,eval_C,x]
    push_cast
    have hv : (0:ℚ) ≤ v := by positivity
    linarith
  have drop (i j : ℕ) (hij : d-j+i = d-q+m) (hmi : m < i) :
      (rise d i j).eval x = 0 := by
    rw [rise,eval_prod]
    have he : d-j+1+(i-m-1) = d-q := by omega
    apply prod_eq_zero (mem_range.mpr (show i-m-1 < i by omega))
    rw [eval_add,eval_X,eval_C,he]
    exact neg_add_cancel _
  refine ⟨d-q+m,by omega,?_⟩
  suffices (collected r d b (d-q+m)).eval x ≠ 0 by
    intro he
    exact this (by rw [he,eval_zero])
  rw [collected,eval_finsetSum,sum_eq_single_of_mem m (mem_range.mpr (by omega))]
  · rw [eval_finsetSum,sum_eq_single_of_mem q (mem_range.mpr (by omega))]
    · rw [ite_eq_left rfl,eval_mul,eval_C]
      exact mul_ne_zero hbq top
    intro j hj hjq
    simp only [mem_range] at hj
    rw [ite_eq_right (by omega), eval_zero]
  intro i hi him
  rw [mem_range] at hi
  rw [eval_finsetSum]
  apply sum_eq_zero
  intro j hj
  rw [mem_range] at hj
  split_ifs with hij
  · rw [eval_mul,eval_C]
    rcases lt_or_gt_of_ne him with hl|hl
    · have hz : b i j = 0 := by
        by_contra he
        exact Nat.find_min hb hl ⟨by omega,j,by omega,he⟩
      rw [hz,zero_mul]
    · rw [drop i j hij hl,mul_zero]
  exact eval_zero

private lemma collect_eq (a : ℕ → ℕ) (r d : ℕ) (b : ℕ → ℕ → ℚ) (n : ℕ) :
    (∑ k ∈ range (d+r+1), (collected r d b k).eval (n:ℚ) * (a (n+k) : ℚ)) =
      ∑ i ∈ range (r+1), ∑ j ∈ range (d+1),
        b i j * ((n+(d-j)+1).ascFactorial i : ℚ) * (a (n+(d-j)+i) : ℚ) := by
  simp only [collected,eval_finsetSum,Finset.sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  simp only [mem_range] at hi hj
  rw [sum_eq_single_of_mem (d-j+i) (mem_range.mpr (by omega))]
  · rw [ite_eq_left rfl,eval_mul,eval_C,rise_eval,← add_assoc n]
  intro k _ h
  rw [ite_eq_right (Ne.symm h),eval_zero,zero_mul]

variable (a : ℕ → ℕ) (K : Type*) [Field K]

@[simp] lemma coeff_series (n : ℕ) :
    PowerSeries.coeff n (series K a) = (a n : K) :=
  PowerSeries.coeff_mk _ _

private lemma coefficient (n d i : ℕ) (p : Polynomial K) (hd : p.natDegree ≤ d) :
    PowerSeries.coeff (n+d)
      ((p : PowerSeries K) * (PowerSeries.derivative (R := K))^[i] (series K a)) =
      ∑ j ∈ range (d+1), p.coeff j * ((n+(d-j)+1).ascFactorial i : K) *
        (a (n+(d-j)+i) : K) := by
  have hh : (p : PowerSeries K) =
      ∑ j ∈ range (d+1), PowerSeries.C (p.coeff j) * PowerSeries.X ^ j := by
    have he := congrArg (Polynomial.coeToPowerSeries.ringHom (R:=K))
      (p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hd))
    simpa only [map_sum,map_mul,map_pow,Polynomial.coeToPowerSeries.ringHom_apply,
      Polynomial.coe_C,Polynomial.coe_X] using he
  rw [hh,Finset.sum_mul,map_sum]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  rw [mul_assoc,PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow_mul',ite_eq_left (by omega),
    PowerSeries.coeff_iterate_derivative,coeff_series,show n+d-j = n+(d-j) by omega,
    mul_assoc]

variable [CharZero K]

private lemma project (φ : K →ₗ[ℚ] ℚ) (x : K) (u v : ℕ) :
    φ (x * (u:K) * (v:K)) = φ x * (u:ℚ) * (v:ℚ) := by
  have h (z : K) (m : ℕ) : φ (z * (m:K)) = φ z * (m:ℚ) := by
    rw [mul_comm z,← nsmul_eq_mul,map_nsmul,nsmul_eq_mul,mul_comm]
  rw [h,h]

/-- Projection to a rational linear functional recovers a nonzero recurrence,
even when the differential equation has a polynomial right side. -/
theorem of_polynomial_rhs (r : ℕ) (p : ℕ → Polynomial K) (q : Polynomial K)
    (hp : p r ≠ 0)
    (heq : (∑ i ∈ range (r+1),
      (p i : PowerSeries K) * (PowerSeries.derivative (R := K))^[i] (series K a)) =
      (q : PowerSeries K)) :
    Recurs (fun n => (a n : ℚ)) := by
  classical
  let d := max (q.natDegree + 1) ((range (r+1)).sup fun i => (p i).natDegree)
  have hd (i : ℕ) (hi : i ∈ range (r+1)) : (p i).natDegree ≤ d :=
    le_trans (le_sup (f:=fun j => (p j).natDegree) hi) (le_max_right _ _)
  have hq : q.natDegree < d :=
    lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hn : (p r).coeff (p r).natDegree ≠ 0 := by
    rw [coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hp
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_ne_zero ℚ hn
  let b (i j : ℕ) : ℚ := φ ((p i).coeff j)
  have hb : ∃ i ≤ r, ∃ j ≤ d, b i j ≠ 0 :=
    ⟨r,le_rfl,(p r).natDegree,hd r (mem_range.mpr (by omega)),hφ⟩
  apply shorten (d+r) (collected r d b) (surviving_term r d b hb)
  intro n
  rw [collect_eq]
  have h := congrArg (PowerSeries.coeff (n+d)) heq
  rw [map_sum,Polynomial.coeff_coe,coeff_eq_zero_of_natDegree_lt (by omega)] at h
  have h' := congrArg φ h
  rw [map_sum,map_zero] at h'
  refine Eq.trans ?_ h'
  apply sum_congr rfl
  intro i hi
  rw [coefficient a K n d i (p i) (hd i hi),map_sum]
  apply sum_congr rfl
  intro j _
  exact (project K φ ((p i).coeff j) _ _).symm

end Descent

/-- D-finiteness in any characteristic-zero field is equivalent to rational
P-recursiveness for natural-valued coefficients. -/
theorem dfinite_iff (a : ℕ → ℕ) :
    DFinite (series K a) ↔ Recurs (fun n => (a n : ℚ)) :=
  ⟨fun h => h.elim fun r hr => hr.elim fun p hp =>
    of_polynomial_rhs a K r p 0 hp.1
      (by simpa only [Polynomial.coe_zero, deriv] using hp.2),
   from_rational a⟩

/-- Allowing finitely many exceptions and coefficients from K gives
the same class of natural-valued sequences. -/
theorem eventual_iff (a : ℕ → ℕ) :
    (∃ (N r : ℕ) (p : ℕ → Polynomial K), p r ≠ 0 ∧
      ∀ n : ℕ, N ≤ n → ∑ i ∈ range (r+1), (p i).eval (n : K) * (a (n+i) : K) = 0) ↔
       Recurs (fun n => (a n : ℚ)) :=
  ⟨fun h => h.elim fun N hN => hN.elim fun r hr => hr.elim fun p hp =>
    (dfinite_iff (K := K) a).mp (of_recurrence _ (by
      simpa only [series, PowerSeries.coeff_mk] using
        from_tail (u := fun n => (a n : K)) N r p hp.1 hp.2)),
   fun h => (extend_recurs (K := K) a h).elim fun r hr =>
     hr.elim fun p hp => ⟨0, r, p, hp.1, fun n _ => hp.2 n⟩⟩

end RecurrenceSeries
end
