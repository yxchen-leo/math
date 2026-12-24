module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Logic.PowersOfTwo.PowersSpec
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Complex.Cardinality
public import Mathlib.Data.Set.Card
public import Mathlib.ModelTheory.Definability
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.ByContra
public import Mathlib.Tactic.Contrapose
public import Mathlib.Tactic.Tauto
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

@[expose] public section
-- Problem: Are the natural powers of two conservatively embedded in the complex field?
-- Credit: @yxchen-leo
-- Adaptation: generalize boundedness to any countable predicate. See NOTICE.

/-
# Traces on the nonnegative powers of two

Noah Schweber's question, https://mathoverflow.net/questions/484017.
The final argument for the powers appears in ComplexParameters.

We give a direct proof of boundedness here. No general model-theoretic boundedness
or quantifier elimination theorem is needed. For context see Casanovas and Ziegler,
Stable theories with a new predicate, JSL 66 (2001).

* Expr and BD describe polynomial tests with restricted quantifiers.
* PF and pivotTest implement uniform one-variable algebraic projection.
* View.cell handles finite fibres by splitting on individual tests, without
  commuting an unrestricted existential with a restricted universal.
* View.survey handles the generic point and the countably many exceptions.
* ambient translates the exact FirstOrder semantics.
* The general binary carry test and coefficient argument now handle the
  powers as a special case.
-/

noncomputable section

namespace DyadicTrace

open OMA.S_mo_484017 FirstOrder Polynomial

variable {E₀ : Set ℂ}

section

variable {A B E : Type} {S : (A → ℂ) → Prop} {R : (B → ℂ) → Prop}

variable {f g : A → ℂ} {P Q : A → Prop}

lemma Expr.congr (hf : Expr S f) (h : ∀ x, f x = g x) : Expr S g := funext h ▸ hf

lemma Expr.sub (hf : Expr S f) (hg : Expr S g) : Expr S (fun a => f a - g a) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

lemma Expr.pow (hf : Expr S f) (n : ℕ) : Expr S (fun a => f a ^ n) := by
  induction n with
  | zero => simpa using (Expr.one (S := S))
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

lemma Expr.sum {ι : Type} {G : ι → A → ℂ} (s : Finset ι)
    (e : ∀ i, Expr S (G i)) : Expr S (fun a => ∑ i ∈ s, G i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Expr.zero (S := S))
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (e i).add ih

lemma Expr.pull (hf : Expr S f) (m : B → A)
    (h : ∀ x, S x → Expr R (fun b => x (m b))) : Expr R (fun b => f (m b)) := by
  induction hf with
  | gen hx => exact h _ hx
  | zero => exact .zero
  | one => exact .one
  | add _ _ ih jh => exact ih.add jh
  | neg _ ih => exact ih.neg
  | mul _ _ ih jh => exact ih.mul jh

lemma Expr.fst (hf : Expr S f) (v : E → ℂ) :
    Expr (more S v) (fun a => f a.1) :=
  hf.pull Prod.fst (fun x hx => .gen (.inr ⟨x,hx,rfl⟩))

lemma Expr.snd (S : (A → ℂ) → Prop) (v : E → ℂ) :
    Expr (more S v) (fun a => v a.2) := .gen (.inl rfl)

lemma BD.congr (h : BD E₀ S P) (e : ∀ x, P x ↔ Q x) : BD E₀ S Q :=
  (funext (fun x => propext (e x))) ▸ h

lemma BD.tru : BD E₀ S (fun _ => True) := (BD.atom Expr.zero).congr fun _ => by simp

lemma BD.fls : BD E₀ S (fun _ => False) := BD.tru.neg.congr fun _ => by simp

lemma BD.disj (p : BD E₀ S P) (q : BD E₀ S Q) : BD E₀ S (fun a => P a ∨ Q a) :=
  (p.neg.conj q.neg).neg.congr fun a => by tauto

lemma BD.allD {P : A × ↥E₀ → Prop} (p : BD E₀ (more S (point E₀)) P) :
    BD E₀ S (fun a => ∀ u, P (a,u)) :=
  (BD.someD p.neg).neg.congr fun a => by simp

lemma BD.iAll {ι : Type} [Finite ι] {T : ι → A → Prop}
    (h : ∀ i, BD E₀ S (T i)) : BD E₀ S (fun a => ∀ i, T i a) := by
  classical
  have aux (s : Finset ι) : BD E₀ S (fun a => ∀ i ∈ s, T i a) := by
    induction s using Finset.induction_on with
    | empty => simp; exact BD.tru
    | insert i s hi ih => exact ((h i).conj ih).congr fun a => by simp
  let _ := Fintype.ofFinite ι
  simpa using aux Finset.univ

lemma BD.iEx {ι : Type} [Finite ι] {T : ι → A → Prop}
    (h : ∀ i, BD E₀ S (T i)) : BD E₀ S (fun a => ∃ i, T i a) :=
  (BD.iAll (T := fun i a => ¬ T i a) (fun i => (h i).neg)).neg.congr fun _ => by simp

lemma BD.pull (p : BD E₀ S P) (m : B → A)
    (h : ∀ x, S x → Expr R (fun b => x (m b))) : BD E₀ R (fun b => P (m b)) := by
  induction p generalizing B with
  | atom he => exact .atom (he.pull m h)
  | neg _ ih => exact (ih m h).neg
  | conj _ _ ih jh => exact (ih m h).conj (jh m h)
  | someD _ ih =>
    refine BD.someD (ih (B := B × ↥E₀) (R := more R (point E₀)) (fun b => (m b.1,b.2)) ?_)
    rintro _ (rfl | ⟨f,hf,rfl⟩)
    · exact Expr.snd _ _
    · exact (h _ hf).fst _

lemma BD.fst (p : BD E₀ S P) (v : E → ℂ) : BD E₀ (more S v) (fun b => P b.1) :=
  p.pull Prod.fst (fun x hx => .gen (.inr ⟨x,hx,rfl⟩))

end

section

variable {A B E : Type} {S : (A → ℂ) → Prop} {R : (B → ℂ) → Prop}

/-- A uniformly bounded univariate polynomial whose coefficients are expressions. -/
structure PF (S : (A → ℂ) → Prop) (p : A → ℂ[X]) : Prop where
  deg : ∃ n : ℕ, ∀ a, (p a).natDegree ≤ n
  coeff : ∀ i, Expr S (fun a => (p a).coeff i)

variable {p q : A → ℂ[X]}

lemma PF.congr (hp : PF S p) (h : ∀ x, p x = q x) : PF S q := funext h ▸ hp

lemma PF.pull (hp : PF S p) (m : B → A)
    (h : ∀ x, S x → Expr R (fun b => x (m b))) : PF R (fun b => p (m b)) := by
  obtain ⟨n,hn⟩ := hp.deg
  exact ⟨⟨n,fun b => hn (m b)⟩,fun i => (hp.coeff i).pull m h⟩

lemma PF.fst (hp : PF S p) (v : E → ℂ) : PF (more S v) (fun a => p a.1) :=
  hp.pull Prod.fst (fun x hx => .gen (.inr ⟨x,hx,rfl⟩))

lemma PF.const {f : A → ℂ} (hf : Expr S f) : PF S (fun a => C (f a)) := by
  refine ⟨⟨0,by simp⟩,?_⟩
  intro i
  by_cases h : i = 0
  · subst i
    simpa using hf
  · simpa only [coeff_C, ite_eq_right (Ne.symm h), ite_eq_right h] using (Expr.zero (S := S))

lemma PF.var : PF S (fun _ => X) := by
  refine ⟨⟨1,by simp⟩,?_⟩
  intro i
  by_cases h : i = 1
  · subst i
    simpa using (Expr.one (S := S))
  · simpa only [coeff_X, ite_eq_right (Ne.symm h), ite_eq_right h] using (Expr.zero (S := S))

lemma PF.add (hp : PF S p) (hq : PF S q) : PF S (fun a => p a + q a) := by
  obtain ⟨m,hm⟩ := hp.deg
  obtain ⟨n,hn⟩ := hq.deg
  refine ⟨⟨max m n, fun a => (natDegree_add_le _ _).trans (max_le_max (hm a) (hn a))⟩,?_⟩
  intro i
  simp only [coeff_add]
  exact (hp.coeff i).add (hq.coeff i)

lemma PF.neg (hp : PF S p) : PF S (fun a => -p a) := by
  obtain ⟨m,hm⟩ := hp.deg
  refine ⟨⟨m,fun a => by simpa using hm a⟩,?_⟩
  intro i
  simp only [coeff_neg]
  exact (hp.coeff i).neg

lemma PF.sub (hp : PF S p) (hq : PF S q) : PF S (fun a => p a - q a) := by
  simpa only [sub_eq_add_neg] using hp.add hq.neg

lemma PF.mul (hp : PF S p) (hq : PF S q) : PF S (fun a => p a * q a) := by
  obtain ⟨m,hm⟩ := hp.deg
  obtain ⟨n,hn⟩ := hq.deg
  refine ⟨⟨m+n,fun a => natDegree_mul_le.trans (Nat.add_le_add (hm a) (hn a))⟩,?_⟩
  intro i
  simp only [coeff_mul]
  exact Expr.sum (G := fun t : ℕ × ℕ => fun a => (p a).coeff t.1 * (q a).coeff t.2)
    _ (fun t => (hp.coeff t.1).mul (hq.coeff t.2))

lemma PF.one : PF S (fun _ => 1) := by simpa using (PF.const (S := S) Expr.one)

lemma PF.pow (hp : PF S p) (n : ℕ) : PF S (fun a => (p a)^n) := by
  induction n with
  | zero => simpa using (PF.one (S := S))
  | succ n ih => simp only [pow_succ]; exact ih.mul hp

lemma PF.isZero (hp : PF S p) : BD E₀ S (fun a => p a = 0) := by
  obtain ⟨n,hn⟩ := hp.deg
  apply (BD.iAll (T := fun i : Fin (n+1) => fun a => (p a).coeff i.val = 0)
    (fun i => BD.atom (hp.coeff i.val))).congr
  intro a
  constructor
  · intro h
    ext i
    rw [coeff_zero]
    by_cases hi : i < n+1
    · exact h ⟨i,hi⟩
    · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hn a) (by omega))
  · intro h i
    simp [h]

lemma PF.less (hp : PF S p) (n : ℕ) : BD E₀ S (fun a => (p a).natDegree < n) := by
  obtain ⟨m,hm⟩ := hp.deg
  by_cases hn : n = 0
  · simp [hn]; exact BD.fls
  apply (BD.iAll (T := fun i : Fin (m+1) => fun a => (p a).coeff (n+i.val) = 0)
    (fun i => BD.atom (hp.coeff (n+i.val)))).congr
  intro a
  constructor
  · intro h
    by_contra! bad
    have hd := hm a
    have e := h ⟨(p a).natDegree-n, by omega⟩
    simp only [Nat.add_sub_of_le bad, coeff_natDegree, leadingCoeff_eq_zero] at e
    simp [e] at bad
    omega
  · intro h i
    exact coeff_eq_zero_of_natDegree_lt (by omega)

lemma PF.degree (hp : PF S p) (n : ℕ) : BD E₀ S (fun a => (p a).natDegree = n) :=
  ((hp.less (n+1)).conj (hp.less n).neg).congr fun a => by omega

lemma Expr.poly {f : B → ℂ} (hf : Expr R f) (g : A → ℂ → B)
    (h : ∀ x, R x → ∃ p : A → ℂ[X], PF S p ∧ ∀ a z, x (g a z) = (p a).eval z) :
    ∃ p : A → ℂ[X], PF S p ∧ ∀ a z, f (g a z) = (p a).eval z := by
  induction hf with
  | gen e => exact h _ e
  | zero => exact ⟨_, PF.const .zero, fun _ _ => by simp⟩
  | one => exact ⟨_, PF.one, fun _ _ => by simp⟩
  | add _ _ i j =>
    obtain ⟨_,p,hp⟩ := i
    obtain ⟨_,q,hq⟩ := j
    exact ⟨_,p.add q,fun a z => by simp only [eval_add, hp, hq]⟩
  | neg _ i =>
    obtain ⟨_,p,hp⟩ := i
    exact ⟨_,p.neg,fun a z => by simp only [eval_neg, hp]⟩
  | mul _ _ i j =>
    obtain ⟨_,p,hp⟩ := i
    obtain ⟨_,q,hq⟩ := j
    exact ⟨_,p.mul q,fun a z => by simp only [eval_mul, hp, hq]⟩

end

section

variable {A B E : Type} {S : (A → ℂ) → Prop} {R : (B → ℂ) → Prop}

variable {p q : A → ℂ[X]}

lemma Expr.num (n : ℕ) : Expr S (fun _ => (n:ℂ)) := by
  induction n with
  | zero => simpa using (Expr.zero (S := S))
  | succ n ih => simpa only [Nat.cast_succ] using ih.add .one

lemma PF.deriv (hp : PF S p) : PF S (fun a => derivative (p a)) := by
  obtain ⟨n,hn⟩ := hp.deg
  refine ⟨⟨n,fun a => (natDegree_derivative_le _).trans
    ((Nat.sub_le _ _).trans (hn a))⟩,?_⟩
  intro i
  simp only [coeff_derivative]
  exact (hp.coeff (i+1)).mul ((Expr.num i).add .one)

/-- Cross-multiply one step of division so coefficients stay in the expression ring. -/
def cancelTop (d k : ℕ) (p q : ℂ[X]) : ℂ[X] :=
  C (p.coeff d) * q - C (q.coeff (d+k)) * (X^k * p)

lemma cancel_degree {p q : ℂ[X]} {d k : ℕ} (hd : 0 < d)
    (ep : p.natDegree = d) (eq : q.natDegree ≤ d+k) :
    (cancelTop d k p q).natDegree < d+k := by
  have b : (X^k * p).natDegree ≤ d+k := by
    apply natDegree_mul_le.trans
    simp [ep, add_comm]
  have le : (cancelTop d k p q).natDegree ≤ d+k := by
    apply (natDegree_sub_le _ _).trans
    exact max_le ((natDegree_C_mul_le _ _).trans eq) ((natDegree_C_mul_le _ _).trans b)
  by_contra! h
  have hz : (cancelTop d k p q).coeff (d+k) = 0 := by
    simp only [cancelTop, coeff_sub, coeff_C_mul, coeff_X_pow_mul]
    ring
  rw [← le_antisymm le h, coeff_natDegree, leadingCoeff_eq_zero] at hz
  rw [hz, natDegree_zero] at h
  omega

lemma cancel_dvd {p q : ℂ[X]} {d k : ℕ} (ep : p.natDegree = d) (hp : p ≠ 0) :
    p ∣ cancelTop d k p q ↔ p ∣ q := by
  have u : IsUnit (p.coeff d) := by
    rw [← ep, coeff_natDegree, isUnit_iff_ne_zero, ne_eq, leadingCoeff_eq_zero]
    exact hp
  have e : p ∣ C (q.coeff (d+k)) * (X^k * p) :=
    dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  exact (dvd_sub_left e).trans ((u.map (C : ℂ →+* ℂ[X])).dvd_mul_left)

/-- A polynomial multiple of the remainder on the locus where the divisor
has degree d. We use just its degree, vanishing and divisibility properties. -/
theorem PF.divide (hp : PF S p) (hq : PF S q) {d : ℕ} (hd : 0 < d) :
    ∃ r : A → ℂ[X], PF S r ∧ ∀ a, (p a).natDegree = d →
      (r a).natDegree < d ∧ ((r a) = 0 ↔ p a ∣ q a) ∧
      ∀ z : ℂ, (p a).eval z = 0 → ((r a).eval z = 0 ↔ (q a).eval z = 0) := by
  obtain ⟨n,hn⟩ := hq.deg
  have bound : ∀ a, (p a).natDegree = d → (q a).natDegree < d+n :=
    fun a _ => by have := hn a; omega
  clear hn
  induction n generalizing q with
  | zero =>
    refine ⟨q,hq,fun a ha => ⟨by simpa using bound a ha,⟨fun h => h.symm ▸ dvd_zero _,?_⟩,
      fun _ _ => Iff.rfl⟩⟩
    intro hv
    by_contra h
    have := natDegree_le_of_dvd hv h
    have := bound a ha
    omega
  | succ k ih =>
    let r (a : A) := cancelTop d k (p a) (q a)
    have hr : PF S r := ((PF.const (hp.coeff d)).mul hq).sub
      ((PF.const (hq.coeff (d+k))).mul ((PF.var.pow k).mul hp))
    have br : ∀ a, (p a).natDegree = d → (r a).natDegree < d+k := by
      intro a ha
      apply cancel_degree hd ha
      have := bound a ha
      omega
    obtain ⟨t,ht,e⟩ := ih hr br
    refine ⟨t,ht,?_⟩
    intro a ha
    have ne : p a ≠ 0 := by
      intro h
      rw [h,natDegree_zero] at ha
      omega
    obtain ⟨deg,dv,test⟩ := e a ha
    refine ⟨deg, dv.trans (cancel_dvd ha ne), ?_⟩
    intro z hz
    rw [test z hz]
    have u : (p a).coeff d ≠ 0 := by
      rw [← ha, coeff_natDegree, ne_eq, leadingCoeff_eq_zero]
      exact ne
    simp [r,cancelTop,hz,u]

/-- Detect a root outside one exceptional zero set. -/
theorem PF.hits (hp : PF S p) (hq : PF S q) {d : ℕ} (hd : 0 < d) :
    ∃ T, BD E₀ S T ∧ ∀ a, (p a).natDegree = d →
      (T a ↔ ∃ z, (p a).eval z = 0 ∧ (q a).eval z ≠ 0) := by
  obtain ⟨r,hr,e⟩ := hp.divide (hp.deriv.mul hq) hd
  refine ⟨_,hr.isZero.neg,?_⟩
  intro a ha
  have ne : p a ≠ 0 := by
    intro h
    rw [h,natDegree_zero] at ha
    omega
  rw [(e a ha).2.1, ← isRoot_of_isRoot_iff_dvd_derivative_mul ne]
  simp only [IsRoot.def, not_forall, exists_prop, ne_eq]

end

section

variable {A B E : Type} {S : (A → ℂ) → Prop} {R : (B → ℂ) → Prop}

variable {ι : Type} [Finite ι] {L : ι → A → ℂ[X]} {p q : A → ℂ[X]}

def rootsMeet (L : ι → A → ℂ[X]) (q : A → ℂ[X]) (a : A) : Prop :=
  ∃ z, (∀ i, (L i a).eval z = 0) ∧ (q a).eval z ≠ 0

/-- A nonzero polynomial vanishing at all common roots serves as a pivot.
An equation not divisible by the pivot produces a pivot of lower degree. -/
theorem pivotTest (hl : ∀ i, PF S (L i)) (hq : PF S q) (n : ℕ) (hp : PF S p) :
    ∃ T, BD E₀ S T ∧ ∀ a, p a ≠ 0 → (p a).natDegree ≤ n →
      (∀ z, (∀ i, (L i a).eval z = 0) → (p a).eval z = 0) →
      (T a ↔ rootsMeet L q a) := by
  classical
  induction n generalizing p with
  | zero =>
    refine ⟨_, BD.fls, ?_⟩
    intro a hn hd e
    refine iff_of_false (fun h => h) ?_
    rintro ⟨z,hz,_⟩
    have he := e z hz
    have eq := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hd)
    rw [eq, eval_C] at he
    exact hn (eq.trans (by simp [he]))
  | succ n ih =>
    obtain ⟨low,hlo,low_eq⟩ := ih hp
    obtain ⟨good,hg,hgood⟩ := hp.hits (E₀ := E₀) hq (Nat.succ_pos n)
    choose rem hrem red using fun i => hp.divide (hl i) (Nat.succ_pos n)
    choose T hT hte using fun i => ih (hrem i)
    have hz := BD.iAll (E₀ := E₀) (T := fun i a => rem i a = 0) (fun i => (hrem i).isZero)
    have hnz := BD.iEx (E₀ := E₀) (T := fun i a => rem i a ≠ 0 ∧ T i a)
      (fun i => (hrem i).isZero.neg.conj (hT i))
    have d := hp.degree (E₀ := E₀) (n+1)
    refine ⟨_, (d.neg.conj hlo).disj (d.conj ((hz.conj hg).disj hnz)), ?_⟩
    intro a hne hd inc
    by_cases he : (p a).natDegree = n+1
    · simp only [he, not_true_eq_false, false_and, false_or, true_and]
      have te (i : ι) (nr : rem i a ≠ 0) : T i a ↔ rootsMeet L q a := by
        apply hte i a nr (Nat.le_of_lt_succ (red i a he).1)
        intro z hz
        exact ((red i a he).2.2 z (inc z hz)).mpr (hz i)
      constructor
      · rintro (⟨hr,hit⟩ | ⟨i,hr,hit⟩)
        · obtain ⟨z,ez,nz⟩ := (hgood a he).mp hit
          refine ⟨z,fun i => ?_,nz⟩
          apply ((red i a he).2.2 z ez).mp
          simp [hr i]
        · exact (te i hr).mp hit
      · intro h
        by_cases hr : ∀ i, rem i a = 0
        · refine .inl ⟨hr,(hgood a he).mpr ?_⟩
          obtain ⟨z,hz,nz⟩ := h
          exact ⟨z,inc z hz,nz⟩
        · obtain ⟨i,hi⟩ := not_forall.mp hr
          exact .inr ⟨i,hi,(te i hi).mpr h⟩
    · simpa only [he, not_false_eq_true, true_and, false_and, or_false] using
        low_eq a hne (by omega) inc

/-- Pure-field projection by elementary univariate elimination. -/
theorem projectRoots (hl : ∀ i, PF S (L i)) (hq : PF S q) : BD E₀ S (rootsMeet L q) := by
  classical
  choose n hn using fun i => (hl i).deg
  choose T hT hte using fun i => pivotTest (E₀ := E₀) hl hq (n i) (hl i)
  have all := BD.iAll (E₀ := E₀) (T := fun i a => L i a = 0) (fun i => (hl i).isZero)
  have sel := BD.iEx (E₀ := E₀) (T := fun i a => L i a ≠ 0 ∧ T i a)
    (fun i => (hl i).isZero.neg.conj (hT i))
  apply ((all.conj hq.isZero.neg).disj sel).congr
  intro a
  have te (i : ι) (ne : L i a ≠ 0) : T i a ↔ rootsMeet L q a :=
    hte i a ne (hn i a) (fun _ e => e i)
  constructor
  · rintro (⟨zero,nz⟩ | ⟨i,ne,yes⟩)
    · have ex : ∃ z, (q a).eval z ≠ 0 := by
        by_contra! bad
        apply nz
        apply Polynomial.funext
        simpa using bad
      obtain ⟨z,hz⟩ := ex
      exact ⟨z,fun i => by simp [zero i],hz⟩
    · exact (te i ne).mp yes
  · intro hit
    by_cases zero : ∀ i, L i a = 0
    · refine .inl ⟨zero,?_⟩
      obtain ⟨z,_,nz⟩ := hit
      intro eq
      exact nz (by simp [eq])
    · obtain ⟨i,ne⟩ := not_forall.mp zero
      exact .inr ⟨i,ne,(te i ne).mpr hit⟩

end

section

variable {A B E : Type} {S : (A → ℂ) → Prop} {R : (B → ℂ) → Prop}

/-- A cell given by finitely many equalities and the nonvanishing of one product. -/
def Patch (S : (A → ℂ) → Prop) (J : A → ℂ → Prop) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (L : ι → A → ℂ[X]) (q : A → ℂ[X]),
    (∀ i, PF S (L i)) ∧ PF S q ∧
    ∀ a z, J a z ↔ (∀ i, (L i a).eval z = 0) ∧ (q a).eval z ≠ 0

variable {J : A → ℂ → Prop} {p : A → ℂ[X]}

theorem Patch.nonempty (h : Patch S J) : BD E₀ S (fun a => ∃ z, J a z) := by
  obtain ⟨ι,hi,L,q,hl,hq,e⟩ := h
  exact (projectRoots hl hq).congr fun a => exists_congr (fun z => (e a z).symm)

theorem Patch.pull (h : Patch S J) (m : B → A)
    (hm : ∀ x, S x → Expr R (fun b => x (m b))) :
    Patch R (fun b => J (m b)) := by
  obtain ⟨ι,hi,L,q,hl,hq,e⟩ := h
  exact ⟨ι,hi,fun i b => L i (m b), _, fun i => (hl i).pull m hm,hq.pull m hm,
    fun a => e (m a)⟩

theorem Patch.fst (h : Patch S J) (v : E → ℂ) : Patch (more S v) (fun b => J b.1) :=
  h.pull Prod.fst (fun x hx => .gen (.inr ⟨x,hx,rfl⟩))

theorem Patch.roots (h : PF S p) : Patch S (fun a z => (p a).eval z = 0) :=
  ⟨Unit, inferInstance, (fun _ => p), _, (fun _ => h),PF.one, fun a z => by simp⟩

theorem Patch.yes (h : Patch S J) (hp : PF S p) :
    Patch S (fun a z => J a z ∧ (p a).eval z = 0) := by
  obtain ⟨ι,hi,L,q,hl,hq,e⟩ := h
  refine ⟨Option ι, inferInstance, (fun t => t.elim p L), q, ?_, hq, ?_⟩
  · rintro (_|i)
    · exact hp
    · exact hl i
  · intro a z
    simp only [e, Option.forall, Option.elim_none, Option.elim_some]
    tauto

theorem Patch.no (h : Patch S J) (hp : PF S p) :
    Patch S (fun a z => J a z ∧ (p a).eval z ≠ 0) := by
  obtain ⟨ι,hi,L,q,hl,hq,e⟩ := h
  refine ⟨ι,hi,L,_,hl,hq.mul hp,?_⟩
  intro a z
  simp only [e,eval_mul,ne_eq,mul_eq_zero]
  tauto

/-- Bounded formulas displayed with one distinguished complex parameter. -/
inductive View (E₀ : Set ℂ) : {A : Type} → ((A → ℂ) → Prop) → (A → ℂ → Prop) → Prop
  | atom {A : Type} {S : (A → ℂ) → Prop} {p : A → ℂ[X]} :
      PF S p → View E₀ S (fun a z => (p a).eval z = 0)
  | neg {A : Type} {S : (A → ℂ) → Prop} {P} :
      View E₀ S P → View E₀ S (fun a z => ¬ P a z)
  | conj {A : Type} {S : (A → ℂ) → Prop} {P Q} :
      View E₀ S P → View E₀ S Q → View E₀ S (fun a z => P a z ∧ Q a z)
  | someD {A : Type} {S : (A → ℂ) → Prop} {P} :
      View E₀ (more S (point E₀)) P → View E₀ S (fun a z => ∃ u : ↥E₀, P (a,u) z)

lemma BD.view {P : B → Prop} (hP : BD E₀ R P) (g : A → ℂ → B)
    (h : ∀ x, R x → ∃ p : A → ℂ[X], PF S p ∧ ∀ a z, x (g a z) = (p a).eval z) :
    View E₀ S (fun a z => P (g a z)) := by
  induction hP generalizing A with
  | @atom _ _ f hf =>
    obtain ⟨p,hp,e⟩ := hf.poly g h
    simp only [e]
    exact .atom hp
  | neg _ ih => exact (ih g h).neg
  | conj _ _ ih jh => exact (ih g h).conj (jh g h)
  | someD _ ih =>
    refine .someD (ih (S := more S (point E₀)) (fun b z => (g b.1 z,b.2)) ?_)
    rintro _ (rfl | ⟨f,hf,rfl⟩)
    · exact ⟨_, PF.const (Expr.snd _ _), fun _ _ => by simp⟩
    · obtain ⟨p,hp,ep⟩ := h f hf
      exact ⟨_,hp.fst _,fun b => ep b.1⟩

lemma BD.distinguish {P : A × ℂ → Prop} (hP : BD E₀ (more S id) P) :
    View E₀ S (fun a z => P (a,z)) := by
  apply hP.view (fun a z => (a,z))
  rintro _ (rfl | ⟨f,hf,rfl⟩)
  · exact ⟨_, PF.var, fun _ _ => by simp⟩
  · exact ⟨_, PF.const (Expr.gen hf), fun _ _ => by simp⟩

end

section

variable {A B E : Type} {S : (A → ℂ) → Prop} {R : (B → ℂ) → Prop}

/-- Either a test splits the cell, allowing a smaller search for the target,
or the observed formula has the same truth value everywhere on the cell.
H is a promise, for example an upper bound on the size of the cell. -/
def Scan (E₀ : Set ℂ) (S : (A → ℂ) → Prop) (J P : A → ℂ → Prop) (T H : A → Prop) : Prop :=
  ∃ cut hit val : A → Prop, BD E₀ S cut ∧ BD E₀ S hit ∧ BD E₀ S val ∧
    ∀ a, H a → (cut a → (hit a ↔ T a)) ∧
      (¬ cut a → ∀ z, J a z → (P a z ↔ val a))

variable {J P Q : A → ℂ → Prop} {T H : A → Prop}

lemma Scan.neg (p : Scan E₀ S J P T H) :
    Scan E₀ S J (fun a z => ¬ P a z) T H := by
  obtain ⟨c,t,v,hc,ht,hv,e⟩ := p
  refine ⟨_,_,_,hc,ht,hv.neg,?_⟩
  intro a ha
  exact ⟨(e a ha).1,fun hn z h => not_congr ((e a ha).2 hn z h)⟩

lemma Scan.conj (p : Scan E₀ S J P T H) (q : Scan E₀ S J Q T H) :
    Scan E₀ S J (fun a z => P a z ∧ Q a z) T H := by
  obtain ⟨c,t,v,hc,ht,hv,e⟩ := p
  obtain ⟨d,u,w,hd,hu,hw,f⟩ := q
  refine ⟨_,_,_,hc.disj hd,(hc.conj ht).disj (hd.conj hu),hv.conj hw,?_⟩
  intro a ha
  constructor
  · intro h
    constructor
    · rintro (⟨r,s⟩|⟨r,s⟩)
      · exact ((e a ha).1 r).mp s
      · exact ((f a ha).1 r).mp s
    · intro t0
      rcases h with r|r
      · exact .inl ⟨r, ((e a ha).1 r).mpr t0⟩
      · exact .inr ⟨r, ((f a ha).1 r).mpr t0⟩
  · intro h z hz
    exact and_congr ((e a ha).2 (fun h0 => h (.inl h0)) z hz)
      ((f a ha).2 (fun h0 => h (.inr h0)) z hz)

lemma Scan.someD {P : A × ↥E₀ → ℂ → Prop}
    (p : Scan E₀ (more S (point E₀)) (fun b => J b.1) P (fun b => T b.1) (fun b => H b.1)) :
    Scan E₀ S J (fun a z => ∃ u, P (a,u) z) T H := by
  obtain ⟨c,t,v,hc,ht,hv,e⟩ := p
  refine ⟨_,_,_,hc.someD,(hc.conj ht).someD,hv.someD,?_⟩
  intro a ha
  constructor
  · rintro ⟨u,hu⟩
    constructor
    · rintro ⟨m,hm,hmt⟩
      exact ((e (a,m) ha).1 hm).mp hmt
    · intro h
      exact ⟨u,hu,((e (a,u) ha).1 hu).mpr h⟩
  · intro h z hz
    exact exists_congr (fun u => (e (a,u) ha).2 (fun hu => h ⟨u,hu⟩) z hz)

theorem View.scan (v : View E₀ S P)
    (atom : ∀ {B : Type} {R : (B → ℂ) → Prop} (m : B → A),
      (∀ x, S x → Expr R (fun b => x (m b))) →
      ∀ p : B → ℂ[X], PF R p →
        Scan E₀ R (fun b => J (m b)) (fun b z => (p b).eval z = 0)
          (fun b => T (m b)) (fun b => H (m b))) :
    Scan E₀ S J P T H := by
  induction v with
  | atom e => exact atom id (fun _ h => Expr.gen h) _ e
  | neg _ ih => exact (ih atom).neg
  | conj _ _ ih jh => exact (ih atom).conj (jh atom)
  | someD _ ih =>
    apply Scan.someD
    apply ih
    intro B R m hm
    exact atom (fun b => (m b).1) (fun x hx => hm _ (.inr ⟨x,hx,rfl⟩))

end

section

variable {A B E : Type} {S : (A → ℂ) → Prop} {R : (B → ℂ) → Prop}

variable {J P : A → ℂ → Prop}

lemma View.pull (v : View E₀ S P) (m : B → A)
    (h : ∀ x, S x → Expr R (fun b => x (m b))) : View E₀ R (fun b => P (m b)) := by
  induction v generalizing B with
  | atom e => exact .atom (e.pull m h)
  | neg _ ih => exact (ih m h).neg
  | conj _ _ ih jh => exact (ih m h).conj (jh m h)
  | someD _ ih =>
    refine .someD (ih (B := B × ↥E₀) (R := more R (point E₀)) (fun b => (m b.1,b.2)) ?_)
    rintro _ (rfl | ⟨f,hf,rfl⟩)
    · exact Expr.snd _ _
    · exact (h _ hf).fst _

def Few (n : ℕ) (U : ℂ → Prop) : Prop :=
  {z | U z}.Finite ∧ {z | U z}.ncard ≤ n

lemma Few.shrink {n : ℕ} {U V : ℂ → Prop} (h : Few (n+1) U)
    (w : ∃ z, U z ∧ ¬ V z) : Few n (fun z => U z ∧ V z) := by
  have sub : {z | U z ∧ V z} ⊆ {z | U z} := fun _ e => e.1
  obtain ⟨z,hz,hn⟩ := w
  have lt := Set.ncard_lt_ncard (s := {z | U z ∧ V z})
    (t := {z | U z}) ⟨sub,fun back => hn (back hz).2⟩ h.1
  exact ⟨h.1.subset sub, Nat.le_of_lt_succ (lt.trans_le h.2)⟩

lemma few_roots {p : ℂ[X]} {n : ℕ} (h : p ≠ 0) (d : p.natDegree ≤ n) :
    Few n (fun z => p.eval z = 0) := by
  classical
  refine ⟨finite_setOfPred_isRoot h,?_⟩
  have eq : {z | p.eval z = 0} = (p.roots.toFinset : Set ℂ) := by
    ext z
    simp [mem_roots h, IsRoot.def]
  rw [eq,Set.ncard_coe_finset]
  exact p.roots.toFinset_card_le.trans ((card_roots' p).trans d)

/-- If every cell being queried has at most n points, search it with bounded
quantifiers. A nonconstant atom cuts it into two strictly smaller cells. -/
theorem View.cell (n : ℕ) (v : View E₀ S P) (ch : Patch S J) :
    ∃ T, BD E₀ S T ∧ ∀ a, Few n (J a) →
      (T a ↔ ∃ z, J a z ∧ P a z) := by
  classical
  induction n generalizing A with
  | zero =>
    refine ⟨_,BD.fls,?_⟩
    intro a ha
    refine iff_of_false (fun h => h) ?_
    rintro ⟨z,hz,_⟩
    exact (not_lt_of_ge ha.2) ((Set.ncard_pos ha.1).mpr ⟨z,hz⟩)
  | succ n ih =>
    have sc : Scan E₀ S J P (fun a => ∃ z, J a z ∧ P a z) (fun a => Few (n+1) (J a)) := by
      apply v.scan
      intro B R m hm p hp
      have jy := (ch.pull m hm).yes hp
      have jn := (ch.pull m hm).no hp
      obtain ⟨Y,hY,eY⟩ := ih (v.pull m hm) jy
      obtain ⟨N,hN,eN⟩ := ih (v.pull m hm) jn
      refine ⟨_,_,_,jy.nonempty.conj jn.nonempty,hY.disj hN,jy.nonempty,?_⟩
      intro a ha
      constructor
      · rintro ⟨⟨u,hu,eu⟩,⟨w,hw,ew⟩⟩
        have byes := ha.shrink (V := fun z => (p a).eval z = 0) ⟨w,hw,ew⟩
        have bno := ha.shrink (V := fun z => (p a).eval z ≠ 0) ⟨u,hu,fun h => h eu⟩
        rw [eY a byes,eN a bno]
        constructor
        · rintro (⟨z,⟨hz,_⟩,h⟩ | ⟨z,⟨hz,_⟩,h⟩) <;> exact ⟨z,hz,h⟩
        · rintro ⟨z,hz,h⟩
          by_cases e : (p a).eval z = 0
          · exact .inl ⟨z,⟨hz,e⟩,h⟩
          · exact .inr ⟨z,⟨hz,e⟩,h⟩
      · intro none z hz
        exact ⟨fun e => ⟨z,hz,e⟩,fun h => Classical.byContradiction fun ne => none ⟨h,z,hz,ne⟩⟩
    obtain ⟨cut,hit,val,hc,hh,hv,e⟩ := sc
    refine ⟨_, (hc.conj hh).disj (hc.neg.conj (ch.nonempty.conj hv)), ?_⟩
    intro a ha
    by_cases c : cut a
    · simpa only [c, true_and, not_true_eq_false, false_and, or_false] using (e a ha).1 c
    · simp only [c, not_false_eq_true, false_and, true_and, false_or]
      constructor
      · rintro ⟨⟨z,hz⟩,u⟩
        exact ⟨z,hz,((e a ha).2 c z hz).mpr u⟩
      · rintro ⟨z,hz,h⟩
        exact ⟨⟨z,hz⟩,((e a ha).2 c z hz).mp h⟩

end

section

variable {A B E : Type} {S : (A → ℂ) → Prop} {R : (B → ℂ) → Prop}

variable {P Q V : A → ℂ → Prop}

/-- Outside a countable set of exceptions the observed formula has the
value G. A second test H detects a target witness on an exceptional fibre. -/
def Survey (E₀ : Set ℂ) (S : (A → ℂ) → Prop) (P V : A → ℂ → Prop) : Prop :=
  ∃ G H : A → Prop, BD E₀ S G ∧ BD E₀ S H ∧
    ∀ a, {z | ¬(P a z ↔ G a)}.Countable ∧ (H a → ∃ z, V a z) ∧
      (∀ z, V a z → ¬ (P a z ↔ G a) → H a)

lemma Survey.neg (p : Survey E₀ S P V) : Survey E₀ S (fun a z => ¬ P a z) V := by
  obtain ⟨G,H,g,h,e⟩ := p
  refine ⟨_,_,g.neg,h,?_⟩
  intro a
  obtain ⟨small,hit,bad⟩ := e a
  exact ⟨small.mono (fun _ u eq => u (not_congr eq)), hit,
    fun z v u => bad z v (fun eq => u (not_congr eq))⟩

lemma Survey.conj (p : Survey E₀ S P V) (q : Survey E₀ S Q V) :
    Survey E₀ S (fun a z => P a z ∧ Q a z) V := by
  obtain ⟨G,H,g,h,e⟩ := p
  obtain ⟨I,K,i,k,f⟩ := q
  refine ⟨_,_,g.conj i,h.disj k,?_⟩
  intro a
  obtain ⟨sp,hp,bp⟩ := e a
  obtain ⟨sq,hq,bq⟩ := f a
  have bad (z : ℂ) (b : ¬ (P a z ∧ Q a z ↔ G a ∧ I a)) :
      ¬ (P a z ↔ G a) ∨ ¬ (Q a z ↔ I a) := by
    by_cases u : P a z ↔ G a
    · exact .inr (fun v => b (and_congr u v))
    · exact .inl u
  refine ⟨(sp.union sq).mono (fun z => bad z),fun e => e.elim hp hq,?_⟩
  intro z v b
  exact (bad z b).imp (bp z v) (bq z v)

lemma Survey.someD [Countable ↥E₀] {P : A × ↥E₀ → ℂ → Prop}
    (p : Survey E₀ (more S (point E₀)) P (fun b => V b.1)) :
    Survey E₀ S (fun a z => ∃ u, P (a,u) z) V := by
  classical
  obtain ⟨G,H,g,h,e⟩ := p
  refine ⟨_,_,g.someD,h.someD,?_⟩
  intro a
  have bad (z : ℂ) (b : ¬ ((∃ u, P (a,u) z) ↔ ∃ u, G (a,u))) :
      ∃ u, ¬ (P (a,u) z ↔ G (a,u)) := by
    by_contra! eq
    exact b (exists_congr eq)
  have sp : (⋃ u : ↥E₀, {z | ¬ (P (a,u) z ↔ G (a,u))}).Countable :=
    Set.countable_iUnion (fun u => (e (a,u)).1)
  refine ⟨sp.mono (fun z hz => Set.mem_iUnion.mpr (bad z hz)),?_,?_⟩
  · rintro ⟨u,hu⟩
    exact (e (a,u)).2.1 hu
  · intro z v b
    obtain ⟨u,hu⟩ := bad z b
    exact ⟨u,(e (a,u)).2.2 z v hu⟩

theorem View.survey [Countable ↥E₀] (p : View E₀ S P) (v : View E₀ S V) : Survey E₀ S P V := by
  classical
  induction p with
  | @atom A S q hq =>
    obtain ⟨n,hn⟩ := hq.deg
    obtain ⟨T,hT,eT⟩ := v.cell n (Patch.roots hq)
    refine ⟨_,_,hq.isZero,hq.isZero.neg.conj hT,?_⟩
    intro a
    constructor
    · by_cases he : q a = 0
      · simp [he]
      · apply (few_roots he (hn a)).1.countable.mono
        intro z b
        exact Classical.byContradiction (fun hn => b (iff_of_false hn he))
    constructor
    · rintro ⟨he,t⟩
      obtain ⟨z,_,vz⟩ := (eT a (few_roots he (hn a))).mp t
      exact ⟨z,vz⟩
    · intro z vz b
      have he : q a ≠ 0 := by
        intro he
        apply b
        simp [he]
      refine ⟨he,(eT a (few_roots he (hn a))).mpr ⟨z,?_,vz⟩⟩
      exact Classical.byContradiction (fun h => b (iff_of_false h he))
  | neg _ ih => exact (ih v).neg
  | conj _ _ ih jh => exact (ih v).conj (jh v)
  | someD _ ih =>
    apply Survey.someD
    exact ih (v.pull Prod.fst (fun x hx => Expr.gen (.inr ⟨x,hx,rfl⟩)))

theorem View.project [Countable ↥E₀] (p : View E₀ S P) : BD E₀ S (fun a => ∃ z, P a z) := by
  classical
  obtain ⟨G,H,g,h,e⟩ := p.survey p
  apply (g.disj h).congr
  intro a
  obtain ⟨small,hit,bad⟩ := e a
  constructor
  · rintro (ga|ha)
    · by_contra! no
      apply not_countable_complex
      apply small.mono
      intro z _
      exact fun eq => no z (eq.mpr ga)
    · exact hit ha
  · rintro ⟨z,hz⟩
    by_cases ga : G a
    · exact .inl ga
    · exact .inr (bad z hz (fun eq => ga (eq.mp hz)))

lemma BD.someC [Countable ↥E₀] {P : A × ℂ → Prop} (p : BD E₀ (more S id) P) :
    BD E₀ S (fun a => ∃ z : ℂ, P (a,z)) :=
  p.distinguish.project

end

section

variable {A B E : Type} {S : (A → ℂ) → Prop} {R : (B → ℂ) → Prop}

variable {ι : Type} {n : ℕ}

lemma BD.eq {f g : A → ℂ} (hf : Expr S f) (hg : Expr S g) :
    BD E₀ S (fun a => f a = g a) :=
  (BD.atom (hf.sub hg)).congr fun _ => sub_eq_zero

lemma BD.imp {P Q : A → Prop} (p : BD E₀ S P) (q : BD E₀ S Q) :
    BD E₀ S (fun a => P a → Q a) :=
  (p.neg.disj q).congr fun _ => by tauto

lemma BD.allC [Countable ↥E₀] {P : A × ℂ → Prop} (p : BD E₀ (more S id) P) :
    BD E₀ S (fun a => ∀ z, P (a,z)) :=
  p.neg.someC.neg.congr fun _ => by simp

lemma BD.membership {f : A → ℂ} (hf : Expr S f) :
    BD E₀ S (fun a => f a ∈ E₀) := by
  apply (BD.eq (hf.fst (point E₀)) (Expr.snd S (point E₀))).someD.congr
  intro a
  constructor
  · rintro ⟨u,e⟩
    change f a = u.val at e
    exact e.symm ▸ u.property
  · intro h
    exact ⟨⟨f a,h⟩,rfl⟩

lemma ambientTerm (E₀ : Set ℂ) (t : expandedLanguage.Term ι) (v : A → ι → ℂ)
    (hv : ∀ i, Expr S (fun a => v a i)) :
    Expr S (fun a => @Language.Term.realize expandedLanguage ℂ (ambientModel E₀) _ (v a) t) := by
  cases t with
  | var i => exact hv i
  | func f _ => exact nomatch f

lemma ambientRel (r : ExpandedRelation n) (v : A → Fin n → ℂ)
    (h : ∀ i, Expr S (fun a => v a i)) :
    BD E₀ S (fun a => @Language.Structure.RelMap expandedLanguage ℂ (ambientModel E₀) _ r (v a)) := by
  cases r with
  | powers => exact BD.membership (h 0)
  | arithmetic r =>
    cases r with
    | add => exact BD.eq ((h 0).add (h 1)) (h 2)
    | mul => exact BD.eq ((h 0).mul (h 1)) (h 2)

lemma termsOnSum (E₀ : Set ℂ) (t : expandedLanguage.Term (ι ⊕ Fin n))
    {v : A → ι → ℂ} {w : A → Fin n → ℂ}
    (hv : ∀ i, Expr S (fun a => v a i)) (hw : ∀ j, Expr S (fun a => w a j)) :
    Expr S (fun a => @Language.Term.realize expandedLanguage ℂ (ambientModel E₀) _ (Sum.elim (v a) (w a)) t) := by
  apply ambientTerm E₀
  rintro (i|j)
  · exact hv i
  · exact hw j

theorem ambient [Countable ↥E₀] (φ : expandedLanguage.BoundedFormula ι n)
    (v : A → ι → ℂ) (w : A → Fin n → ℂ)
    (hv : ∀ i, Expr S (fun a => v a i)) (hw : ∀ j, Expr S (fun a => w a j)) :
    BD E₀ S (fun a => @Language.BoundedFormula.Realize expandedLanguage ℂ (ambientModel E₀) _ _ φ (v a) (w a)) := by
  induction φ generalizing A with
  | falsum => exact BD.fls
  | equal t u => exact BD.eq (termsOnSum E₀ t hv hw) (termsOnSum E₀ u hv hw)
  | rel r ts =>
    exact ambientRel r (fun a i => @Language.Term.realize expandedLanguage ℂ (ambientModel E₀) _ (Sum.elim (v a) (w a)) (ts i))
      (fun i => termsOnSum E₀ (ts i) hv hw)
  | imp _ _ ih jh => exact (ih v w hv hw).imp (jh v w hv hw)
  | @all k θ ih =>
    refine BD.allC (ih (S := more S id) (fun a => v a.1)
      (fun a : A × ℂ => Fin.snoc (w a.1) a.2) (fun i => (hv i).fst id) ?_)
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [Fin.snoc_last]
      exact Expr.snd S id
    · simp only [Fin.snoc_castSucc]
      exact (hw i).fst id

/-- In the graph language every formula over a countable predicate has bounded semantics. -/
theorem bounded (E₀ : Set ℂ) (h : E₀.Countable) (φ : expandedLanguage.Formula ι) :
    BD E₀ (fun f => ∃ i, f = (fun v : ι → ℂ => v i))
      (fun v => @Language.Formula.Realize expandedLanguage ℂ (ambientModel E₀) ι φ v) :=
  letI : Countable ↥E₀ := h.to_subtype
  (ambient (E₀ := E₀) (S := fun f => ∃ i, f = (fun v : ι → ℂ => v i))
      φ id (fun _ => default) (fun i => Expr.gen ⟨i,rfl⟩) (fun j => Fin.elim0 j)).congr
    (fun v => iff_of_eq (congrArg
      (fun w => @Language.BoundedFormula.Realize expandedLanguage ℂ (ambientModel E₀) _ _ φ v w)
      (Subsingleton.elim _ _)))

abbrev D := ↥powersOfTwo

def dv (u : D) : ℂ := u.val

instance : Countable D := (Set.countable_range (fun n : ℕ => (2:ℂ)^n)).to_subtype

def coords (ι : Type) : ((ι → D) → ℂ) → Prop :=
  fun f => ∃ i, f = (fun v => dv (v i))

theorem traceBounded (φ : expandedLanguage.Formula ι) :
    BD powersOfTwo (coords ι) (fun v => φ.Realize (fun i => dv (v i))) :=
  (ambient (E₀ := powersOfTwo) (S := coords ι) φ (fun v i => dv (v i)) (fun _ => default)
    (fun i => Expr.gen ⟨i,rfl⟩) (fun j => Fin.elim0 j)).congr (fun v => by
      unfold FirstOrder.Language.Formula.Realize
      rw [iff_eq_eq]
      congr 1
      exact Subsingleton.elim _ _)

end

section

variable {A B E : Type} {S : (A → ℂ) → Prop} {R : (B → ℂ) → Prop}

open FirstOrder.Language

variable {ι κ μ : Type}

/-- Parameter-free definability using just the two ternary graphs on D. -/
def Ar (P : (ι → D) → Prop) : Prop :=
  ∃ ψ : arithmeticLanguage.Formula ι, ∀ v : ι → D, ψ.Realize v ↔ P v

end

end DyadicTrace

end
