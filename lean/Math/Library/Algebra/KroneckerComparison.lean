module

public import Math.Library.NumberTheory.RadixComparison
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Ring.Subsemiring.Basic

/-!
# Mixed-radix comparison of multivariate polynomials

Variables have independent widths. Two evaluations at geometric weights
and an upper bound on the total mass certify every coefficient inequality
at once. The bound permits arbitrary finite dimension, including zero.
-/

@[expose] public section

namespace KroneckerComparison

open Finset MvPolynomial RadixComparison

abbrev Vector (n : ℕ) := Fin n → ℕ
abbrev Exponent (n : ℕ) := Fin n →₀ ℕ
abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℕ

variable {n : ℕ}

def slots (r : Vector n) := ∏ i, r i

def place : {n : ℕ} → Vector n → Vector n
  | 0, _ => fun i => i.elim0
  | n+1, r => Fin.cons 1 (fun i : Fin n => r 0 * place (fun j => r j.succ) i)

def index (r d : Vector n) := ∑ i, place r i * d i

lemma index_cons (r d : Vector (n+1)) :
    index r d = d 0 + r 0 * index (fun j : Fin n => r j.succ) (fun j => d j.succ) := by
  unfold index
  rw [Fin.sum_univ_succ]
  simp only [place,Fin.cons_zero,one_mul,Fin.cons_succ,mul_assoc,mul_sum]

lemma slot_lt {r d : Vector n} (h : ∀ i, d i < r i) : index r d < slots r := by
  induction n with
  | zero => simp [index,slots]
  | succ n ih =>
    have u := ih (r:=fun i => r i.succ) (d:=fun i => d i.succ) (fun i => h i.succ)
    have v := Nat.mul_le_mul_left (r 0) u
    rw [slots] at v
    rw [slots,Fin.prod_univ_succ,index_cons]
    have e := h 0
    rw [Nat.mul_succ] at v
    omega

lemma pair_eq {a b c d m : ℕ} (ha : a < m) (hc : c < m)
    (e : a+m*b = c+m*d) : a = c ∧ b = d := by
  have v := congrArg (· % m) e
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hc] at v
  rw [v] at e
  exact ⟨v,Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel e)⟩

lemma decode {r d e : Vector n} (h : ∀ i, d i < r i) (g : ∀ i, e i < r i)
    (w : index r d = index r e) : d = e := by
  induction n with
  | zero => funext i; exact i.elim0
  | succ n ih =>
    rw [index_cons,index_cons] at w
    obtain ⟨a,b⟩ := pair_eq (h 0) (g 0) w
    have t := ih (r:=fun i => r i.succ) (d:=fun i => d i.succ) (e:=fun i => e i.succ)
      (fun i => h i.succ) (fun i => g i.succ) b
    funext i
    exact Fin.cases a (fun j => congrFun t j) i

def position (r : Vector n) (d : Exponent n) := index r d

lemma distinct {r : Vector n} {s : Finset (Exponent n)} (h : ∀ d ∈ s, ∀ i, d i < r i) :
    Set.InjOn (position r) s := by
  intro m hm t ht e
  exact Finsupp.ext (congrFun (decode (d:=m) (e:=t) (h m hm) (h t ht) e))

lemma single_pow (B : ℕ) (r : Vector n) (d : Exponent n) :
    ∏ i, (B ^ place r i) ^ d i = B ^ position r d := by
  simp only [← pow_mul,position,index,Finset.prod_pow_eq_pow_sum]

lemma full_sum {R : Type} [CommSemiring R] (v : Fin n → R) (p : Poly n)
    {s : Finset (Exponent n)} (h : p.support ⊆ s) :
    eval₂Hom (Nat.castRingHom R) v p = ∑ m ∈ s, ((p.coeff m : ℕ) : R) * ∏ i, v i ^ m i := by
  change eval₂ (Nat.castRingHom R) v p = _
  rw [eval₂_eq']
  change (∑ m ∈ p.support, ((p.coeff m : ℕ) : R) * ∏ i, v i ^ m i) = _
  apply sum_subset h
  intro m _ nm
  rw [notMem_support_iff.mp nm,Nat.cast_zero,zero_mul]

lemma packed_value (B : ℕ) (r : Vector n) (p : Poly n)
    {s : Finset (Exponent n)} (h : p.support ⊆ s) :
    eval (fun i => B ^ place r i) p = ∑ m ∈ s, p.coeff m * B ^ position r m := by
  rw [eval_eq']
  simp only [single_pow]
  apply sum_subset h
  intro m _ nm
  rw [notMem_support_iff.mp nm,zero_mul]

lemma volume (p : Poly n) {s : Finset (Exponent n)} (h : p.support ⊆ s) :
    eval (fun _ => 1) p = ∑ m ∈ s, p.coeff m := by
  simpa only [one_pow,mul_one] using packed_value 1 (fun _ => 1) p h

def fits (r : Vector n) (p : Poly n) := ∀ i, p.degreeOf i < r i

theorem compare {r : Vector n} {p q : Poly n} {b : ℕ}
    (hp : fits r p) (hq : fits r q)
    (vp : eval (fun _ => 1) p < 2^b) (vq : eval (fun _ => 1) q < 2^b)
    (ord : eval (fun i => (2^(b+1)) ^ place r i) q ≤
      eval (fun i => (2^(b+1)) ^ place r i) p)
    (test : (eval (fun i => (2^(b+1)) ^ place r i) p -
      eval (fun i => (2^(b+1)) ^ place r i) q) &&& flags b (slots r) = 0)
    (m : Exponent n) : q.coeff m ≤ p.coeff m := by
  let s := p.support ∪ q.support
  have ap : p.support ⊆ s := subset_union_left
  have aq : q.support ⊆ s := subset_union_right
  by_cases w : m ∈ s
  · have ok : ∀ d ∈ s, ∀ i, d i < r i := by
      intro d hd i
      rcases mem_union.mp hd with u|u
      · exact (monomial_le_degreeOf i u).trans_lt (hp i)
      · exact (monomial_le_degreeOf i u).trans_lt (hq i)
    rw [volume _ ap] at vp
    rw [volume _ aq] at vq
    rw [packed_value _ r q aq,packed_value _ r p ap] at ord
    rw [packed_value _ r q aq,packed_value _ r p ap] at test
    exact RadixComparison.coeff_le (b:=b) (L:=slots r) (p:=p.coeff) (q:=q.coeff)
      (distinct ok) (fun i hi => slot_lt (ok i hi)) vp vq ord test w
  · rw [notMem_support_iff.mp (fun hh => w (aq hh))]
    exact Nat.zero_le _

end KroneckerComparison
