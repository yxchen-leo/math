module

public import Math.Library.Algebra.KroneckerComparison

/-!
# Signed arithmetic expressions for exact coefficient checks

Evaluate an expression over two copies of the natural numbers to avoid
truncating subtraction. A passing test certifies nonnegative coefficients
and membership in any specified subsemiring after substitution.
-/

@[expose] public section
open Finset


namespace KroneckerComparison
open MvPolynomial RadixComparison
variable {d : ℕ}

inductive Expr (d : ℕ) where
  | num : ℕ → Expr d
  | var : Fin d → Expr d
  | plus : Expr d → Expr d → Expr d
  | diff : Expr d → Expr d → Expr d
  | times : Expr d → Expr d → Expr d

namespace Expr
instance (a : ℕ) : OfNat (Expr d) a := ⟨num a⟩
instance : Add (Expr d) := ⟨plus⟩
instance : Sub (Expr d) := ⟨diff⟩
instance : Mul (Expr d) := ⟨times⟩

def power (x : Expr d) : ℕ → Expr d
  | 0 => num 1
  | n+1 => times (power x n) x

instance : Pow (Expr d) ℕ := ⟨power⟩

def bound (i : Fin d) : Expr d → ℕ
  | num _ => 0
  | var j => if i = j then 1 else 0
  | plus x y | diff x y => max (bound i x) (bound i y)
  | times x y => bound i x + bound i y

def parts {R : Type} [CommSemiring R] (c : ℕ → R) (v : Fin d → R) : Expr d → R × R
  | num n => (c n,0)
  | var j => (v j,0)
  | plus x y =>
    let a := parts c v x
    let b := parts c v y
    (a.1+b.1,a.2+b.2)
  | diff x y =>
    let a := parts c v x
    let b := parts c v y
    (a.1+b.2,a.2+b.1)
  | times x y =>
    let a := parts c v x
    let b := parts c v y
    (a.1*b.1+a.2*b.2,a.1*b.2+a.2*b.1)

noncomputable def pair (e : Expr d) : Poly d × Poly d := parts C X e

lemma deg (i : Fin d) (e : Expr d) :
    (pair e).1.degreeOf i ≤ bound i e ∧ (pair e).2.degreeOf i ≤ bound i e := by
  unfold pair
  induction e with
  | num n => simp only [parts,bound,degreeOf_C,degreeOf_zero,le_refl,and_self]
  | var j => simp [parts,bound,degreeOf_X]
  | plus a b ha hb =>
    simp only [parts,bound]
    exact ⟨(degreeOf_add_le _ _ _).trans (max_le_max ha.1 hb.1),
      (degreeOf_add_le _ _ _).trans (max_le_max ha.2 hb.2)⟩
  | diff a b ha hb =>
    simp only [parts,bound]
    exact ⟨(degreeOf_add_le _ _ _).trans (max_le_max ha.1 hb.2),
      (degreeOf_add_le _ _ _).trans (max_le_max ha.2 hb.1)⟩
  | times a b ha hb =>
    simp only [parts,bound]
    constructor
    · exact (degreeOf_add_le _ _ _).trans (max_le
        ((degreeOf_mul_le _ _ _).trans (Nat.add_le_add ha.1 hb.1))
        ((degreeOf_mul_le _ _ _).trans (Nat.add_le_add ha.2 hb.2)))
    · exact (degreeOf_add_le _ _ _).trans (max_le
        ((degreeOf_mul_le _ _ _).trans (Nat.add_le_add ha.1 hb.2))
        ((degreeOf_mul_le _ _ _).trans (Nat.add_le_add ha.2 hb.1)))

lemma pair_eval (e : Expr d) (v : Vector d) :
    eval v (pair e).1 = (parts id v e).1 ∧ eval v (pair e).2 = (parts id v e).2 := by
  unfold pair
  induction e with
  | num n => simp [parts]
  | var j => simp [parts]
  | plus a b ha hb | diff a b ha hb | times a b ha hb =>
    simp only [parts,map_add,map_mul,ha.1,ha.2,hb.1,hb.2,and_self]

variable {R : Type} [CommRing R]

def val (v : Fin d → R) : Expr d → R
  | num n => (n:R)
  | var j => v j
  | plus a b => val v a + val v b
  | diff a b => val v a - val v b
  | times a b => val v a * val v b

lemma val_pair (v : Fin d → R) (e : Expr d) : val v e =
    eval₂Hom (Nat.castRingHom R) v (pair e).1 -
    eval₂Hom (Nat.castRingHom R) v (pair e).2 := by
  unfold pair
  induction e with
  | num n =>
    simp only [val, parts, eval₂Hom_C, map_zero, sub_zero]
    rfl
  | var j => simp only [val,parts,eval₂Hom_X',map_zero,sub_zero]
  | plus a b ha hb | diff a b ha hb | times a b ha hb =>
    simp only [val,parts,map_add,map_mul,ha,hb]
    ring

def width (e : Expr d) : Vector d := fun i => bound i e + 1

/-- All operations of the closed test reduce on natural numbers. -/
def check (e : Expr d) (b : ℕ) : Bool :=
  let r := width e
  let mass := parts id (fun _ => 1) e
  let x := parts id (fun i => (2^(b+1)) ^ place r i) e
  decide (mass.1 < 2^b) && decide (mass.2 < 2^b) && decide (x.2 ≤ x.1) &&
    ((x.1-x.2) &&& flags b (slots r) == 0)

lemma check_ok {e : Expr d} {b : ℕ} (p : check e b = true) (m : Exponent d) :
    (pair e).2.coeff m ≤ (pair e).1.coeff m := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at p
  have h := pair_eval e (fun _ => 1)
  have w := pair_eval e (fun i => (2^(b+1)) ^ place (width e) i)
  apply compare (r:=width e) (b:=b) _ _ _ _ _ _ m
  · exact fun i => Nat.lt_succ_of_le (deg i e).1
  · exact fun i => Nat.lt_succ_of_le (deg i e).2
  · rw [h.1]; exact p.1.1.1
  · rw [h.2]; exact p.1.1.2
  · rw [w.1,w.2]; exact p.1.2
  · rw [w.1,w.2]; exact p.2

end Expr
end KroneckerComparison



namespace KroneckerComparison
open MvPolynomial RadixComparison
variable {d : ℕ}
namespace Expr

variable {R : Type} [CommRing R]

theorem valid (S : Subsemiring R) (v : Fin d → R) (hv : ∀ i, v i ∈ S)
    {e : Expr d} {b : ℕ} (p : check e b = true) : val v e ∈ S := by
  let s := (pair e).1.support ∪ (pair e).2.support
  have h : (pair e).1.support ⊆ s := subset_union_left
  have k : (pair e).2.support ⊆ s := subset_union_right
  rw [val_pair,full_sum _ _ h,full_sum _ _ k,← sum_sub_distrib]
  apply S.sum_mem
  intro m _
  rw [← sub_mul,← Nat.cast_sub (check_ok p m)]
  exact S.mul_mem (natCast_mem S _) (S.prod_mem fun i _ => S.pow_mem (hv i) _)

lemma val_num (v : Fin d → R) (n : ℕ) : val v (num n) = (n : R) := by rw [val]

lemma val_var (v : Fin d → R) (j : Fin d) : val v (var j) = v j := by rw [val]

lemma val_add (v : Fin d → R) (a b : Expr d) :
    val v (a+b) = val v a + val v b := by rfl

lemma val_sub (v : Fin d → R) (a b : Expr d) :
    val v (a-b) = val v a - val v b := by rfl

lemma val_mul (v : Fin d → R) (a b : Expr d) :
    val v (a*b) = val v a * val v b := by rfl

lemma val_pow (v : Fin d → R) (a : Expr d) (n : ℕ) :
    val v (a^n) = val v a ^ n := by
  induction n with
  | zero => change val v (num 1) = _; rw [val,Nat.cast_one,pow_zero]
  | succ n ih =>
    change val v (a^n*a) = _
    rw [val_mul,ih,pow_succ]

end Expr
end KroneckerComparison
