module

public import Math.Analysis.SkewHilbert.SignMatrix
public import Mathlib.Tactic.LinearCombination

/-! # Reading a Gaussian-integer row and its first residual -/

@[expose] public section
noncomputable section
namespace HilbertEdge.FiniteSigns
open Matrix Complex
open scoped ComplexConjugate

variable {n D L : ℕ}

def embed (z : G) : ℂ := z.1 + z.2*I
def digit (l : List G) (j : ℕ) := l[j]?.getD (0,0)
def vector (l : List G) (n : ℕ) (i : Fin n) := embed (digit l i.val)

theorem embed_zero : embed (0,0) = 0 := by simp [embed]

theorem digits_cons (z : G) (l : List G) (j : ℕ) :
    digit (z::l) (j+1) = digit l j := by simp [digit]

theorem zrev (l : List G) (hl : l.length = n) (i : Fin n) :
    digit l.reverse i.val = digit l i.rev.val := by
  have h : i.val < l.length := hl.symm ▸ i.isLt
  unfold digit
  rw [List.getElem?_reverse h,hl,Fin.val_rev,show n-1-i.val = n-(i.val+1) by omega]

theorem first_flux (L : ℕ) (l : List G) (hl : l.length = n) (j : ℕ) :
    embed (flux L j l) =
    ∑ i : Fin n, (I*((L/(j+i.val):ℕ):ℂ)) * vector l n i := by
  induction n generalizing l j with
  | zero =>
    have := List.length_eq_zero_iff.mp hl
    subst l
    simp [flux,embed_zero]
  | succ n ih =>
    cases l with
    | nil => simp at hl
    | cons z l =>
      simp only [List.length_cons,Nat.succ.injEq] at hl
      have step : embed (flux L j (z::l)) =
          embed (flux L (j+1) l) + I*((L/j:ℕ):ℂ)*embed z := by
        simp only [flux,embed,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_natCast]
        linear_combination - ((L/j:ℕ):ℂ) * z.2 * I_sq
      rw [step,ih l hl,Fin.sum_univ_succ,add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      simp only [Fin.val_succ,vector,digits_cons]
      rw [show j+1+i.val = j+(i.val+1) by omega]

theorem shift_vector (l : List G) (i : Fin n) :
    vector ((0,0)::l) (n+1) i.succ = vector l n i := by
  simp [vector,digits_cons]

theorem shift_zero (l : List G) :
    vector ((0,0)::l) (n+1) 0 = 0 := embed_zero

theorem leading_entry (i : Fin n) (hd : i.val+1 ∣ L) :
    sectionH D L (n+1) 0 i.succ = I*((L/(1+i.val):ℕ):ℂ) := by
  have h : (((L/(1+i.val):ℕ):ℂ)) * (i.val+1:ℂ) = L := by
    rw [Nat.add_comm 1]
    exact_mod_cast Nat.div_mul_cancel hd
  simp only [sectionH,Fin.val_zero,Fin.val_succ,Nat.zero_ne_add_one,ite_false,
    Nat.cast_zero,Nat.cast_add,Nat.cast_one,zero_sub,div_neg_eq_neg_div,neg_neg]
  rw [div_eq_iff (by exact_mod_cast Nat.succ_ne_zero i.val : (i.val:ℂ)+1 ≠ 0),mul_assoc,h]

theorem first_row (D : ℕ) (l : List G) (hl : l.length = n) (hd : ∀ i : Fin n, i.val+1 ∣ L) :
    (sectionH D L (n+1) *ᵥ vector ((0,0)::l) (n+1)) 0 = embed (flux L 1 l) := by
  rw [first_flux _ l hl]
  simp only [mulVec,dotProduct,Fin.sum_univ_succ,shift_zero,mul_zero,zero_add]
  apply Finset.sum_congr rfl
  intro i _
  rw [shift_vector,leading_entry i (hd i)]

end HilbertEdge.FiniteSigns
end
