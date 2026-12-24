module

public import Math.Analysis.SkewHilbert.SignRecursion
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-! # The Toeplitz form, its corners and an exact last column -/

@[expose] public section
noncomputable section
namespace HilbertEdge.FiniteSigns
open Matrix Complex
open scoped ComplexConjugate

variable {n D L : ℕ}

/-- The matrix D times the identity minus i L times the skew matrix. -/
def sectionH (D L n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => if i.val = j.val then D else -(I*L / ((i.val:ℂ)-j.val))

theorem diagonal (i : Fin n) : sectionH D L n i i = (D:ℂ) := by simp [sectionH]

theorem corner (i j : Fin n) :
    sectionH D L (n+1) i.castSucc j.castSucc = sectionH D L n i j := rfl

theorem translated (i j : Fin n) :
    sectionH D L (n+1) i.succ j.succ = sectionH D L n i j := by
  simp [sectionH]

theorem hermitian (i j : Fin n) : conj (sectionH D L n i j) = sectionH D L n j i := by
  unfold sectionH
  split_ifs with h q q
  · simp
  · exact (q h.symm).elim
  · exact (h q.symm).elim
  · simp
    rw [← neg_sub (i.val:ℂ) (j.val:ℂ),div_neg_eq_neg_div,neg_div]

theorem reflected (i j : Fin n) :
    sectionH D L n i.rev j.rev = sectionH D L n j i := by
  have vals (t : Fin n) : (t.rev.val:ℂ) = n - ((t.val:ℂ)+1) := by
    rw [Fin.val_rev,Nat.cast_sub (by omega : t.val+1 ≤ n)]
    push_cast
    rfl
  have h : i.rev.val = j.rev.val ↔ j.val = i.val := by
    simp only [Fin.val_rev]; omega
  unfold sectionH
  rw [if_congr h rfl rfl,vals,vals]
  ring_nf

def mirror (x : Fin n → ℂ) (i : Fin n) : ℂ := conj (x i.rev)

theorem reversed (x : Fin n → ℂ) (i : Fin n) :
    (sectionH D L n *ᵥ mirror x) i = conj ((sectionH D L n *ᵥ x) i.rev) := by
  simp only [mulVec,dotProduct,mirror,map_sum,map_mul]
  rw [← Equiv.sum_comp (Fin.revPerm (n:=n))
    (fun j => conj (sectionH D L n i.rev j) * conj (x j))]
  simp [reflected,hermitian]

def Pivot (D L n : ℕ) (x : Fin (n+1) → ℂ) (d e : ℂ) :=
  x (Fin.last n) = d ∧ sectionH D L (n+1) *ᵥ x = Pi.single (Fin.last n) e

theorem cofactor :
    (sectionH D L (n+1)).adjugate (Fin.last n) (Fin.last n) = (sectionH D L n).det := by
  rw [adjugate_fin_succ_eq_det_submatrix,Fin.succAbove_last,Fin.val_last,
    ← two_mul,pow_mul,neg_one_sq,one_pow,one_mul]
  rfl

theorem determinant_step {d e : ℂ} {x : Fin (n+1) → ℂ}
    (h : Pivot D L n x d e) :
    (sectionH D L (n+1)).det * d = (sectionH D L n).det * e := by
  let A := sectionH D L (n+1)
  have eq : A.det • x = A.adjugate *ᵥ Pi.single (Fin.last n) e := by
    rw [← h.2,mulVec_mulVec,show A.adjugate * sectionH D L (n+1) = A.det • 1
      from adjugate_mul A,smul_mulVec,one_mulVec]
  have z := congrFun eq (Fin.last n)
  rw [Pi.smul_apply,smul_eq_mul,h.1] at z
  refine z.trans ?_
  change (∑ j, (sectionH D L (n+1)).adjugate (Fin.last n) j *
    (Pi.single (Fin.last n) e : Fin (n+1) → ℂ) j) = _
  simp [Pi.single_apply,cofactor]

end HilbertEdge.FiniteSigns
end
