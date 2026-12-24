module

public import Math.Analysis.SkewHilbert.SignPivot

/-! # A sign test proves the signs of all requested leading minors -/

@[expose] public section
noncomputable section
namespace HilbertEdge.FiniteSigns
open Matrix Complex
open scoped ComplexConjugate

variable {n D L : ℕ}

def AtCorner (D L k : ℕ) (positive : Bool) :=
  ∃ (d e : ℤ) (x : Fin (k+1) → ℂ), 0 < d ∧
    (if positive then 0 < e else e < 0) ∧ Pivot D L k x d e ∧
    (sectionH D L (k+1)).det = e

def Signs (D L n : ℕ) (positive : Bool) :=
  (∀ k < n, AtCorner D L k true) ∧ AtCorner D L n positive

theorem verify_sound {d e : ℤ} {l : List G} {b : Bool} {r N : ℕ}
    (hsize : n+r = N)
    (hlt : ∀ k < n, AtCorner D L k true)
    (hd : 0 < d) (hdet : (sectionH D L n).det = d)
    (hlen : l.length = n+1) (hpiv : Pivot D L n (vector l (n+1)) d e)
    (hm : ∀ i < N, i+1 ∣ L)
    (check : verify L b r d e l = true) : Signs D L N b := by
  induction r generalizing n d e l with
  | zero =>
    simp only [Nat.add_zero] at hsize
    subst N
    have hx : (sectionH D L (n+1)).det = (e:ℂ) := by
      apply mul_right_cancel₀ (show (d:ℂ) ≠ 0 by exact_mod_cast hd.ne')
      rw [determinant_step hpiv,hdet,mul_comm]
    refine ⟨hlt,d,e,vector l (n+1),hd,?_,hpiv,hx⟩
    cases b <;> simpa [verify] using check
  | succ r ih =>
    rw [verify] at check
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at check
    obtain ⟨⟨⟨he,hq⟩,hv⟩,ht⟩ := check
    have hx : (sectionH D L (n+1)).det = (e:ℂ) := by
      apply mul_right_cancel₀ (show (d:ℂ) ≠ 0 by exact_mod_cast hd.ne')
      rw [determinant_step hpiv,hdet,mul_comm]
    have hms (i : Fin (n+1)) : i.val+1 ∣ L := hm i (by omega)
    have hnew := lift_pivot hlen hd hpiv hms hq hv
    apply ih (n:=n+1) (by omega) _ he hx _ hnew ht
    · intro k hk
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hm' | rfl
      · exact hlt _ hm'
      · exact ⟨d,e,_,hd,he,hpiv,hx⟩
    · simp [combine,hlen]

theorem checked {b : Bool} (h : test n L D b = true) : Signs D L n b := by
  simp only [test,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,List.mem_range] at h
  have hm : ∀ i < n, i+1 ∣ L := fun i hi => Nat.dvd_of_mod_eq_zero (h.1 i hi)
  have hp : Pivot D L 0 (vector [(1,0)] 1) (1:ℤ) (D:ℤ) := by
    constructor
    · simp [vector,digit,embed]
    · funext i
      fin_cases i
      simp [mulVec,dotProduct,vector,digit,embed,sectionH]
  apply verify_sound (n:=0) (by simp) (by simp) one_pos _ rfl hp hm h.2
  simp

theorem determinant_sign {b : Bool} (h : AtCorner D L n b) :
    if b then 0 < (sectionH D L (n+1)).det.re
    else (sectionH D L (n+1)).det.re < 0 := by
  obtain ⟨d,e,x,_,he,_,hdet⟩ := h
  rw [hdet]
  cases b <;> simp_all

end HilbertEdge.FiniteSigns
end
