module

public import Math.Analysis.SkewHilbert.SignArithmetic

/-! # One step of Hermitian Toeplitz orthogonalization -/

@[expose] public section
noncomputable section
namespace HilbertEdge.FiniteSigns
open Matrix Complex
open scoped ComplexConjugate

variable {n D L : ℕ}

theorem shifted_residual {x : Fin (n+1) → ℂ} {d e : ℂ}
    (h : Pivot D L n x d e) {y : Fin (n+2) → ℂ}
    (hz : y 0 = 0) (hs : ∀ i, y i.succ = x i) (i : Fin (n+1)) :
    (sectionH D L (n+2) *ᵥ y) i.succ =
      (Pi.single (Fin.last n) e : Fin (n+1) → ℂ) i := by
  rw [← h.2]
  simp only [mulVec,dotProduct]
  rw [Fin.sum_univ_succ,hz,mul_zero,zero_add]
  simp only [translated,hs]

theorem pivot_extend {x : Fin (n+1) → ℂ} {d e f : ℤ} {b : ℂ}
    (h : Pivot D L n x d e) (hd : d ≠ 0)
    {y z : Fin (n+2) → ℂ} (hz : y 0 = 0) (hs : ∀ i, y i.succ = x i)
    (hβ : (sectionH D L (n+2) *ᵥ y) 0 = b)
    (hv : (d:ℂ) • z = (e:ℂ) • y - b • mirror y)
    (hf : (d:ℂ)*f = (e:ℂ)*e - b*conj b) :
    Pivot D L (n+1) z e f := by
  have hd' : (d:ℂ) ≠ 0 := by exact_mod_cast hd
  have hl : y (Fin.last (n+1)) = d := by rw [← Fin.succ_last,hs,h.1]
  have hdg : (0 : Fin (n+2)) ≠ Fin.last (n+1) := by simp [Fin.ext_iff]
  have sr (i : Fin (n+2)) :
      (sectionH D L (n+2) *ᵥ y) i =
      if i = 0 then b else if i = Fin.last (n+1) then (e:ℂ) else 0 := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hβ
    rw [shifted_residual h hz hs,Pi.single_apply,← Fin.succ_last]
    simp only [Fin.succ_ne_zero,ite_false,Fin.succ_inj]
  constructor
  · apply mul_left_cancel₀ hd'
    have hh := congrFun hv (Fin.last (n+1))
    simp only [Pi.smul_apply,smul_eq_mul,Pi.sub_apply,mirror,Fin.rev_last,hz,hl,
      map_zero,mul_zero,sub_zero] at hh
    rw [hh,mul_comm]
  · have hh := congrArg ((sectionH D L (n+2)).mulVec) hv
    rw [mulVec_smul,mulVec_sub,mulVec_smul,mulVec_smul] at hh
    funext i
    have hrev : i.rev = 0 ↔ i = Fin.last (n+1) :=
      ⟨fun h0 => by simpa using congrArg Fin.rev h0, fun ht => by simp [ht]⟩
    have hrev' : i.rev = Fin.last (n+1) ↔ i = 0 :=
      ⟨fun ht => by simpa using congrArg Fin.rev ht, fun h0 => by simp [h0]⟩
    have hi := congrFun hh i
    simp only [Pi.smul_apply,smul_eq_mul,Pi.sub_apply,reversed,sr,hrev,hrev'] at hi
    apply mul_left_cancel₀ hd'
    rw [hi,Pi.single_apply]
    by_cases h0 : i = 0
    · subst i
      simp [hdg,mul_comm]
    by_cases ht : i = Fin.last (n+1)
    · simp only [ht,ite_true,ite_eq_right (Ne.symm hdg),hf]
    · simp [h0,ht]

theorem lift_pivot {l : List G} {d e : ℤ} (hl : l.length = n+1)
    (hd : 0 < d) (h : Pivot D L n (vector l (n+1)) d e)
    (hm : ∀ i : Fin (n+1), i.val+1 ∣ L)
    (he : nextMinor e (flux L 1 l) = d * (nextMinor e (flux L 1 l) / d))
    (hv : (combine e (flux L 1 l) l).all (exactAt d) = true) :
    Pivot D L (n+1)
      (vector ((combine e (flux L 1 l) l).map (quot d)) (n+2)) e
      (↑(nextMinor e (flux L 1 l) / d : ℤ)) := by
  apply pivot_extend h hd.ne' (shift_zero l) (shift_vector l)
    (first_row D l hl hm) (vector_step hl hv)
  rw [← embed_next,← Int.cast_mul,← he]

end HilbertEdge.FiniteSigns
end
