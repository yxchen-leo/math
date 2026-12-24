module

public import Math.LinearAlgebra.ConstantMargins.CrossBoundary

/-!
# Legal splits on the two sheets

Filling the two pieces of the switched position in opposite blocks
reconstructs a lifted split exactly when their values agree.
-/

@[expose] public section
noncomputable section
namespace Margin.Cross
open Finset
set_option autoImplicit false

variable {k m n : ℕ}
variable {B : Fin k → Fin k → ℕ}


variable {e : Cell k}

theorem domains (A : Bool → Box k m) :
    stitch e A ∈ lowerMatrices m (lift e B) ↔
      (∀ b, A b ∈ lowerMatrices m B) ∧ A false e.1 e.2 = A true e.1 e.2 := by
  rw [legal_iff]
  constructor
  · rintro ⟨hm,hb⟩
    obtain ⟨h,h'⟩ := conserve hm
    refine ⟨fun b => (legal_iff _).mpr ⟨h b,?_⟩,h'⟩
    intro i j
    simpa only [lift,stitch_at,ite_true] using hb
      (label k (b,i)) (label k (wire e b i j,j))
  · rintro ⟨h,he⟩
    have hh (b : Bool) := (legal_iff _).mp (h b)
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro u
      obtain ⟨⟨a,i⟩,rfl⟩ := (label k).surjective u
      rw [stitch_rows]
      exact (hh a).1.1 i
    · intro v
      obtain ⟨⟨b,j⟩,rfl⟩ := (label k).surjective v
      rw [stitch_cols]
      refine Eq.trans ?_ ((hh b).1.2 j)
      refine sum_congr rfl ?_
      intro i _
      by_cases hj : (i,j) = e
      · subst e
        cases b <;> simp [entries,wire,he]
      · simp only [wire,ite_eq_right hj]
    · intro u v
      obtain ⟨⟨a,i⟩,rfl⟩ := (label k).surjective u
      obtain ⟨⟨b,j⟩,rfl⟩ := (label k).surjective v
      rw [lift,stitch_at,stitch_at]
      split
      · exact (hh a).2 _ _
      · exact le_rfl

def sheets (p : Box k m × Box k m) (b : Bool) := if b then p.2 else p.1

def pairs (m : ℕ) (B : Table k) (e : Cell k) : Finset (Box k m × Box k m) :=
  ((lowerMatrices m B) ×ˢ (lowerMatrices m B)).filter
    (fun p => p.1 e.1 e.2 = p.2 e.1 e.2)

theorem paired (p : Box k m × Box k m) :
    p ∈ pairs m B e ↔ stitch e (sheets p) ∈ lowerMatrices m (lift e B) := by
  simp [pairs,domains,sheets,Bool.forall_bool]

theorem stitch_inj (e : Cell k) :
    Function.Injective (fun p : Box k m × Box k m => stitch e (sheets p)) := by
  intro p q he
  have h := congrArg (proj e) he
  change proj e (stitch e (sheets p)) = proj e (stitch e (sheets q)) at h
  rw [proj_stitch,proj_stitch] at h
  exact Prod.ext (congrFun h false) (congrFun h true)

theorem stitch_onto {U : Box (2*k) m} (h : U ∈ lowerMatrices m (lift e B)) :
    ∃ p ∈ pairs m B e, stitch e (sheets p) = U := by
  let p := (proj e U false,proj e U true)
  have hp : sheets p = proj e U := by funext b;cases b <;> rfl
  have he : stitch e (sheets p) = U := by rw [hp,stitch_proj h]
  exact ⟨p,(paired p).mpr (he.symm ▸ h),he⟩

end Margin.Cross
