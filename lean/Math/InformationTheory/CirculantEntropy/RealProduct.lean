module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.InformationTheory.CirculantEntropy.PartialRows

-- Adapted and reorganized for Lean 4.35.0. See NOTICE for attribution.

@[expose] public section

/-!
# The real matrix product in the source question

The submitted definition computes entries in the integers. This file proves
that using a real matrix-vector product gives exactly the same Shannon entropy
and gives the lower bound together with the strict row constraint.
-/

noncomputable section
namespace Circulant.Conditional
open Finset OMA.S_mo_176987
open scoped Classical Matrix

lemma entropy_injective {Ω A B : Type} [Fintype Ω] [DecidableEq A] [DecidableEq B]
    (f : Ω → A) (g : A → B) (hg : Function.Injective g) :
    entropy (g ∘ f) = entropy f := by
  have he (a : A) : fibre (g ∘ f) (g a) = fibre f a := by
    simp only [fibre,Function.comp_apply,hg.eq_iff]
  unfold entropy
  rw [← Finset.image_image, Finset.sum_image (fun _ _ _ _ h => hg h)]
  simp only [he]

def realMatrix (n m : ℕ) (hn : 0 < n) (x : Fin n → Bool) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j => (bit (x (shiftIdx n hn i.val j)) : ℝ)

def realOutput (n m : ℕ) (hn : 0 < n) (p : (Fin n → Bool) × (Fin n → Bool)) : Fin m → ℝ :=
  (realMatrix n m hn p.1).mulVec (fun j => (bit (p.2 j) : ℝ))

lemma real_agrees (n m : ℕ) (hn : 0 < n) :
    entropy (realOutput n m hn) = entropy (bitsOut n m hn) := by
  let castVec : (Fin m → ℤ) → (Fin m → ℝ) := fun x i => (x i : ℝ)
  have hc : Function.Injective castVec := by
    intro x y h
    funext i
    exact Int.cast_injective (α:=ℝ) (congrFun h i)
  have he : realOutput n m hn = castVec ∘ bitsOut n m hn := by
    funext p i
    simp only [realOutput,realMatrix,Matrix.mulVec,dotProduct,Matrix.of_apply,Function.comp_apply,
      castVec,bitsOut,circ,Int.cast_sum,Int.cast_mul]
  rw [he,entropy_injective _ _ hc]

theorem real_bound (n : ℕ) (hn : 22027 ≤ n) :
    0 < rows n ∧ rows n < n ∧ (n:ℝ)/10 ≤ entropy (realOutput n (rows n) (by omega)) := by
  rw [real_agrees]
  have he := source n hn
  exact ⟨he.1,he.2.1,he.2.2.2⟩

end Circulant.Conditional
end
