module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Logic.PowersOfTwo.FieldCorrespondence
public import Math.Logic.PowersOfTwo.FiniteSeparation

/-!
# Tuples in ultrapowers

We use germs along the ultrafilter for the ambient field. At a tuple of
germs, evaluating a fixed polynomial amounts to evaluating it at each index
and taking the germ of the result.
-/

@[expose] public section
noncomputable section
namespace MonoidTrace
open FirstOrder FirstOrder.Language OMA.S_mo_484017
set_option autoImplicit false

variable {ι κ : Type} {D : Submonoid ℂ}

open Filter

def evalAlong (u : Ultrafilter κ) (x : κ → ι → D) : ((ι → D) → ℂ) →+* Ultra u where
  toFun f := (fun k => f (x k) : κ → ℂ)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

variable {u : Ultrafilter κ} {x y : κ → ι → D}

lemma evalAlong_eq (u : Ultrafilter κ) (x : κ → ι → D) (f g : (ι → D) → ℂ) :
    evalAlong u x f = evalAlong u x g ↔ ∀ᶠ k in (u : Filter κ), f (x k) = g (x k) :=
  Germ.coe_eq (f := fun k => f (x k)) (g := fun k => g (x k))

lemma evalAlong_zero (u : Ultrafilter κ) (x : κ → ι → D) (f : (ι → D) → ℂ) :
    evalAlong u x f = 0 ↔ ∀ᶠ k in (u : Filter κ), f (x k) = 0 :=
  evalAlong_eq u x f 0

def germAgreement (hs : Sums D) (h : SameAlong arithmeticLanguage u x y) :
    Agreement (Ultra u) :=
  Agreement.ofEvaluations Diff PositiveSum.one.diff PositiveSum.zero.diff Diff.neg
    Diff.add Diff.mul (evalAlong u x) (evalAlong u y)
    (fun f hf => by
      rw [evalAlong_zero,evalAlong_zero]
      exact h.transfer (hf.isZero hs))

theorem Sums.ultra_extend (hs : Sums D) (h : SameAlong arithmeticLanguage u x y) :
    ∃! F : tupleField u x ≃+* tupleField u y,
      ∀ i, F (generator u x i) = generator u y i := by
  let e := germAgreement hs h
  have hv (i : ι) : e.R (coord u x i) (coord u y i) := ⟨_,Diff.var i,rfl,rfl⟩
  exact e.onRange (coord u x) (coord u y) hv

end MonoidTrace
end
