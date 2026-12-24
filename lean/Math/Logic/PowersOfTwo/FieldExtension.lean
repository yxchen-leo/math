module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Logic.PowersOfTwo.FieldCorrespondence

/-!
# Extending internal automorphisms to the generated field

Both projections of the fractional correspondence are onto. The sum
test makes the correspondence single-valued in both directions.
The resulting field map is forced on every element of the closure.
-/

@[expose] public section
noncomputable section
namespace MonoidTrace
open FirstOrder FirstOrder.Language OMA.S_mo_484017
set_option autoImplicit false

variable {ι κ : Type} {D : Submonoid ℂ}

variable {e : D ≃[arithmeticLanguage] D}

def evalAgreement (e : D ≃[arithmeticLanguage] D) (hs : Sums D) : Agreement ℂ :=
  Agreement.ofEvaluations (Diff (ι:=D) (D:=D)) PositiveSum.one.diff PositiveSum.zero.diff
    Diff.neg Diff.add Diff.mul (Pi.evalRingHom _ id) (Pi.evalRingHom _ (e : D → D))
    (fun _ hf => ((hf.isZero hs).symmetry e id).symm)

theorem Sums.extend (hs : Sums D) (e : D ≃[arithmeticLanguage] D) :
    ∃ F : generated D ≃+* generated D, Extends e F := by
  let p := evalAgreement e hs
  have t (a : D) : p.R a (e a) := ⟨_,Diff.var a,rfl,rfl⟩
  obtain ⟨F,hF⟩ := p.extend (A:=(D : Set ℂ)) (B:=(D : Set ℂ))
    (fun a => ⟨e a,t a⟩) (by
      intro b
      obtain ⟨a,rfl⟩ := e.toEquiv.surjective b
      exact ⟨a,t a⟩)
  exact ⟨F,fun a => hF a (e a) (t a)⟩

theorem Extends.unique {F G : generated D ≃+* generated D} (p : Extends e F) (q : Extends e G) :
    F = G :=
  on_generators (fun x => (p x).trans (q x).symm)

/-- Necessity in Theorem 1.1 holds without any cardinality assumption. -/
theorem extends_uniquely (D : Submonoid ℂ) (h : Conservative D)
    (e : D ≃[arithmeticLanguage] D) : ∃! F : generated D ≃+* generated D, Extends e F := by
  obtain ⟨F,p⟩ := h.sums.extend e
  exact ⟨F,p,fun _ q => q.unique p⟩

end MonoidTrace
end
