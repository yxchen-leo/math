module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Logic.PowersOfTwo.TraceGraphs

/-!
# Two tests on a multiplicative submonoid

Internal formulas have equality and the restricted graphs of addition and
multiplication. The ambient structure has one extra predicate, for D itself.
Neither language has constants.
-/

@[expose] public section
noncomputable section
namespace MonoidTrace
open FirstOrder FirstOrder.Language OMA.S_mo_484017
set_option autoImplicit false

variable {ι κ : Type} {D : Submonoid ℂ}

lemma internal_mul (i j k : ι) :
    Defined arithmeticLanguage (fun v : ι → D => v i * v j = v k) := by
  refine ⟨Relations.formula (L := arithmeticLanguage) ArithmeticRelation.mul
    ![.var i,.var j,.var k],?_⟩
  intro v
  change (v i : ℂ) * (v j : ℂ) = (v k : ℂ) ↔ _
  exact ⟨fun h => Subtype.ext h,fun h => congrArg (fun x : D => (x : ℂ)) h⟩

lemma monomial_one : Graph arithmeticLanguage (fun _ : ι → D => 1) := by
  intro μ _ j
  obtain ⟨φ,hφ⟩ := internal_mul (D:=D) (.inr ()) (.inl j) (.inr () : μ ⊕ Unit)
  refine ⟨φ.iAlls Unit,fun v => Formula.realize_iAlls.trans ?_⟩
  refine (forall_congr' fun _ => hφ _).trans ?_
  change (∀ w : Unit → D, w () * v j = w ()) ↔ 1 = v j
  constructor
  · intro h
    simpa using (h (fun _ => 1)).symm
  · intro h w
    rw [← h,mul_one]

lemma monomial_mul {f g : (ι → D) → D} (hf : Graph arithmeticLanguage f)
    (hg : Graph arithmeticLanguage g) : Graph arithmeticLanguage (fun v => f v * g v) :=
  Graph.combine internal_mul hf hg

/-- Relabel a finite family of variables by a finite ordinal. -/
lemma Conservative.finite (h : Conservative D) [Fintype ι]
    (φ : expandedLanguage.Formula ι) :
    Defined arithmeticLanguage (fun v : ι → D =>
      @Formula.Realize expandedLanguage ℂ (ambientModel D) _ φ (fun i => (v i : ℂ))) := by
  let _ : expandedLanguage.Structure ℂ := ambientModel D
  let e := Fintype.equivFin ι
  obtain ⟨ψ,p⟩ := h _ (φ.relabel e)
  refine ⟨ψ.relabel e.symm,fun v => Formula.realize_relabel.trans ((p _).symm.trans ?_)⟩
  rw [Formula.realize_relabel]
  simp [Function.comp_def]

end MonoidTrace
end
