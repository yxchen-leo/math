module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Logic.PowersOfTwo.MonoidLanguage

/-!
# The additive test is necessary

To form a sum we can quantify its partial values in the ambient field,
even if none of these values belongs to the predicate. The trace
property brings the equality back to the monoid.
-/

@[expose] public section
noncomputable section
namespace MonoidTrace
open FirstOrder FirstOrder.Language OMA.S_mo_484017
set_option autoImplicit false

variable {ι κ : Type} {D : Submonoid ℂ}

section Ambient

variable (D : Submonoid ℂ)

lemma field_add (i j k : ι) :
    @Defined _ expandedLanguage ℂ (ambientModel D)
      (fun v : ι → ℂ => v i + v j = v k) := by
  refine ⟨Relations.formula (L := expandedLanguage) (ExpandedRelation.arithmetic .add)
    ![.var i,.var j,.var k],fun _ => Iff.rfl⟩

lemma field_zero :
    @Graph ι expandedLanguage ℂ (ambientModel D) (fun _ => 0) := by
  let _ : expandedLanguage.Structure ℂ := ambientModel D
  intro μ _ j
  apply (field_add D j j j).congr
  intro v
  simp [eq_comm]

lemma field_sum (s : Finset ι) (a : ι → κ) :
    @Graph κ expandedLanguage ℂ (ambientModel D) (fun v => ∑ i ∈ s, v (a i)) := by
  let _ : expandedLanguage.Structure ℂ := ambientModel D
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (field_zero (ι := κ) D)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact Graph.combine (op := (· + ·)) (field_add D) (Graph.var (a i)) ih

end Ambient

theorem Conservative.sums (h : Conservative D) : Sums D := by
  intro ι κ _ _
  let _ : expandedLanguage.Structure ℂ := ambientModel D
  have p := field_sum D (Finset.univ : Finset ι) (Sum.inl : ι → ι ⊕ κ)
  have q := field_sum D (Finset.univ : Finset κ) (Sum.inr : κ → ι ⊕ κ)
  obtain ⟨φ,hφ⟩ := p.equal q
  exact (h.finite φ).congr (fun _ => hφ _)

theorem Sums.compare (h : Sums D) {α β : Type} [Fintype α] [Fintype β]
    {u : α → (ι → D) → D} {w : β → (ι → D) → D}
    (hu : ∀ i, Graph arithmeticLanguage (u i))
    (hw : ∀ j, Graph arithmeticLanguage (w j)) :
    Defined arithmeticLanguage (fun v =>
      (∑ i, (u i v : ℂ)) = ∑ j, (w j v : ℂ)) := by
  exact (h α β).substitute (f:=Sum.elim u w) (Sum.rec hu hw)

end MonoidTrace
end
