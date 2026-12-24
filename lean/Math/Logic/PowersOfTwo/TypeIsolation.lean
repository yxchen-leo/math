module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Logic.PowersOfTwo.ProjectiveTypes

/-!
# Isolating a projective type

Only finitely many proportionality classes in a defining set need
to be separated. For each class of a different type we choose one
invariant formula that excludes it.
-/

@[expose] public section
noncomputable section
namespace MonoidTrace
open FirstOrder FirstOrder.Language OMA.S_mo_484017
set_option autoImplicit false

variable {ι κ : Type} {D : Submonoid ℂ}

variable {s : Finset ι} {x y : ι → D}

lemma separate_class (h : ¬ProjectiveType s x y) :
    ∃ P : (ι → D) → Prop, Defined arithmeticLanguage P ∧ Invariant s P ∧ P x ∧ ¬P y := by
  unfold ProjectiveType at h
  push Not at h
  obtain ⟨P,d,q,⟨hx,hy⟩|⟨hx,hy⟩⟩ := h
  · exact ⟨P,d,q,hx,hy⟩
  exact ⟨fun v => ¬ P v,d.neg,fun v w g => not_congr (q v w g),hx,not_not.mpr hy⟩

theorem AlgebraicClass.isolate (hz : (0:ℂ) ∉ D) {j : ↥s} (a : AlgebraicClass s j x) :
    Defined arithmeticLanguage (ProjectiveType s x) := by
  classical
  obtain ⟨P,d,q,hx,hf⟩ := a
  let B := {v : ι → D // P v ∧ ¬ProjectiveType s x v}
  let f : B → (↥s → ℂ) := fun v => normalize s j v.val
  have fb : (Set.range f).Finite := hf.subset (by
    rintro _ ⟨v,rfl⟩
    exact ⟨⟨v.val,v.property.1⟩,rfl⟩)
  let _ : Fintype (Set.range f) := fb.fintype
  let r := fun z : Set.range f => Classical.choose z.property
  choose T ht using (fun z : Set.range f => separate_class (r z).property.2)
  have p := Defined.allOf (T:=T) (fun z => (ht z).1)
  apply (d.conj p).congr
  intro y
  constructor
  · rintro ⟨hy,u⟩
    by_contra h
    let b : B := ⟨y,hy,h⟩
    let z : Set.range f := ⟨f b,b,rfl⟩
    have eq : f (r z) = f b := Classical.choose_spec z.property
    have w : proportional s (r z).val y := proportional.of_ratios hz j eq
    exact (ht z).2.2.2 (((ht z).2.1 _ _ w).mpr (u z))
  · exact fun h => ⟨(h P d q).mp hx,fun z =>
      (h _ (ht z).1 (ht z).2.1).mp (ht z).2.2.1⟩

/-- Finitely many classes suffice to cover all minimal tuples of fixed signs. -/
theorem cover_by_types (D : Submonoid ℂ) (hz : (0:ℂ) ∉ D) (hr : FiniteRatios D)
    (a : AlgebraicRelations D)
    (t : ∀ (ι : Type) [Finite ι] (s : Finset ι) (j : ↥s) (c : ι → Bool) (x y : ι → D),
      AlgebraicClass s j x → ProjectiveType s x y → balance s c x = 0 → balance s c y = 0) :
    MinimalCover D := by
  apply cover_by_classes D hz hr
  intro ι _ s j c x hx
  have alg := a ι s j c x hx
  exact ⟨ProjectiveType s x,alg.isolate hz,fun _ p => p.sameType,
    fun y p => t ι s j c x y alg p hx.1⟩

end MonoidTrace
end
