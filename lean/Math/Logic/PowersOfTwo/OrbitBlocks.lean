module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Logic.PowersOfTwo.SignedRelations
public import Math.Logic.PowersOfTwo.OrbitFormula

/-!
# Formulas for projective orbits

Cross-products express proportionality without quantifiers over the field.
An orbit in the monoid can then be enlarged by allowing a common rescaling.
-/

@[expose] public section
noncomputable section
namespace MonoidTrace
open FirstOrder FirstOrder.Language OMA.S_mo_484017
set_option autoImplicit false

variable {ι κ : Type} {D : Submonoid ℂ}

def block (s : Finset ι) (x v : ι → D) : Prop :=
  ∃ e : D ≃[arithmeticLanguage] D, proportional s (e ∘ x) v

def ProjectiveOrbits (D : Submonoid ℂ) : Prop :=
  ∀ (ι : Type) [Finite ι] (s : Finset ι) (x : ι → D),
    Defined arithmeticLanguage (block s x)

lemma projective_of_orbit [Finite ι] (s : Finset ι) (x : ι → D)
    (o : Defined arithmeticLanguage (fun v : ι → D =>
      ∃ e : D ≃[arithmeticLanguage] D, ∀ i, e (x i) = v i)) :
    Defined arithmeticLanguage (block s x) := by
  have p : Defined arithmeticLanguage (fun w : ι ⊕ ι → D =>
      proportional s (w ∘ Sum.inr) (w ∘ Sum.inl)) := by
    unfold proportional
    apply Defined.allOf
    intro i
    apply Defined.allOf
    intro j
    exact (monomial_mul (Graph.var (M := D) (Sum.inr i.val : ι ⊕ ι)) (Graph.var (M := D) (Sum.inl j.val : ι ⊕ ι))).equal
      (monomial_mul (Graph.var (M := D) (Sum.inr j.val : ι ⊕ ι)) (Graph.var (M := D) (Sum.inl i.val : ι ⊕ ι)))
  apply ((o.pull (Sum.inr : ι → ι ⊕ ι)).conj p).bind.congr
  intro v
  change (∃ w : ι → D, (∃ e : D ≃[arithmeticLanguage] D, ∀ i, e (x i) = w i) ∧
    proportional s w v) ↔ _
  constructor
  · rintro ⟨w,⟨e,he⟩,h⟩
    have hw : e ∘ x = w := funext he
    exact ⟨e,hw.symm ▸ h⟩
  · rintro ⟨e,h⟩
    exact ⟨e ∘ x,⟨e,fun _ => rfl⟩,h⟩

theorem projective_of_fg (D : Submonoid ℂ) (hz : (0:ℂ) ∉ D) (fg : Monoid.FG D)
    (hu : Finite (↥D)ˣ) : ProjectiveOrbits D :=
  fun _ _ s x => projective_of_orbit s x (generators_orbit D hz fg hu x)

lemma block.vanish (hz : (0:ℂ) ∉ D) (a : AutomorphismsExtend D)
    {s : Finset ι} {x v : ι → D} {c : ι → Bool} (h : block s x v) (z : balance s c x = 0) :
    balance s c v = 0 := by
  obtain ⟨e,p⟩ := h
  exact p.transfer hz (a.preserve e z)

end MonoidTrace
end
