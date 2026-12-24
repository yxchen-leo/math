module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Logic.PowersOfTwo.FiniteGenerators
public import Math.Logic.PowersOfTwo.MonoidLanguage

/-!
# Parameter-free tests for generators

In a finite definable set, agreement on all formulas can be expressed
by one formula. Use one separating formula for each excluded point.
-/

@[expose] public section
noncomputable section
namespace MonoidTrace
open FirstOrder FirstOrder.Language OMA.S_mo_484017
set_option autoImplicit false

variable {ι κ : Type} {D : Submonoid ℂ}

theorem unit_test (D : Submonoid ℂ) (i : ι) :
    Defined arithmeticLanguage (fun v : ι → D => IsUnit (v i)) := by
  have u := monomial_one (D:=D) (ι := ι ⊕ Bool) id (.inr true)
  have p := internal_mul (D:=D) (.inl i) (.inr false) (.inr true : ι ⊕ Bool)
  apply (u.conj p).bind.congr
  intro v
  rw [isUnit_iff_exists_inv]
  change (∃ w : Bool → D, 1 = w true ∧ v i * w false = w true) ↔ _
  constructor
  · exact fun ⟨w,hw,h⟩ => ⟨w false,h.trans hw.symm⟩
  · exact fun ⟨b,h⟩ => ⟨fun t => if t then 1 else b,rfl,h⟩

theorem atom_test (D : Submonoid ℂ) (i : ι) :
    Defined arithmeticLanguage (fun v : ι → D => v i ∈ atoms D) := by
  have a := unit_test D (Sum.inr true : ι ⊕ Bool)
  have b := unit_test D (Sum.inr false : ι ⊕ Bool)
  have p := internal_mul (D:=D) (.inr true) (.inr false) (.inl i : ι ⊕ Bool)
  apply (p.conj (a.neg.conj b.neg)).bind.neg.congr
  intro v
  change (¬∃ w : Bool → D, w true * w false = v i ∧
    ¬IsUnit (w true) ∧ ¬IsUnit (w false)) ↔ _
  constructor
  · intro h x y he
    by_contra! q
    exact h ⟨fun t => if t then x else y,he,q⟩
  · rintro h ⟨w,e,p,q⟩
    exact (h _ _ e).elim p q

def SameType (L : Language.{0,0}) {M : Type} [L.Structure M] (v w : ι → M) : Prop :=
  ∀ φ : L.Formula ι, φ.Realize v ↔ φ.Realize w

variable {M : Type} {L : Language.{0,0}} [L.Structure M]

lemma SameType.apply {v w : ι → M} (h : SameType L v w) {P : (ι → M) → Prop}
    (p : Defined L P) : P v ↔ P w := by
  obtain ⟨φ,hφ⟩ := p
  exact (hφ v).symm.trans ((h φ).trans (hφ w))

theorem finite_test {T : Set (ι → M)} (ht : T.Finite)
    (p : Defined L (fun v => v ∈ T)) {v : ι → M} (hv : v ∈ T) :
    Defined L (fun w => SameType L v w) := by
  classical
  let S := {w ∈ T | ¬SameType L v w}
  have sf : S.Finite := ht.subset (fun _ hu => hu.1)
  let _ : Fintype S := sf.fintype
  have separate (w : S) : ∃ φ : L.Formula ι, φ.Realize v ∧ ¬ φ.Realize w.val := by
    have h := w.property.2
    unfold SameType at h
    obtain ⟨φ,ne⟩ := not_forall.mp h
    by_cases q : φ.Realize v
    · exact ⟨φ,q,fun r => ne (iff_of_true q r)⟩
    · have r : φ.Realize w.val := by by_contra t; exact ne (iff_of_false q t)
      exact ⟨φ.not,Formula.realize_not.mpr q,fun t => Formula.realize_not.mp t r⟩
  choose φ hφ using separate
  have t := Defined.allOf (L:=L) (T:=fun u : S => fun w : ι → M => (φ u).Realize w)
    (fun u => ⟨φ u,fun _ => Iff.rfl⟩)
  apply (p.conj t).congr
  intro w
  constructor
  · rintro ⟨hw,h⟩
    by_contra q
    exact (hφ ⟨w,hw,q⟩).2 (h _)
  · exact fun h => ⟨(h.apply p).mp hv,fun j => (h _).mp (hφ j).1⟩

end MonoidTrace
end
