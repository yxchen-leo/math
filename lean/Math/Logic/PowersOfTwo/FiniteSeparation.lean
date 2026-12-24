module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Logic.PowersOfTwo.TraceGraphs
public import Mathlib.Order.Filter.FilterProduct
public import Mathlib.Order.Filter.AtTopBot.Finset

/-!
# A finite test for definability

If no finite list of formulas distinguishes a relation from its
complement, a single ultrafilter joins the counterexamples. They then
agree along the filter on every formula separately.
-/

@[expose] public section
noncomputable section
namespace MonoidTrace
open FirstOrder FirstOrder.Language OMA.S_mo_484017
set_option autoImplicit false

variable {ι κ : Type} {D : Submonoid ℂ}

open Filter
variable {L : Language.{0,0}} {M : Type} [L.Structure M] {P : (ι → M) → Prop}

/-- It suffices to distinguish positive instances from negative instances. -/
lemma defined_of_separates (s : Finset (L.Formula ι))
    (sep : ∀ v w : ι → M, P v → (∀ φ ∈ s, φ.Realize v ↔ φ.Realize w) → P w) :
    Defined L P := by
  classical
  let E := fun (b : ↥s → Bool) (v : ι → M) => ∀ φ : ↥s, φ.val.Realize v ↔ b φ
  let J := {b : ↥s → Bool // ∃ v, P v ∧ E b v}
  have d (b : J) : Defined L (E b.val) := by
    unfold E
    apply Defined.allOf
    intro φ
    have hd : Defined L (fun v : ι → M => φ.val.Realize v) := ⟨φ.val,fun _ => Iff.rfl⟩
    cases hb : b.val φ
    · simpa using hd.neg
    · simpa using hd
  apply (Defined.anyOf (T := fun b : J => E b.val) d).congr
  intro w
  constructor
  · rintro ⟨b,hb⟩
    obtain ⟨v,hv,h⟩ := b.property
    exact sep v w hv (fun φ hp => (h ⟨φ,hp⟩).trans (hb ⟨φ,hp⟩).symm)
  · intro p
    let b := fun φ : ↥s => decide (φ.val.Realize w)
    have h : E b w := by simp [E,b]
    exact ⟨⟨b,w,p,h⟩,h⟩

lemma SameAlong.transfer {x y : κ → ι → M} {u : Ultrafilter κ} (h : SameAlong L u x y)
    (d : Defined L P) :
    (∀ᶠ k in (u : Filter κ), P (x k)) ↔ (∀ᶠ k in (u : Filter κ), P (y k)) := by
  obtain ⟨φ,hφ⟩ := d
  exact eventually_congr ((h φ).mono fun k hk => (hφ _).symm.trans (hk.trans (hφ _)))

theorem defined_of_transfer (h : ∀ (κ : Type) (u : Ultrafilter κ) (x y : κ → ι → M),
    SameAlong L u x y → (∀ᶠ k in (u : Filter κ), P (x k)) → ∀ᶠ k in (u : Filter κ), P (y k)) :
    Defined L P := by
  classical
  by_contra hn
  have bad (s : Finset (L.Formula ι)) : ∃ v w : ι → M,
      P v ∧ (∀ φ ∈ s, φ.Realize v ↔ φ.Realize w) ∧ ¬P w := by
    by_contra! a
    exact hn (defined_of_separates s a)
  choose x y b using bad
  let u := Ultrafilter.of (atTop : Filter (Finset (L.Formula ι)))
  have eq : SameAlong L u x y := by
    intro φ
    apply (eventually_atTop.2 ⟨{φ},fun s hs => (b s).2.1 φ (hs (Finset.mem_singleton_self φ))⟩).filter_mono
    exact Ultrafilter.of_le _
  obtain ⟨s,hs⟩ := (h _ u x y eq (Eventually.of_forall fun s => (b s).1)).exists
  exact (b s).2.2 hs

end MonoidTrace
end
