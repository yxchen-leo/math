module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Logic.PowersOfTwo.UltraCriterion
public import Mathlib.ModelTheory.Encoding

/-!
# One fixed ultrapower is enough

In the countable internal language, enumerate the formulas and separate
counterexamples to the first n tests. Every nonprincipal ultrafilter on
the natural numbers sees agreement on each fixed formula.
-/

@[expose] public section
noncomputable section
namespace MonoidTrace
open FirstOrder FirstOrder.Language OMA.S_mo_484017
set_option autoImplicit false

variable {ι κ : Type} {D : Submonoid ℂ}

open Filter

lemma symbols_countable : Countable arithmeticLanguage.Symbols := by
  have r : Countable (Σ n, ArithmeticRelation n) := by
    let f : Bool → Σ n, ArithmeticRelation n :=
      fun b => if b then ⟨3,.add⟩ else ⟨3,.mul⟩
    apply Function.Surjective.countable (f:=f)
    rintro ⟨n,t⟩
    cases t
    · exact ⟨true,rfl⟩
    · exact ⟨false,rfl⟩
  change Countable ((Σ _ : ℕ, Empty) ⊕ (Σ n, ArithmeticRelation n))
  infer_instance

lemma defined_of_sequences {L : Language.{0,0}} {M : Type} [L.Structure M]
    {P : (ι → M) → Prop} [Countable (L.Formula ι)]
    (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop)
    (h : ∀ x y : ℕ → ι → M, SameAlong L u x y →
      (∀ᶠ k in (u : Filter ℕ), P (x k)) → ∀ᶠ k in (u : Filter ℕ), P (y k)) :
    Defined L P := by
  classical
  by_contra hn
  let _ : Nonempty (L.Formula ι) := ⟨⊤⟩
  obtain ⟨f,hf⟩ := exists_surjective_nat (L.Formula ι)
  let s (n : ℕ) := (Finset.range n).image f
  have bad (n : ℕ) : ∃ v w : ι → M,
      P v ∧ (∀ φ ∈ s n, φ.Realize v ↔ φ.Realize w) ∧ ¬P w := by
    by_contra! a
    exact hn (defined_of_separates (s n) a)
  choose x y b using bad
  have eq : SameAlong L u x y := by
    intro φ
    obtain ⟨i,rfl⟩ := hf φ
    exact (eventually_atTop.mpr ⟨i+1,fun n hn' => (b n).2.1 (f i)
      (Finset.mem_image_of_mem f (Finset.mem_range.mpr hn'))⟩).filter_mono hu
  obtain ⟨n,hn'⟩ := (h x y eq (Eventually.of_forall fun n => (b n).1)).exists
  exact (b n).2.2 hn'

theorem SequenceTest.sums {u : Ultrafilter ℕ} (hu : (u : Filter ℕ) ≤ atTop)
    (t : SequenceTest D u) : Sums D := by
  let _ := symbols_countable
  intro ι κ _ _
  apply defined_of_sequences u hu
  intro x y h hx
  obtain ⟨F,hF,_⟩ := t _ x y h
  rw [sum_test] at hx ⊢
  simpa only [map_sum,hF] using congrArg F hx

theorem trace_iff_sequences (D : Submonoid ℂ) (hc : (D : Set ℂ).Countable)
    (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop) :
    Conservative D ↔ SequenceTest D u :=
  ⟨fun h ι _ => h.ultra ι ℕ u,fun t => (trace_iff_sums D hc).mpr (t.sums hu)⟩

end MonoidTrace
end
