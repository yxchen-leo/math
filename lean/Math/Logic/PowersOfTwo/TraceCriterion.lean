module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Logic.PowersOfTwo.MonomialSums
public import Math.Logic.PowersOfTwo.DyadicTrace

/-!
# Equality of sums is a complete test for countable monoids

The earlier boundedness theorem reduces the field quantifiers. We then
translate polynomial equalities using the additive test and bind the
remaining quantified variables over the monoid.
-/

@[expose] public section
noncomputable section
namespace MonoidTrace
open FirstOrder FirstOrder.Language OMA.S_mo_484017
set_option autoImplicit false

variable {ι κ : Type} {D : Submonoid ℂ}

variable {A : Type} {S : (A → ℂ) → Prop}

lemma polynomial {x : A → ℂ} (p : DyadicTrace.Expr S x) (m : (ι → D) → A)
    (h : ∀ f, S f → Diff (fun v => f (m v))) : Diff (fun v => x (m v)) := by
  induction p with
  | gen he => exact h _ he
  | zero => exact PositiveSum.zero.diff
  | one => exact PositiveSum.one.diff
  | add _ _ ih jh => exact ih.add jh
  | neg _ ih => exact ih.neg
  | mul _ _ ih jh => exact ih.mul jh

theorem Sums.translate (hs : Sums D) {P : A → Prop}
    (p : DyadicTrace.BD (D : Set ℂ) S P) (m : (ι → D) → A)
    (h : ∀ f, S f → Diff (fun v => f (m v))) :
    Defined arithmeticLanguage (fun v => P (m v)) := by
  induction p generalizing ι with
  | atom he => exact (polynomial he m h).isZero hs
  | neg _ ih => exact (ih m h).neg
  | conj _ _ ih jh => exact (ih m h).conj (jh m h)
  | someD _ ih =>
    have a := ih (ι := ι ⊕ Unit) (fun v => (m (v ∘ Sum.inl),v (.inr ()))) (by
      rintro _ (rfl | ⟨f,hf,rfl⟩)
      · exact Diff.var (D:=D) (Sum.inr () : ι ⊕ Unit)
      · exact (h _ hf).pull Sum.inl)
    apply a.bind.congr
    intro v
    exact ⟨fun ⟨w,hw⟩ => ⟨w (),hw⟩,fun ⟨u,hu⟩ => ⟨fun _ => u,hu⟩⟩

theorem Sums.internalize (hs : Sums D) (hc : (D : Set ℂ).Countable)
    (φ : expandedLanguage.Formula ι) :
    Defined arithmeticLanguage (fun v : ι → D =>
      @Formula.Realize expandedLanguage ℂ (ambientModel D) _ φ (fun i => (v i : ℂ))) := by
  apply hs.translate (DyadicTrace.bounded D hc φ) (fun v i => (v i : ℂ))
  rintro _ ⟨i,rfl⟩
  exact Diff.var i

/-- No finite generation or restriction on the group of units is needed. -/
theorem trace_iff_sums (D : Submonoid ℂ) (hc : (D : Set ℂ).Countable) :
    Conservative D ↔ Sums D := by
  refine ⟨Conservative.sums,fun hs n φ => ?_⟩
  obtain ⟨ψ,e⟩ := hs.internalize hc φ
  exact ⟨ψ,fun v => (e v).symm⟩

end MonoidTrace
end
