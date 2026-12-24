module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Logic.PowersOfTwo.MinimalCover

/-!
# Finite-unit criterion with an explicit arithmetic hypothesis

The finite-ratio hypothesis is the sole use of the unit equation theorem
in this direction. For finite monoids the proof needs no external input.
-/

@[expose] public section
noncomputable section
namespace MonoidTrace
open FirstOrder FirstOrder.Language OMA.S_mo_484017
set_option autoImplicit false

variable {ι κ : Type} {D : Submonoid ℂ}

lemma balance_diff (D : Submonoid ℂ) (s : Finset ι) (c : ι → Bool) :
    Diff (fun v : ι → D => balance s c v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [balance] using (PositiveSum.zero (D:=D) (ι:=ι)).diff
  | insert i s hi ih =>
    have z : Diff (fun v : ι → D => if c i then (v i:ℂ) else -(v i:ℂ)) := by
      cases he : c i
      · exact (Diff.var i).neg
      · exact Diff.var i
    simpa only [balance,Finset.sum_insert hi] using z.add ih

lemma Sums.minimal_test (h : Sums D) [Finite ι] (s : Finset ι) (c : ι → Bool) :
    Defined arithmeticLanguage (minimal s c (D:=D)) := by
  classical
  let _ := Fintype.ofFinite ι
  let J := {t : Finset ι // t ⊂ s ∧ t.Nonempty}
  have q := Defined.allOf (T:=fun t : J => fun v : ι → D => balance t.val c v ≠ 0)
    (fun t => ((balance_diff D t.val c).isZero h).neg)
  apply (((balance_diff D s c).isZero h).conj q).congr
  intro v
  exact and_congr_right fun _ =>
    ⟨fun p t ht he => p ⟨t,ht,he⟩,fun p t => p t.val t.property.1 t.property.2⟩

theorem trace_iff_minimal_cover (D : Submonoid ℂ) (hc : (D : Set ℂ).Countable) :
    Conservative D ↔ MinimalCover D := by
  rw [trace_iff_sums D hc]
  refine ⟨fun h ι _ s c _ => ?_,MinimalCover.sums⟩
  exact ⟨minimal s c,h.minimal_test s c,fun _ => id,fun _ u => u.1⟩

theorem trace_iff_extensions (D : Submonoid ℂ) (hz : (0:ℂ) ∉ D)
    (hc : (D : Set ℂ).Countable) (hr : FiniteRatios D) (ho : ProjectiveOrbits D) :
    Conservative D ↔ AutomorphismsExtend D := by
  refine ⟨fun h e => (extends_uniquely D h e).exists,fun a => ?_⟩
  exact (trace_iff_minimal_cover D hc).mpr (finite_cover D hz hr ho a)

theorem finite_unit_criterion (D : Submonoid ℂ) (hz : (0:ℂ) ∉ D)
    (fg : Monoid.FG D) (hu : Finite (↥D)ˣ) (hr : FiniteRatios D) :
    Conservative D ↔ AutomorphismsExtend D :=
  trace_iff_extensions D hz (countable_of_fg D fg) hr (projective_of_fg D hz fg hu)

theorem finite_criterion (D : Submonoid ℂ) (hz : (0:ℂ) ∉ D) [Finite D] :
    Conservative D ↔ AutomorphismsExtend D := by
  have fg : Monoid.FG D := Monoid.fg_iff.mpr
    ⟨Set.univ,Submonoid.closure_univ,Set.finite_univ⟩
  apply finite_unit_criterion D hz fg (Finite.of_injective (Units.val : (↥D)ˣ → D) Units.val_injective)
  intro ι _ s c j
  exact Set.finite_range _

end MonoidTrace
end
