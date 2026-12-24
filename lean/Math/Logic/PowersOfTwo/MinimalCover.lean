module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Logic.PowersOfTwo.OrbitBlocks

/-!
# From finitely many ratios to a definable cover

A cover only has to contain minimal zero sums. It may contain other
tuples, as long as their sums vanish as well.
-/

@[expose] public section
noncomputable section
namespace MonoidTrace
open FirstOrder FirstOrder.Language OMA.S_mo_484017
set_option autoImplicit false

variable {ι κ : Type} {D : Submonoid ℂ}

theorem cover_by_classes (D : Submonoid ℂ) (hz : (0:ℂ) ∉ D) (hr : FiniteRatios D)
    (test : ∀ (ι : Type) [Finite ι] (s : Finset ι) (_ : ↥s) (c : ι → Bool) (x : ι → D),
      minimal s c x → ∃ P : (ι → D) → Prop, Defined arithmeticLanguage P ∧
        (∀ y, proportional s x y → P y) ∧ (∀ y, P y → balance s c y = 0)) :
    MinimalCover D := by
  classical
  intro ι _ s c hs
  obtain ⟨j,hj⟩ := hs
  let k : ↥s := ⟨j,hj⟩
  let F := fun v : {x : ι → D // minimal s c x} =>
    fun i : ↥s => (v.val i : ℂ) / (v.val k : ℂ)
  have hf : (Set.range F).Finite := hr ι s c k
  let _ : Fintype (Set.range F) := hf.fintype
  let r := fun y : Set.range F => Classical.choose y.property
  choose T ht using (fun z : Set.range F => test ι s k c (r z).val (r z).property)
  refine ⟨fun v => ∃ y, T y v,Defined.anyOf (T := T) (fun y => (ht y).1),?_,?_⟩
  · intro x hx
    let u : {x : ι → D // minimal s c x} := ⟨x,hx⟩
    let y : Set.range F := ⟨F u,u,rfl⟩
    have hy : F (r y) = F u := Classical.choose_spec y.property
    exact ⟨y,(ht y).2.1 x (proportional.of_ratios hz k hy)⟩
  · rintro x ⟨y,h⟩
    exact (ht y).2.2 x h

theorem finite_cover (D : Submonoid ℂ) (hz : (0:ℂ) ∉ D) (hr : FiniteRatios D)
    (ho : ProjectiveOrbits D) (ha : AutomorphismsExtend D) : MinimalCover D :=
  cover_by_classes D hz hr fun ι _ s _ _ x hx =>
    ⟨block s x,ho ι s x,fun _ p => ⟨FirstOrder.Language.Equiv.refl arithmeticLanguage D,p⟩,
      fun _ h => block.vanish hz ha h hx.1⟩

lemma balance_split [DecidableEq ι] {s t : Finset ι} (ht : t ⊆ s)
    (c : ι → Bool) (v : ι → D) :
    balance (s \ t) c v + balance t c v = balance s c v :=
  Finset.sum_sdiff ht

lemma sdiff_lt [DecidableEq ι] {s t : Finset ι} (ht : t ⊆ s) (hne : t.Nonempty) :
    s \ t ⊂ s := by
  refine ⟨Finset.sdiff_subset,fun h => ?_⟩
  obtain ⟨i,hi⟩ := hne
  exact (Finset.mem_sdiff.mp (h (ht hi))).2 hi

theorem MinimalCover.define (h : MinimalCover D) [Finite ι] (s : Finset ι) (c : ι → Bool) :
    Defined arithmeticLanguage (fun v : ι → D => balance s c v = 0) := by
  classical
  let _ := Fintype.ofFinite ι
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|hs
    · exact Defined.trivial.congr (by simp [balance])
    obtain ⟨R,hR,hmin,hz⟩ := h ι s c hs
    let J := {t : Finset ι // t ⊂ s ∧ t.Nonempty}
    let T := fun t : J => fun v : ι → D =>
      balance t.val c v = 0 ∧ balance (s \ t.val) c v = 0
    have hd : ∀ t : J, Defined arithmeticLanguage (T t) :=
      fun t => (ih t.val t.property.1).conj
        (ih _ (sdiff_lt t.property.1.1 t.property.2))
    apply (hR.disj (Defined.anyOf hd)).congr
    intro v
    constructor
    · rintro (r|⟨t,ht,hc⟩)
      · exact hz v r
      · rw [← balance_split t.property.1.1,hc,ht,add_zero]
    · intro z
      by_cases ex : ∃ t : J, balance t.val c v = 0
      · obtain ⟨t,ht⟩ := ex
        right
        refine ⟨t,ht,?_⟩
        have b := balance_split t.property.1.1 c v
        rw [z,ht,add_zero] at b
        exact b
      · exact Or.inl (hmin v ⟨z,fun t ht he eq => ex ⟨⟨t,ht,he⟩,eq⟩⟩)

theorem MinimalCover.sums (h : MinimalCover D) : Sums D := by
  intro ι κ _ _
  apply (h.define Finset.univ (Sum.elim (fun _ : ι => true) (fun _ : κ => false))).congr
  intro v
  simp [balance,Fintype.sum_sum_type,Finset.sum_neg_distrib,← sub_eq_add_neg,sub_eq_zero]

end MonoidTrace
end
