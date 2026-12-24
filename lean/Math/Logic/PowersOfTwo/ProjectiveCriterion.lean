module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Logic.PowersOfTwo.ProjectiveField
public import Math.Logic.PowersOfTwo.TypeIsolation
public import Math.Logic.PowersOfTwo.UnitEquation

/-!
# An intrinsic criterion without a restriction on units

All minimal signed relations must be algebraic after normalization.
For tuples in finite definable sets of ratios, equality of projective
types must induce a field isomorphism. Conversely these two conditions
suffice whenever the group of fractions has the Mann property.
-/

@[expose] public section
noncomputable section
namespace MonoidTrace
open FirstOrder FirstOrder.Language OMA.S_mo_484017
set_option autoImplicit false

variable {ι κ : Type} {D : Submonoid ℂ}

variable {s : Finset ι} {x y : ι → D}

lemma normalized_zero (hz : (0:ℂ) ∉ D) (j : ↥s) (c : ι → Bool) (v : ι → D) :
    balance s c v = 0 ↔
      (∑ i : ↥s, if c i then normalized s j v i else -normalized s j v i) = 0 := by
  let f := fun i => if c i then (v i : ℂ) else -(v i:ℂ)
  let t := ∑ i : ↥s, if c i then normalized s j v i else -normalized s j v i
  have eq : balance s c v / (v j:ℂ) = (ratioField s j v).subtype t := by
    change (∑ i ∈ s, f i) / (v j:ℂ) = _
    unfold t
    rw [← Finset.sum_attach,Finset.sum_div,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [f]
    split
    · rfl
    · rw [neg_div]
      rfl
  have hv : (v j : ℂ) ≠ 0 := val_ne hz _
  have aux : (ratioField s j v).subtype t = 0 ↔ t = 0 :=
    ⟨fun h => Subtype.ext h,fun h => congrArg (ratioField s j v).subtype h⟩
  rw [← aux,← eq]
  simp [hv]

lemma Matched.transfer (hz : (0:ℂ) ∉ D) {j : ↥s} (c : ι → Bool) (h : Matched s j x y)
    (p : balance s c x = 0) : balance s c y = 0 := by
  obtain ⟨F,hF,_⟩ := h
  rw [normalized_zero hz j] at p ⊢
  simpa only [map_sum,map_zero,apply_ite F,map_neg,hF] using congrArg F p

theorem projective_criterion (D : Submonoid ℂ) (hz : (0:ℂ) ∉ D)
    (hc : (D : Set ℂ).Countable) (hr : FiniteRatios D) :
    Conservative D ↔ AlgebraicRelations D ∧ AlgebraicMatches D := by
  constructor
  · intro h
    exact ⟨h.sums.algebraic hz hr,fun _ _ _ j _ _ _ p => h.sums.match_ratios hz j p⟩
  · rintro ⟨a,t⟩
    apply (trace_iff_minimal_cover D hc).mpr
    exact cover_by_types D hz hr a
      (fun ι _ s j c x y hx h => (t ι s j x y hx h).transfer hz c)

theorem mann_criterion (D : Submonoid ℂ) (hz : (0:ℂ) ∉ D)
    (hc : (D : Set ℂ).Countable) (hm : Mann D) :
    Conservative D ↔ AlgebraicRelations D ∧ AlgebraicMatches D :=
  projective_criterion D hz hc (hm.finite_ratios hz)

end MonoidTrace
end
