module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Logic.PowersOfTwo.GermAgreement

/-!
# A field criterion that needs no unit equation theorem

Every pair of internally indistinguishable tuples in an ultrapower must
generate isomorphic subfields, with the coordinates matched in order.
Only the tuples are finite. The index set of the ultrapower is arbitrary.
-/

@[expose] public section
noncomputable section
namespace MonoidTrace
open FirstOrder FirstOrder.Language OMA.S_mo_484017
set_option autoImplicit false

variable {ι κ : Type} {D : Submonoid ℂ}

open Filter

theorem Conservative.ultra (h : Conservative D) : UltraCriterion D :=
  fun _ _ _ _ _ _ hx => h.sums.ultra_extend hx

variable {J : Type}

lemma sum_germ [Fintype ι] (u : Ultrafilter J) (x : J → κ → D) (a : ι → κ) :
    evalAlong u x (fun v => ∑ i, (v (a i) : ℂ)) =
      (tupleField u x).subtype (∑ i, generator u x (a i)) := by
  have eq : (fun v : κ → D => ∑ i, (v (a i) : ℂ)) =
      ∑ i, (fun v : κ → D => (v (a i) : ℂ)) := by
    funext v
    rw [Finset.sum_apply]
  rw [eq,map_sum,map_sum]
  rfl

lemma sum_test [Fintype ι] [Fintype κ] (u : Ultrafilter J) (x : J → ι ⊕ κ → D) :
    (∀ᶠ k in (u : Filter J), (∑ i, (x k (.inl i) : ℂ)) = ∑ j, (x k (.inr j) : ℂ)) ↔
      (∑ i, generator u x (.inl i)) = ∑ j, generator u x (.inr j) := by
  have t := evalAlong_eq u x (fun v => ∑ i, (v (.inl i):ℂ)) (fun v => ∑ j, (v (.inr j):ℂ))
  rw [sum_germ u x Sum.inl,sum_germ u x Sum.inr] at t
  exact t.symm.trans (tupleField u x).subtype.injective.eq_iff

theorem UltraCriterion.sums (t : UltraCriterion D) : Sums D := by
  intro ι κ _ _
  apply defined_of_transfer
  intro J u x y h hx
  obtain ⟨F,hF,_⟩ := t _ J u x y h
  rw [sum_test] at hx ⊢
  simpa only [map_sum,hF] using congrArg F hx

/-- No finite generation, unit group or ratio finiteness assumption. -/
theorem trace_iff_ultra (D : Submonoid ℂ) (hc : (D : Set ℂ).Countable) :
    Conservative D ↔ UltraCriterion D :=
  ⟨Conservative.ultra,fun h => (trace_iff_sums D hc).mpr h.sums⟩

end MonoidTrace
end
