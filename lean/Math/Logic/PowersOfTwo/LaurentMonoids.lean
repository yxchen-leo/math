module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Logic.PowersOfTwo.LaurentDirections
public import Math.Logic.PowersOfTwo.IndependentDirections

/-!
# Submonoids of a dyadic Laurent group

No assumption about the cone of exponent pairs is necessary.
This includes the examples with all vertical units and with only
every fifth vertical unit.
-/

@[expose] public section
noncomputable section
namespace MonoidTrace
open FirstOrder FirstOrder.Language OMA.S_mo_484017
set_option autoImplicit false

variable {ι κ : Type} {D : Submonoid ℂ}

theorem laurent_dissociated (D : Submonoid ℂ) {t : ℂ} (ht : Transcendental ℚ t)
    (h : (D : Set ℂ) ⊆ dyadicLaurent t) : Dissociated D := by
  choose p hp using fun v : D => h v.property
  exact Binary.dissociated (e := fun v => (p v).1) (g := fun v => (p v).2)
    (laurent_independent ht) (fun v => (hp v).symm)

theorem laurent_submonoid (D : Submonoid ℂ) {t : ℂ} (ht : Transcendental ℚ t)
    (two : (2:ℂ) ∈ D) (h : (D : Set ℂ) ⊆ dyadicLaurent t) : Conservative D :=
  binary_criterion D ((Set.countable_range _).mono h) two (laurent_dissociated D ht h)

theorem boundary_two {t : ℂ} (ht : t ≠ 0) (H : AddSubgroup ℤ) :
    (2:ℂ) ∈ boundaryMonoid t H ht :=
  ⟨1,0,.inl (by decide),by simp⟩

theorem boundary_subset {t : ℂ} (ht : t ≠ 0) (H : AddSubgroup ℤ) :
    (boundaryMonoid t H ht : Set ℂ) ⊆ dyadicLaurent t := by
  rintro _ ⟨m,i,_,rfl⟩
  exact ⟨⟨m,i⟩,by simp⟩

theorem boundary_conservative {t : ℂ} (ht : Transcendental ℚ t) (H : AddSubgroup ℤ) :
    Conservative (boundaryMonoid t H ht.ne_zero) :=
  laurent_submonoid _ ht (boundary_two ht.ne_zero H) (boundary_subset ht.ne_zero H)

end MonoidTrace
end
