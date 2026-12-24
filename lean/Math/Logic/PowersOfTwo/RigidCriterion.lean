module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Logic.PowersOfTwo.ParameterCriterion
public import Math.Logic.PowersOfTwo.FiniteCriterion
public import Math.Logic.PowersOfTwo.UnitEquation

/-!
# Rigidity and external parameters

An internal definition of each singleton forces rigidity. Finite generation
and finitely many units give the converse by the orbit theorem.
-/

@[expose] public section
noncomputable section
namespace MonoidTrace
open FirstOrder FirstOrder.Language OMA.S_mo_484017
set_option autoImplicit false

variable {ι κ : Type} {D : Submonoid ℂ}

theorem Pointwise.rigid (p : Pointwise D) : Rigid D := by
  intro e a
  exact ((p a).symmetry e (fun _ => a) |>.mpr rfl).symm

theorem Rigid.extend (p : Rigid D) : AutomorphismsExtend D := by
  intro e
  refine ⟨RingEquiv.refl _,fun a => ?_⟩
  rw [p e]
  rfl

theorem rigid_iff_pointwise (D : Submonoid ℂ) (hz : (0:ℂ) ∉ D)
    (fg : Monoid.FG D) (hu : Finite (↥D)ˣ) : Rigid D ↔ Pointwise D := by
  refine ⟨fun p a => ?_,Pointwise.rigid⟩
  apply (generators_orbit D hz fg hu (fun _ : Unit => a)).congr
  intro v
  constructor
  · rintro ⟨e,he⟩
    exact (p e a).symm.trans (he ())
  · intro h
    exact ⟨FirstOrder.Language.Equiv.refl arithmeticLanguage D,fun _ => h⟩

theorem parameters_iff_rigid (D : Submonoid ℂ) (hz : (0:ℂ) ∉ D)
    (fg : Monoid.FG D) (hu : Finite (↥D)ˣ) (hr : FiniteRatios D) :
    Parameters D ↔ Rigid D := by
  refine ⟨fun p => p.named.rigid,fun p => ?_⟩
  exact (parameters_iff D (countable_of_fg D fg)).mpr
    ⟨(finite_unit_criterion D hz fg hu hr).mpr p.extend,(rigid_iff_pointwise D hz fg hu).mp p⟩

lemma Pointwise.orbits (p : Pointwise D) : ProjectiveOrbits D := by
  intro ι _ s x
  apply projective_of_orbit
  have h := Defined.allOf (T := fun i => fun v : ι → D => x i = v i)
    (fun i => (p (x i)).pull (fun _ => i))
  apply h.congr
  intro v
  refine ⟨fun q => ⟨FirstOrder.Language.Equiv.refl arithmeticLanguage D,q⟩,?_⟩
  rintro ⟨e,he⟩ i
  exact (p.rigid e (x i)).symm.trans (he i)

theorem parameters_iff_pointwise (D : Submonoid ℂ) (hz : (0:ℂ) ∉ D)
    (hc : (D : Set ℂ).Countable) (hr : FiniteRatios D) :
    Parameters D ↔ Pointwise D := by
  refine ⟨Parameters.named,fun p => (parameters_iff D hc).mpr ⟨?_,p⟩⟩
  exact (trace_iff_extensions D hz hc hr p.orbits).mpr p.rigid.extend

theorem mann_finite_units (D : Submonoid ℂ) (hz : (0:ℂ) ∉ D)
    (fg : Monoid.FG D) (hu : Finite (↥D)ˣ) (hm : Mann D) :
    (Conservative D ↔ AutomorphismsExtend D) ∧ (Parameters D ↔ Rigid D) :=
  ⟨finite_unit_criterion D hz fg hu (hm.finite_ratios hz),
    parameters_iff_rigid D hz fg hu (hm.finite_ratios hz)⟩

end MonoidTrace
end
