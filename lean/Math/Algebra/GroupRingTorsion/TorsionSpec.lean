module

public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MonoidAlgebra.Lift
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Set.Countable
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.PGroup
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Finiteness
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.RingTheory.AdicCompletion.RingHom
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.Baire.LocallyCompactRegular
public import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
/-!
# Torsion in a tensor product over a group ring

Source: https://mathoverflow.net/questions/300445
Credit: @romechenko
The standalone version narrowed imports and named the unasserted proposition
Target. This edition updates the module header and proof syntax for Lean 4.35.

The completed group algebra is the inverse limit of the ordinary group algebras
of the open normal quotients. The tensor product in the question is algebraic.
In the tensor product over the coefficient ring, imposing the balance relation
for each group element imposes it for the whole ordinary group algebra. A class
in the resulting quotient is zero exactly when its representative lies in the
submodule of balancing relations.
-/

@[expose] public section

open scoped TensorProduct

namespace OMA.S_mo_300445

variable (R : Type) [CommRing R] {G : Type} [Group G] [TopologicalSpace G]

/-- The ordinary group algebra at an open normal subgroup U.
For compact G the quotient group is finite. -/
abbrev Stage (U : OpenNormalSubgroup G) :=
  MonoidAlgebra R (G ⧸ U.toSubgroup)

/-- For U ≤ V, the algebra map induced by the projection from G/U to G/V. -/
noncomputable def transition {U V : OpenNormalSubgroup G} (h : U ≤ V) :
    Stage R U →ₐ[R] Stage R V :=
  MonoidAlgebra.mapDomainAlgHom R R
    (QuotientGroup.map U.toSubgroup V.toSubgroup (MonoidHom.id G) (fun _ hx => h hx))

/-- The compatible families in the product of all stages, with coordinatewise
operations. For compact profinite G this is the completed group algebra. -/
noncomputable def Completed (G : Type) [Group G] [TopologicalSpace G] :
    Subalgebra R (∀ U : OpenNormalSubgroup G, Stage R U) where
  carrier := {x | ∀ (U V : OpenNormalSubgroup G) (h : U ≤ V), transition R h (x U) = x V}
  zero_mem' := by
    intro U V h
    exact map_zero (transition R h)
  one_mem' := by
    intro U V h
    exact map_one (transition R h)
  add_mem' := by
    intro a b ha hb U V h
    change transition R h (a U + b U) = a V + b V
    rw [map_add, ha U V h, hb U V h]
  mul_mem' := by
    intro a b ha hb U V h
    change transition R h (a U * b U) = a V * b V
    rw [map_mul, ha U V h, hb U V h]
  algebraMap_mem' := by
    intro r U V h
    exact (transition R h).commutes r

/-- The family of basis elements at the images of g in all the quotients. -/
noncomputable def groupElement (g : G) : Completed R G :=
  ⟨fun U => MonoidAlgebra.of R (G ⧸ U.toSubgroup) (QuotientGroup.mk' U.toSubgroup g), by
    intro U V h
    simp [transition]; rfl⟩

/-- The algebraic span of the differences between right multiplication in
the first tensor factor and left multiplication in the second by a member
of Γ. No topological closure is taken. -/
noncomputable def balancedRelations (Γ : Subgroup G) :
    Submodule R (Completed R G ⊗[R] Completed R G) :=
  Submodule.span R {t | ∃ (a b : Completed R G) (γ : Γ),
    t = ((a * groupElement R (γ : G)) ⊗ₜ[R] b) -
        (a ⊗ₜ[R] (groupElement R (γ : G) * b))}

/-- The universal torsion-freeness assertion. The group is a compact Hausdorff
totally disconnected topological group whose open normal quotients are p-groups.
The subgroup is abstractly finitely generated and dense. For every positive
integer n, if n times a representative belongs to the relation span then so
does the representative itself. The coefficient ring is the p-adic integers. -/
def Target : Prop :=
    ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G]
      [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G],
      (∀ U : OpenNormalSubgroup G, IsPGroup p (G ⧸ U.toSubgroup)) →
      ∀ (Γ : Subgroup G) [Group.FG Γ], Dense (Γ : Set G) →
        ∀ (n : ℕ) (x : Completed (PadicInt p) G ⊗[PadicInt p] Completed (PadicInt p) G),
          0 < n → n • x ∈ balancedRelations (PadicInt p) Γ →
            x ∈ balancedRelations (PadicInt p) Γ

end OMA.S_mo_300445

open OMA.S_mo_300445

namespace TensorBalance

variable (R : Type) [CommRing R] {G : Type} [Group G] [TopologicalSpace G] (Γ : Subgroup G)

/-- The group element of the completed group algebra at all finite stages. -/
noncomputable def elementHom : G →* Completed R G where
  toFun := groupElement R
  map_one' := Subtype.ext (funext fun U =>
    (map_one ((MonoidAlgebra.of R _).comp (QuotientGroup.mk' U.toSubgroup))))
  map_mul' g h := Subtype.ext (funext fun U =>
    (map_mul ((MonoidAlgebra.of R _).comp (QuotientGroup.mk' U.toSubgroup)) g h))

/-- Extend the inclusion of the subgroup linearly to its ordinary group ring. -/
noncomputable def incl : MonoidAlgebra R Γ →ₐ[R] Completed R G :=
  MonoidAlgebra.lift R _ Γ ((elementHom R).comp Γ.subtype)

/-- Relations obtained by balancing by every element of the ordinary group ring. -/
noncomputable def ringRelations :
    Submodule R (Completed R G ⊗[R] Completed R G) :=
  Submodule.span R {t | ∃ (a b : Completed R G) (u : MonoidAlgebra R Γ),
    t = ((a * incl R Γ u) ⊗ₜ[R] b) - (a ⊗ₜ[R] (incl R Γ u * b))}

/-- Canonical quotient, keeping the scalar ring and module explicit. -/
abbrev Factor {K M : Type} [CommRing K] [AddCommGroup M] [Module K M]
    (N : Submodule K M) := M ⧸ N

abbrev RingTensor := Factor (K := R) (M := Completed R G ⊗[R] Completed R G)
  (ringRelations R Γ)

end TensorBalance

namespace GroupRingTorsionClaim

/-- Jaikin's question in the quotient presentation of the algebraic tensor. -/
def Original : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G],
    (∀ U : OpenNormalSubgroup G, IsPGroup p (G ⧸ U.toSubgroup)) →
    ∀ (Γ : Subgroup G) [Group.FG Γ], Dense (Γ : Set G) →
      IsAddTorsionFree (TensorBalance.RingTensor (PadicInt p) Γ)

end GroupRingTorsionClaim
