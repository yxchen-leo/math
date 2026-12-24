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
# 2-torsion in an algebraic tensor of completed group rings

Andrei Jaikin asked on MathOverflow (question 300445) whether the tensor is
always torsion-free as an abelian group. We negate the universal assertion,
compare the two presentations of the tensor, and give a free abelian rank-six
example for the 2-adic plane containing a countable direct sum of cyclic groups
of order two. The statement of Target adapts the formalization by @romechenko
in Open Math Agents. See the README and formalization.yaml for exact sources.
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

/-- The group element of the completed group algebra at all quotient stages. -/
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

variable {H : Type} [CommGroup H] [TopologicalSpace H] (Δ : Subgroup H)

/-- The algebra on the completed ring induced by the ordinary subgroup ring. -/
@[instance_reducible] noncomputable def groupRingAlgebra :
    Algebra (MonoidAlgebra R Δ) (Completed R H) :=
  (incl R Δ).toRingHom.toAlgebra

attribute [local instance] groupRingAlgebra

/-- Scalar multiplication by R agrees with restriction along the ring maps. -/
local instance ringTower : IsScalarTower R (MonoidAlgebra R Δ) (Completed R H) :=
  IsScalarTower.of_algebraMap_eq fun r => ((incl R Δ).commutes r).symm

end TensorBalance

namespace TensorBalance

section General

variable (R A S : Type) [CommRing R] [Ring A] [Ring S] [Algebra R A] [Algebra R S]
  (ι : A →ₐ[R] S)

/-- The relations for right multiplication in the first copy and left
multiplication in the second, with no commutativity assumption on A or S. -/
noncomputable def relations : Submodule R (S ⊗[R] S) :=
  Submodule.span R {z | ∃ (a b : S) (u : A),
    z = ((a * ι u) ⊗ₜ[R] b) - (a ⊗ₜ[R] (ι u * b))}

/-- The tensor has the defining property over A. The elementary pair
is additive in each argument and balanced for each u in A. -/
def IsTensorPresentation : Prop :=
  let N := relations R A S ι
  let q := fun (a b : S) => N.mkQ (a ⊗ₜ[R] b)
  (∀ a a' b, q (a+a') b = q a b + q a' b) ∧
  (∀ a b b', q a (b+b') = q a b + q a b') ∧
  (∀ a b u, q (a * ι u) b = q a (ι u * b)) ∧
  ∀ (B : Type) [AddCommGroup B] (f : S →+ S →+ B),
    (∀ a b u, f (a * ι u) b = f a (ι u * b)) →
      ∃! F : ((S ⊗[R] S) ⧸ N) →+ B, ∀ a b : S, F (q a b) = f a b

end General

/-- Canonical quotient, keeping the scalar ring and module explicit. -/
abbrev Factor {K M : Type} [CommRing K] [AddCommGroup M] [Module K M]
    (N : Submodule K M) := M ⧸ N

variable (R : Type) [CommRing R] {G : Type} [Group G] [TopologicalSpace G] (Γ : Subgroup G)

abbrev RingTensor := Factor (K := R) (M := Completed R G ⊗[R] Completed R G)
  (ringRelations R Γ)

/-- The quotient for the ordinary subgroup ring satisfies the universal
property of an algebraic tensor product, also for noncommutative groups. -/
theorem ring_presentation :
    IsTensorPresentation R (MonoidAlgebra R Γ) (Completed R G) (incl R Γ) := by
  sorry

/-- The relation space in the universal property is the one used in the
torsion test. -/
theorem relation_space :
    relations R (MonoidAlgebra R Γ) (Completed R G) (incl R Γ) =
      balancedRelations R Γ := by
  sorry

/-- Over the p-adic integers it suffices to test multiplication by p. -/
theorem prime_test (p : ℕ) [Fact p.Prime] (M : Type) [AddCommGroup M]
    [Module (PadicInt p) M] :
    IsAddTorsionFree M ↔ Function.Injective (fun x : M => p • x) := by
  sorry

end TensorBalance

namespace GroupRingTorsionClaim

/-- A negative answer to Andrei Jaikin's universal question on MathOverflow. -/
theorem counterexample : ¬ OMA.S_mo_300445.Target := by
  sorry

/-- The additive 2-adic plane, written multiplicatively to form its group algebra. -/
abbrev Plane := Multiplicative (PadicInt 2 × PadicInt 2)

/-- The completed group ring of the plane with 2-adic coefficients. -/
abbrev Series := ↥(Completed (PadicInt 2) Plane)

/-- For arbitrary groups, balancing by group elements gives exactly the
relations generated by balancing by all finite group-ring combinations. -/
theorem balance_span (R : Type) [CommRing R] {G : Type} [Group G]
    [TopologicalSpace G] (Γ : Subgroup G) :
    balancedRelations R Γ = TensorBalance.ringRelations R Γ := by
  sorry

/-- The additive quotient of a module by the indicated relation submodule. -/
abbrev Modulo {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (N : Submodule R M) := M ⧸ N

/-- For each group and subgroup separately, the saturation test in Target
is equivalent to additive torsion-freeness of the quotient balancing by every
element of the ordinary subgroup ring. Neither group needs to be abelian. -/
theorem torsion_criterion (R : Type) [CommRing R] {G : Type} [Group G]
    [TopologicalSpace G] (Γ : Subgroup G) :
    (∀ (n : ℕ) (x : Completed R G ⊗[R] Completed R G),
      0 < n → n • x ∈ balancedRelations R Γ → x ∈ balancedRelations R Γ) ↔
    IsAddTorsionFree (Modulo (R := R) (M := Completed R G ⊗[R] Completed R G)
      (TensorBalance.ringRelations R Γ)) := by
  sorry

attribute [local instance] TensorBalance.groupRingAlgebra TensorBalance.ringTower

/-- For an abelian group, the algebraic tensor over its subgroup ring is the
quotient by precisely these relations. The comparison sends each pure tensor
to the pure tensor formed by the same two elements. -/
theorem comparison (R : Type) [CommRing R] {H : Type} [CommGroup H]
    [TopologicalSpace H] (Δ : Subgroup H) :
    ∃ π : (Completed R H ⊗[R] Completed R H) →ₗ[R]
          (Completed R H ⊗[MonoidAlgebra R Δ] Completed R H),
      (∀ a b : Completed R H, π (a ⊗ₜ[R] b) = a ⊗ₜ[MonoidAlgebra R Δ] b) ∧
      Function.Surjective π ∧ π.ker = balancedRelations R Δ := by
  sorry

/-- A dense free abelian subgroup of rank six with a binary grid of order-two
classes. Every nonempty finite subsum remains nonzero modulo twice the tensor. -/
theorem binary_family :
    ∃ (Γ : Subgroup Plane) (_ : Group.FG Γ), Dense (Γ : Set Plane) ∧
      Nonempty (Multiplicative (Fin 6 → ℤ) ≃* Γ) ∧
      ∃ z : ℕ × ℕ → (Series ⊗[MonoidAlgebra (PadicInt 2) Γ] Series),
        (∀ i, (2 : ℕ) • z i = 0) ∧
        ∀ s : Finset (ℕ × ℕ), s.Nonempty → ∀ w, ∑ t ∈ s, z t ≠ (2 : ℕ) • w := by
  sorry

/-- The case p = 2 and e = 1 of the direct-sum construction. The image of
every nonzero vector is still nonzero after reduction modulo two. -/
theorem direct_sum :
    ∃ (Γ : Subgroup Plane) (_ : Group.FG Γ), Dense (Γ : Set Plane) ∧
      Nonempty (Multiplicative (Fin 6 → ℤ) ≃* Γ) ∧
      ∃ f : ((ℕ × ℕ) →₀ ZMod 2) →+ (Series ⊗[MonoidAlgebra (PadicInt 2) Γ] Series),
        Function.Injective f ∧ ∀ v, v ≠ 0 → ∀ w, f v ≠ (2 : ℕ) • w := by
  sorry

/-- Jaikin's question in the quotient presentation of the algebraic tensor. -/
def Original : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G],
    (∀ U : OpenNormalSubgroup G, IsPGroup p (G ⧸ U.toSubgroup)) →
    ∀ (Γ : Subgroup G) [Group.FG Γ], Dense (Γ : Set G) →
      IsAddTorsionFree (TensorBalance.RingTensor (PadicInt p) Γ)

/-- The positive statements agree for all groups, including nonabelian groups. -/
theorem catalogue_iff_original : Target ↔ Original := by
  sorry

/-- Carry the disproof through the two presentations. -/
theorem original_false : ¬ Original := by
  sorry

/-- A direct counterexample in Mathlib's tensor over the commutative subgroup
ring. The group is the pro-2 plane and the subgroup is free of rank six. -/
theorem actual_torsion :
    ∃ (Γ : Subgroup Plane) (_ : Group.FG Γ), Dense (Γ : Set Plane) ∧
      Nonempty (Multiplicative (Fin 6 → ℤ) ≃* Γ) ∧
      ¬ IsAddTorsionFree (Series ⊗[MonoidAlgebra (PadicInt 2) Γ] Series) := by
  sorry

end GroupRingTorsionClaim

namespace IntegralGrid

variable {E : Type} [CommRing E]

/-- The remainder after the constant and linear terms is a multiple of z squared.
No cancellation or division in E is needed. -/
theorem binomial_remainder (m : ℕ) (z : E) :
    ∃ g : E, (1 + z) ^ m - 1 = (m : E) * z + z ^ 2 * g := by
  sorry

/-- The identities for one entry of the integral grid before imposing
the last two relations. Here q and v stand for x^j and y^k. -/
theorem entry_identities (q v m B₁ B₂ C₁ C₂ g₁ g₂ : E)
    (h₁ : q * B₁ = v * C₁) (h₂ : q * B₂ = v * C₂) :
    let T := q * (B₁ ^ 2 * C₂ * g₁ - B₂ ^ 2 * C₁ * g₂)
    let H₁ := m * (q * B₁) + (q * B₁) ^ 2 * g₁
    let H₂ := m * (q * B₂) + (q * B₂) ^ 2 * g₂
    q * T = H₁ * C₂ - H₂ * C₁ ∧
    v * T = H₁ * B₂ - H₂ * B₁ ∧
    T = v * C₁ * C₂ * (B₁ * g₁ - B₂ * g₂) := by
  sorry

/-- Annihilation in the balanced quotient. In particular the last
identity is integral and does not use cancellation of m. -/
theorem annihilation (q v m B₁ B₂ C₁ C₂ g₁ g₂ : E)
    (h₁ : q * B₁ = v * C₁) (h₂ : q * B₂ = v * C₂)
    (h₃ : m * (q * B₁) + (q * B₁) ^ 2 * g₁ = 0)
    (h₄ : m * (q * B₂) + (q * B₂) ^ 2 * g₂ = 0) :
    let T := q * (B₁ ^ 2 * C₂ * g₁ - B₂ ^ 2 * C₁ * g₂)
    q * T = 0 ∧ v * T = 0 ∧ m * T = 0 := by
  sorry

/-- The rectangular shifts reduce independence at every order m to the
order of a single corner modulo m. Indices in Lean start at zero. -/
theorem direct_sum (m : ℕ) (hm : 1 < m) (x y : E) (z : ℕ × ℕ → E)
    (h₀ : ∀ t, m • z t = 0)
    (hx : ∀ i j, x ^ (i+1) * z (i,j) = 0)
    (hy : ∀ i j, y ^ (j+1) * z (i,j) = 0)
    (ht : ∀ i j, x ^ i * y ^ j * z (i,j) = z (0,0))
    (hc : ∀ c : ℕ, 0 < c → c < m → ∀ w, c • z (0,0) ≠ m • w) :
    ∃ f : ((ℕ × ℕ) →₀ ZMod m) →+ E,
      (∀ t, f (Finsupp.single t 1) = z t) ∧ Function.Injective f ∧
      ∀ u, u ≠ 0 → ∀ w : E, f u ≠ m • w := by
  sorry

end IntegralGrid
