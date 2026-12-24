module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Algebra.GroupRingTorsion.TorsionSpec

/-!
# Two presentations of the algebraic tensor product

The ordinary group algebra acts by finite sums. Balancing by group elements
already gives its whole relation space, even for noncommuting groups.

For abelian groups the group ring is commutative. We compare directly with
Mathlib's tensor over this ring. We first identify the kernel of change of
scalars for commutative algebras. We also turn the nonvanishing test on
the binary grid into an injective additive homomorphism from a direct sum.
-/

@[expose] public section

open scoped TensorProduct
namespace TensorBalance

section Extension
variable (R A S : Type) [CommRing R] [CommRing A] [CommRing S]
  [Algebra R S] [Algebra A S]

noncomputable def rel : Submodule R (S ⊗[R] S) :=
  Submodule.span R {t | ∃ (a b : S) (u : A),
    t = ((a * algebraMap A S u) ⊗ₜ[R] b) - (a ⊗ₜ[R] (algebraMap A S u * b))}

noncomputable def pair :
    S →+ S →+ ((S ⊗[R] S) ⧸ rel R A S) :=
  LinearMap.toAddMonoidHom'.comp
    ((TensorProduct.mk R _ _).compr₂ (rel R A S).mkQ).toAddMonoidHom

theorem pair_balance (u : A) (a b : S) :
    pair R A S (u • a) b = pair R A S a (u • b) := by
  apply (Submodule.Quotient.eq (rel R A S)).mpr
  refine Submodule.subset_span ⟨a, b, u, ?_⟩
  simp only [TensorProduct.mk_apply, Algebra.smul_def, mul_comm (algebraMap A S u) a]

noncomputable def fromTensor : S ⊗[A] S →+ ((S ⊗[R] S) ⧸ rel R A S) :=
  TensorProduct.liftAddHom (pair R A S) (pair_balance R A S)

variable [Algebra R A] [IsScalarTower R A S]

noncomputable def project : S ⊗[R] S →ₗ[R] S ⊗[A] S :=
  TensorProduct.mapOfCompatibleSMul A R R S S

theorem project_tmul (a b : S) :
    project R A S (a ⊗ₜ[R] b) = a ⊗ₜ[A] b := rfl

theorem from_project (x : S ⊗[R] S) :
    fromTensor R A S (project R A S x) = (rel R A S).mkQ x := by
  induction x using TensorProduct.inductionOn with
  | tmul a b => rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]

theorem ker_project : (project R A S).ker = rel R A S := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · intro x hx
    exact (Submodule.Quotient.mk_eq_zero _).mp ((from_project R A S x).symm.trans
      ((congrArg (fromTensor R A S) (LinearMap.mem_ker.mp hx)).trans (map_zero _)))
  · rintro t ⟨a, b, u, rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [map_sub, project_tmul, project_tmul, mul_comm a, ← Algebra.smul_def,
      ← Algebra.smul_def, TensorProduct.smul_tmul, sub_self]

theorem onto_project : Function.Surjective (project R A S) :=
  TensorProduct.mapOfCompatibleSMul_surjective _ _ _ _ _

end Extension

/-- Saturation of a submodule under positive integers tests additive torsion. -/
theorem quotient_torsion {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (N : Submodule R M) :
    (∀ (n : ℕ) (x : M), 0 < n → n • x ∈ N → x ∈ N) ↔ IsAddTorsionFree (M ⧸ N) := by
  constructor
  · intro h
    constructor
    intro n hn a b _ he
    obtain ⟨x, hx⟩ := N.mkQ_surjective (a - b)
    rw [← sub_eq_zero, ← hx, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    apply h n x (Nat.pos_of_ne_zero hn)
    rw [← Submodule.Quotient.mk_eq_zero N, ← Submodule.mkQ_apply, map_nsmul, hx,
      smul_sub, he, sub_self]
  · intro h n x hn hx
    rw [← Submodule.Quotient.mk_eq_zero N, ← Submodule.mkQ_apply, map_nsmul,
      nsmul_eq_zero_iff_right hn.ne'] at hx
    exact (Submodule.Quotient.mk_eq_zero N).mp hx

end TensorBalance

open scoped TensorProduct
open OMA.S_mo_300445
namespace TensorBalance

variable (R : Type) [CommRing R] {G : Type} [Group G] [TopologicalSpace G] (Γ : Subgroup G)

/-- The subgroup and its ordinary group ring impose precisely the same relations. -/
theorem balance_span : balancedRelations R Γ = ringRelations R Γ := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro t ⟨a, b, γ, rfl⟩
    refine Submodule.subset_span ⟨a, b, MonoidAlgebra.of R Γ γ, ?_⟩
    simp only [incl, MonoidAlgebra.lift_of]
    rfl
  · refine Submodule.span_le.mpr ?_
    rintro t ⟨a, b, u, rfl⟩
    induction u using MonoidAlgebra.induction_on with
    | of γ =>
      simp only [incl, MonoidAlgebra.lift_of]
      exact Submodule.subset_span ⟨a, b, γ, rfl⟩
    | add u v hu hv =>
      rw [map_add, mul_add, add_mul, TensorProduct.add_tmul, TensorProduct.tmul_add,
        add_sub_add_comm (α := (Completed R G ⊗[R] Completed R G))]
      exact (balancedRelations R Γ).add_mem hu hv
    | smul r u hu =>
      simpa only [map_smul, mul_smul_comm, smul_mul_assoc, TensorProduct.tmul_smul,
        ← TensorProduct.smul_tmul', smul_sub] using! (balancedRelations R Γ).smul_mem r hu

section Commutative

variable {H : Type} [CommGroup H] [TopologicalSpace H] (Δ : Subgroup H)

/-- The algebra on the completed ring induced by the ordinary subgroup ring. -/
@[instance_reducible] noncomputable def groupRingAlgebra :
    Algebra (MonoidAlgebra R Δ) (Completed R H) :=
  (incl R Δ).toRingHom.toAlgebra

attribute [local instance] groupRingAlgebra

local instance ringTower : IsScalarTower R (MonoidAlgebra R Δ) (Completed R H) :=
  IsScalarTower.of_algebraMap_eq fun r => ((incl R Δ).commutes r).symm

theorem kernel :
    (project R (MonoidAlgebra R Δ) (Completed R H)).ker = balancedRelations R Δ :=
  (ker_project R (MonoidAlgebra R Δ) (Completed R H)).trans (balance_span R Δ).symm

theorem onto : Function.Surjective (project R (MonoidAlgebra R Δ) (Completed R H)) :=
  onto_project _ _ _

/-- For an abelian group, change of base has kernel the displayed balance span. -/
theorem comparison :
    ∃ π : (Completed R H ⊗[R] Completed R H) →ₗ[R]
          (Completed R H ⊗[MonoidAlgebra R Δ] Completed R H),
      (∀ a b : Completed R H, π (a ⊗ₜ[R] b) = a ⊗ₜ[MonoidAlgebra R Δ] b) ∧
      Function.Surjective π ∧ π.ker = balancedRelations R Δ :=
  ⟨project R (MonoidAlgebra R Δ) (Completed R H),
    project_tmul _ _ _, onto R Δ, kernel R Δ⟩

end Commutative
end TensorBalance

namespace BinaryGrid

variable {M ι : Type} [AddCommGroup M]

noncomputable def cyclic (z : M) (hz : (2 : ℕ) • z = 0) : ZMod 2 →+ M :=
  ZMod.lift 2 ⟨zmultiplesHom M z, by simpa only [zmultiplesHom_apply, natCast_zsmul]⟩

theorem cyclic_nonzero (z : M) (hz : (2 : ℕ) • z = 0) {a : ZMod 2} (ha : a ≠ 0) :
    cyclic z hz a = z := by
  rw [(show ∀ x : ZMod 2, x ≠ 0 → x = ((1 : ℤ) : ZMod 2) by decide) a ha,
    cyclic, ZMod.lift_coe]
  exact one_zsmul z

/-- A binary independent family gives a direct sum which survives reduction modulo two. -/
theorem embedding (z : ι → M) (hz : ∀ i, (2 : ℕ) • z i = 0)
    (hind : ∀ s : Finset ι, s.Nonempty → ∀ w : M, ∑ t ∈ s, z t ≠ (2 : ℕ) • w) :
    ∃ f : (ι →₀ ZMod 2) →+ M, Function.Injective f ∧
      ∀ v, v ≠ 0 → ∀ w : M, f v ≠ (2 : ℕ) • w := by
  let f := Finsupp.liftAddHom (fun i => cyclic (z i) (hz i))
  have eval (v : ι →₀ ZMod 2) : f v = ∑ t ∈ v.support, z t :=
    Finset.sum_congr rfl fun i hi => cyclic_nonzero (z i) (hz i) (Finsupp.mem_support_iff.mp hi)
  have h (v : ι →₀ ZMod 2) (hv : v ≠ 0) (w : M) : f v ≠ (2 : ℕ) • w :=
    fun he => hind v.support (Finsupp.support_nonempty_iff.mpr hv) w ((eval v).symm.trans he)
  exact ⟨f, (injective_iff_map_eq_zero f).mpr fun v he =>
    by_contra fun hv => h v hv 0 (he.trans (smul_zero (2 : ℕ)).symm), h⟩

/-- Pass from representatives modulo a kernel to elements of the target. -/
theorem transport {R N : Type} [CommRing R] [Module R M] [AddCommGroup N] [Module R N]
    {B : Submodule R M} (π : M →ₗ[R] N) (hπ : Function.Surjective π) (hker : π.ker = B)
    (z : ι → M) (hz : ∀ i, (2 : ℕ) • z i ∈ B)
    (hind : ∀ s : Finset ι, s.Nonempty → ∀ w : M, ∑ t ∈ s, z t - (2 : ℕ) • w ∉ B) :
    ∃ u : ι → N, (∀ i, (2 : ℕ) • u i = 0) ∧
      ∀ s : Finset ι, s.Nonempty → ∀ w : N, ∑ t ∈ s, u t ≠ (2 : ℕ) • w := by
  subst B
  refine ⟨fun i => π (z i), fun i =>
    (map_nsmul π 2 (z i)).symm.trans (LinearMap.mem_ker.mp (hz i)), ?_⟩
  intro s hs w
  obtain ⟨x, rfl⟩ := hπ w
  simpa only [LinearMap.mem_ker, map_sub, map_sum, map_nsmul, sub_eq_zero] using hind s hs x

end BinaryGrid
