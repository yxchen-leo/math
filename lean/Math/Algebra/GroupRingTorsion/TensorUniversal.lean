module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Algebra.GroupRingTorsion.TensorBridge

/-!
# The algebraic tensor over a noncommutative group ring

The additive universal property clarifies the meaning of the quotient in the
question. The prime reduction follows the idea of isaiahadams7 in Left to
Solve note 1255127. We use the prime-power decomposition of an integer.
-/

@[expose] public section

open scoped TensorProduct
open OMA.S_mo_300445

namespace TensorBalance

section General

variable (R A S : Type) [CommRing R] [Ring A] [Ring S] [Algebra R A] [Algebra R S]
  (ι : A →ₐ[R] S)

/-- The relations for right multiplication in the first copy and left
multiplication in the second, with no commutativity assumption on A or S. -/
noncomputable def relations : Submodule R (S ⊗[R] S) :=
  Submodule.span R {z | ∃ (a b : S) (u : A),
    z = ((a * ι u) ⊗ₜ[R] b) - (a ⊗ₜ[R] (ι u * b))}

/-- The universal property for maps to an arbitrary abelian group. -/
theorem lift_unique {B : Type*} [AddCommGroup B]
    (f : S →+ S →+ B) (hf : ∀ (a b : S) (u : A),
      f (a * ι u) b = f a (ι u * b)) :
    ∃! F : ((S ⊗[R] S) ⧸ relations R A S ι) →+ B,
      ∀ a b : S, F ((relations R A S ι).mkQ (a ⊗ₜ[R] b)) = f a b := by
  have hs (r : R) (a b : S) : f (r • a) b = f a (r • b) := by
    simpa only [AlgHom.commutes, Algebra.smul_def, Algebra.commutes] using
      hf a b (algebraMap R A r)
  let g := TensorProduct.liftAddHom f hs
  have hz : ∀ x ∈ relations R A S ι, ∀ r : R, g (r • x) = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem _ he =>
      obtain ⟨a, b, u, rfl⟩ := he
      simp only [smul_sub, TensorProduct.smul_tmul', ← smul_mul_assoc, map_sub, g,
        TensorProduct.liftAddHom_tmul, hf, sub_self, implies_true]
    | zero => simp
    | add _ _ _ _ hy hz => simp [smul_add, hy, hz]
    | smul c _ _ hy => simp only [← mul_smul, hy, implies_true]
  have hk : (relations R A S ι).toAddSubgroup ≤ g.ker :=
    fun x hx => AddMonoidHom.mem_ker.mpr ((congrArg g (one_smul R x)).symm.trans (hz x hx 1))
  refine ⟨QuotientAddGroup.lift _ g hk, fun a b => rfl, ?_⟩
  intro F hF
  refine AddMonoidHom.ext fun z => ?_
  obtain ⟨t, rfl⟩ := (relations R A S ι).mkQ_surjective z
  change F ((relations R A S ι).mkQ t) = g t
  induction t using TensorProduct.inductionOn with
  | tmul a b => exact hF a b
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]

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

theorem presentation : IsTensorPresentation R A S ι := by
  refine ⟨?_, ?_, ?_, fun _ _ f hf => lift_unique R A S ι f hf⟩
  · simp only [TensorProduct.add_tmul, map_add, implies_true]
  · simp only [TensorProduct.tmul_add, map_add, implies_true]
  · exact fun a b u => (Submodule.Quotient.eq (relations R A S ι)).mpr
      (Submodule.subset_span ⟨a, b, u, rfl⟩)

end General

variable (R : Type) [CommRing R] {G : Type} [Group G] [TopologicalSpace G] (Γ : Subgroup G)

/-- The quotient for the ordinary subgroup ring satisfies the universal
property of an algebraic tensor product, also for noncommutative groups. -/
theorem ring_presentation :
    IsTensorPresentation R (MonoidAlgebra R Γ) (Completed R G) (incl R Γ) :=
  presentation R _ _ (incl R Γ)

/-- The relation space in the universal property is the one used in the
torsion test. -/
theorem relation_space :
    relations R (MonoidAlgebra R Γ) (Completed R G) (incl R Γ) =
      balancedRelations R Γ :=
  (balance_span R Γ).symm

/-- Over the p-adic integers it suffices to test multiplication by p. -/
theorem prime_test (p : ℕ) [Fact p.Prime] (M : Type) [AddCommGroup M]
    [Module (PadicInt p) M] :
    IsAddTorsionFree M ↔ Function.Injective (fun x : M => p • x) := by
  have hp : p.Prime := Fact.out
  refine ⟨fun h x y => h.eq_of_nsmul_eq_nsmul_of_addCommute hp.ne_zero (add_comm x y),
    fun hi => ⟨?_⟩⟩
  intro n hn a b _ h
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
  have hunit : IsUnit (m : PadicInt p) :=
    PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr
      (hp.coprime_iff_not_dvd.mpr hm))
  have hpow : Function.Injective (fun x : M => p ^ k • x) := by
    simpa only [smul_iterate] using hi.iterate k
  apply hunit.smul_left_cancel.mp
  apply hpow
  simpa only [Nat.cast_smul_eq_nsmul, mul_smul] using h

end TensorBalance
