module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Logic.PowersOfTwo.BinarySymmetry

/-!
# Reversing the Laurent exponent

The sign of the second exponent can be reversed for every boundary
subgroup of the integers. This symmetry moves the element 2t.
-/

@[expose] public section
noncomputable section
namespace MonoidTrace
open FirstOrder FirstOrder.Language OMA.S_mo_484017
set_option autoImplicit false

variable {ι κ : Type} {D : Submonoid ℂ}

namespace Laurent

variable {t : ℂ}

lemma coordinates (ht : Transcendental ℚ t) {m n : ℕ} {i j : ℤ}
    (h : (2:ℂ)^m * t^i = 2^n * t^j) : m = n ∧ i = j := by
  classical
  have p : Finsupp.single i ((2:ℚ)^m) = Finsupp.single j ((2:ℚ)^n) := by
    apply laurent_independent ht
    simp only [Finsupp.linearCombination_single,Algebra.smul_def]
    simpa using h
  have e : i = j := by
    by_contra ne
    have := congrArg (fun f : ℤ →₀ ℚ => f i) p
    simp [Ne.symm ne] at this
  subst j
  have a := congrArg (fun f : ℤ →₀ ℚ => f i) p
  simp only [Finsupp.single_eq_same] at a
  exact ⟨(pow_right_strictMono₀ (by norm_num : 1 < (2:ℚ))).injective a,rfl⟩

theorem reverse (ht : Transcendental ℚ t) (H : AddSubgroup ℤ) :
    ∃ f : boundaryMonoid t H ht.ne_zero → boundaryMonoid t H ht.ne_zero,
      ∀ (x : boundaryMonoid t H ht.ne_zero) (m : ℕ) (i : ℤ),
        (x:ℂ) = (2:ℂ)^m * t^i → (f x:ℂ) = 2^m * t^(-i) := by
  let E := boundaryMonoid t H ht.ne_zero
  choose m i p q using (fun x : E => x.property)
  refine ⟨fun x => ⟨2^(m x) * t^(-(i x)),m x,-i x,(p x).imp_right H.neg_mem,rfl⟩,?_⟩
  intro x n j h
  obtain ⟨a,b⟩ := coordinates ht ((q x).symm.trans h)
  change (2:ℂ)^(m x) * t^(-(i x)) = _
  rw [a,b]

theorem nonrigid (ht : Transcendental ℚ t) (H : AddSubgroup ℤ) :
    ¬Rigid (boundaryMonoid t H ht.ne_zero) := by
  let E := boundaryMonoid t H ht.ne_zero
  obtain ⟨f,hf⟩ := reverse ht H
  have two := boundary_two ht.ne_zero H
  have inv : Function.Involutive f := by
    intro x
    obtain ⟨m,i,_,e⟩ := x.property
    apply Subtype.ext
    rw [hf _ m (-i) (hf x m i e),neg_neg,← e]
  have fixed : f ⟨2,two⟩ = ⟨2,two⟩ := Subtype.ext (by
    rw [hf _ 1 0 (by simp)]
    simp)
  have prod (x y : E) : f (x*y) = f x * f y := by
    obtain ⟨m,i,_,e⟩ := x.property
    obtain ⟨n,j,_,a⟩ := y.property
    have z : ((x*y : E):ℂ) = 2^(m+n) * t^(i+j) := by
      change (x:ℂ) * (y:ℂ) = _
      rw [e,a,pow_add,zpow_add₀ ht.ne_zero,mul_mul_mul_comm]
    apply Subtype.ext
    change (f (x*y):ℂ) = (f x:ℂ) * (f y:ℂ)
    rw [hf _ _ _ z,hf x _ _ e,hf y _ _ a,neg_add,pow_add,zpow_add₀ ht.ne_zero,
      mul_mul_mul_comm]
  obtain ⟨e,he⟩ := binary_involution
    (laurent_dissociated _ ht (boundary_subset ht.ne_zero H)) two f inv fixed prod
  intro r
  let x : E := ⟨2^1 * t^(1:ℤ),1,1,.inl (by decide),rfl⟩
  have q := hf x 1 1 rfl
  rw [← he,r e] at q
  have bad : (1:ℤ) = -1 := (coordinates ht
    (show (2:ℂ)^1 * t^(1:ℤ) = 2^1 * t^(-(1:ℤ)) from q)).2
  omega

end Laurent

theorem boundary_separation {t : ℂ} (ht : Transcendental ℚ t) (H : AddSubgroup ℤ) :
    Conservative (boundaryMonoid t H ht.ne_zero) ∧ ¬Parameters (boundaryMonoid t H ht.ne_zero) :=
  ⟨boundary_conservative ht H,fun p => Laurent.nonrigid ht H p.named.rigid⟩

end MonoidTrace
end
