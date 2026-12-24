module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Logic.PowersOfTwo.AgreedFractions

/-!
# Correspondences of generated fields

Agreement on zero sets suffices for a unique field isomorphism
carrying one family of generators to the other.
-/

@[expose] public section
noncomputable section
namespace MonoidTrace
open FirstOrder FirstOrder.Language OMA.S_mo_484017
set_option autoImplicit false

variable {K : Type} [Field K]

private theorem total (A B : Set K) (R : K → K → Prop)
    (gen : ∀ a : A, ∃ b : B, R a b) (unit : R 1 1)
    (neg : ∀ {x y}, R x y → R (-x) (-y))
    (inv : ∀ {x y}, R x y → R x⁻¹ y⁻¹)
    (add : ∀ {x y z w}, R x y → R z w → R (x+z) (y+w))
    (mul : ∀ {x y z w}, R x y → R z w → R (x*z) (y*w))
    (u : Subfield.closure A) : ∃ v : Subfield.closure B, R u v := by
  obtain ⟨x,hx⟩ := u
  change ∃ v : Subfield.closure B, R x v
  induction hx using Subfield.closure_induction with
  | mem a ha =>
    obtain ⟨b,hb⟩ := gen ⟨a,ha⟩
    exact ⟨embed B b,hb⟩
  | one => exact ⟨1,unit⟩
  | add a b _ _ ha hb =>
    obtain ⟨i,hi⟩ := ha
    obtain ⟨j,hj⟩ := hb
    exact ⟨i+j,add hi hj⟩
  | mul a b _ _ ha hb =>
    obtain ⟨i,hi⟩ := ha
    obtain ⟨j,hj⟩ := hb
    exact ⟨i*j,mul hi hj⟩
  | neg a _ ha =>
    obtain ⟨i,hi⟩ := ha
    exact ⟨-i,neg hi⟩
  | inv a _ ha =>
    obtain ⟨i,hi⟩ := ha
    exact ⟨i⁻¹,inv hi⟩

variable {A B : Set K}

theorem Agreement.extend (e : Agreement K)
    (l : ∀ x : A, ∃ y : B, e.R x y) (r : ∀ y : B, ∃ x : A, e.R x y) :
    ∃ F : Subfield.closure A ≃+* Subfield.closure B,
      ∀ (x : A) (y : B), e.R x y → F (embed A x) = embed B y := by
  have lo := total A B (Ratio e) (fun x => (l x).imp (fun _ h => Agreement.ratio h))
    (Agreement.ratio e.one) Ratio.neg Ratio.inv Ratio.add Ratio.mul
  have hi := total B A (fun y x => Ratio e x y)
    (fun y => (r y).imp (fun _ h => Agreement.ratio h))
    (Agreement.ratio e.one) (fun h => h.neg) (fun h => h.inv)
    (fun p q => p.add q) (fun p q => p.mul q)
  choose f hf using lo
  have inj : Function.Injective f := by
    intro x y h
    exact Subtype.ext (((hf x).unique (hf y)).mpr (congrArg Subtype.val h))
  have sur : Function.Surjective f := by
    intro y
    obtain ⟨x,hx⟩ := hi y
    exact ⟨x,Subtype.ext (((hf x).unique hx).mp rfl)⟩
  let F : Subfield.closure A ≃+* Subfield.closure B :=
    { toEquiv := Equiv.ofBijective f ⟨inj,sur⟩
      map_mul' := fun a b =>
        Subtype.ext (((hf (a*b)).unique ((hf a).mul (hf b))).mp rfl)
      map_add' := fun a b =>
        Subtype.ext (((hf (a+b)).unique ((hf a).add (hf b))).mp rfl) }

  exact ⟨F,fun x y h => Subtype.ext
    (((hf (embed A x)).unique (Agreement.ratio h)).mp rfl)⟩

theorem on_generators {F G : Subfield.closure A ≃+* Subfield.closure B}
    (h : ∀ x : A, F (embed A x) = G (embed A x)) : F = G := by
  ext u : 1
  obtain ⟨x,hx⟩ := u
  induction hx using Subfield.closure_induction with
  | mem x hx => exact h ⟨x,hx⟩
  | one => exact (map_one F).trans (map_one G).symm
  | add a b ha hb h₁ h₂ =>
    exact (map_add F ⟨a,ha⟩ ⟨b,hb⟩).trans ((congrArg₂ (· + ·) h₁ h₂).trans
      (map_add G ⟨a,ha⟩ ⟨b,hb⟩).symm)
  | mul a b ha hb h₁ h₂ =>
    exact (map_mul F ⟨a,ha⟩ ⟨b,hb⟩).trans ((congrArg₂ (· * ·) h₁ h₂).trans
      (map_mul G ⟨a,ha⟩ ⟨b,hb⟩).symm)
  | neg a ha h =>
    exact (map_neg F ⟨a,ha⟩).trans
      ((congrArg Neg.neg h).trans (map_neg G ⟨a,ha⟩).symm)
  | inv a ha h =>
    exact (map_inv₀ F ⟨a,ha⟩).trans
      ((congrArg Inv.inv h).trans (map_inv₀ G ⟨a,ha⟩).symm)

theorem Agreement.onRange {I : Type} (e : Agreement K) (x y : I → K)
    (h : ∀ i, e.R (x i) (y i)) :
    ∃! F : Subfield.closure (Set.range x) ≃+* Subfield.closure (Set.range y),
      ∀ i, F (embed (Set.range x) ⟨x i,i,rfl⟩) = embed (Set.range y) ⟨y i,i,rfl⟩ := by
  obtain ⟨F,hF⟩ := e.extend (A:=Set.range x) (B:=Set.range y)
    (by rintro ⟨_,i,rfl⟩; exact ⟨⟨_,i,rfl⟩,h i⟩)
    (by rintro ⟨_,i,rfl⟩; exact ⟨⟨_,i,rfl⟩,h i⟩)
  have p (i : I) : F (embed (Set.range x) ⟨x i,i,rfl⟩) = embed (Set.range y) ⟨y i,i,rfl⟩ :=
    hF ⟨_,i,rfl⟩ ⟨_,i,rfl⟩ (h i)
  refine ⟨F,p,fun G q => on_generators ?_⟩
  rintro ⟨_,i,rfl⟩
  exact (q i).trans (p i).symm

end MonoidTrace
end
