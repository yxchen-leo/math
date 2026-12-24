module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Logic.PowersOfTwo.GeneratorTests

/-!
# The finite tuple of all units and irreducibles

A tuple of the same type induces a map by evaluating words. The map
is injective and permutes the finite set of generators.
-/

@[expose] public section
noncomputable section
namespace MonoidTrace
open FirstOrder FirstOrder.Language OMA.S_mo_484017
set_option autoImplicit false

variable {ι κ : Type} {D : Submonoid ℂ}

def listing (D : Submonoid ℂ) (a : atoms D) : D := a.val

lemma same_listing_defined (hu : (atoms D).Finite) :
    Defined arithmeticLanguage (fun w => SameType arithmeticLanguage (listing D) w) := by
  let _ : Fintype (atoms D) := hu.fintype
  let T := {v : atoms D → D | ∀ j, v j ∈ atoms D}
  have ht : T.Finite := Set.Finite.pi' (fun _ => hu)
  have hd : Defined arithmeticLanguage (fun v => v ∈ T) :=
    Defined.allOf (T:=fun j (v : atoms D → D) => v j ∈ atoms D) (atom_test D)
  exact finite_test ht hd (fun i => i.property)

lemma atom_word (hg : Submonoid.closure (atoms D) = ⊤) (a : D) :
    ∃ f : (atoms D → D) → D, Graph arithmeticLanguage f ∧ f (listing D) = a := by
  have ha : a ∈ Submonoid.closure (atoms D) := by rw [hg]; exact Submonoid.mem_top _
  induction ha using Submonoid.closure_induction with
  | mem a h => exact ⟨_,Graph.var (M:=D) (⟨a,h⟩ : atoms D),rfl⟩
  | one => exact ⟨_,monomial_one,rfl⟩
  | mul a b _ _ ha hb =>
    obtain ⟨f,hf,rfl⟩ := ha
    obtain ⟨g,hg,rfl⟩ := hb
    exact ⟨_,monomial_mul hf hg,rfl⟩

lemma relation_defined {n : ℕ} (r : arithmeticLanguage.Relations n) :
    Defined arithmeticLanguage (fun v : Fin n → D =>
      Structure.RelMap (L:=arithmeticLanguage) r v) := by
  refine ⟨Relations.formula (L := arithmeticLanguage) r (fun i => .var i),?_⟩
  intro v
  change ArithmeticRelation n at r
  cases r <;> rfl

theorem listing_orbit (hu : (atoms D).Finite) (hg : Submonoid.closure (atoms D) = ⊤)
    {v : atoms D → D} (ht : SameType arithmeticLanguage (listing D) v) :
    ∃ e : D ≃[arithmeticLanguage] D, ∀ a : atoms D, e a = v a := by
  classical
  choose t g h using atom_word hg
  let f (d : D) := t d v
  have inj : Function.Injective f := by
    intro a b he
    exact (h a).symm.trans (((ht.apply ((g a).equal (g b))).mpr he).trans (h b))
  have gen (a : atoms D) : f a = v a :=
    (ht.apply ((g a).equal (Graph.var a))).mp (h a)
  have hg' (a : atoms D) : f a ∈ atoms D := by
    rw [gen]
    exact (ht.apply (atom_test D a)).mp a.property
  let _ : Fintype (atoms D) := hu.fintype
  let u (a : atoms D) : atoms D := ⟨f a,hg' a⟩
  have iu : Function.Injective u :=
    fun _ _ h => Subtype.ext (inj (congrArg Subtype.val h))
  have prod (a b : D) : f a * f b = f (a*b) := by
    apply (ht.apply ((monomial_mul (g a) (g b)).equal (g (a*b)))).mp
    simp only [h]
  have sur : Function.Surjective f := by
    intro a
    have ha : a ∈ Submonoid.closure (atoms D) := by rw [hg]; exact Submonoid.mem_top _
    induction ha using Submonoid.closure_induction with
    | mem a ha =>
      obtain ⟨i,hi⟩ := Finite.surjective_of_injective iu ⟨a,ha⟩
      exact ⟨i,congrArg Subtype.val hi⟩
    | one => exact ⟨1,(ht.apply ((g 1).equal monomial_one)).mp (h 1)⟩
    | mul a b _ _ ha hb =>
      obtain ⟨x,rfl⟩ := ha
      obtain ⟨y,rfl⟩ := hb
      exact ⟨x*y,(prod x y).symm⟩
  let e : D ≃[arithmeticLanguage] D :=
    { toEquiv := Equiv.ofBijective f ⟨inj,sur⟩
      map_fun' := by intro n sym; exact nomatch sym
      map_rel' := by
        intro n r z
        have he := (ht.apply ((relation_defined (D:=D) r).substitute
          (f:=fun i => t (z i)) (fun i => g (z i)))).symm
        simp only [h] at he
        exact he }
  exact ⟨e,gen⟩

end MonoidTrace
end
