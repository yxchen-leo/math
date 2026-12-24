module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Logic.PowersOfTwo.FiniteCriterion

/-!
# Algebraicity of normalized tuples

The type of a projective tuple uses precisely those internally definable
sets that are invariant under a common rescaling on the indicated support.
A finite set of normalized tuples can be described in this way even when
each tuple has infinitely many representatives.
-/

@[expose] public section
noncomputable section
namespace MonoidTrace
open FirstOrder FirstOrder.Language OMA.S_mo_484017
set_option autoImplicit false

variable {ι κ : Type} {D : Submonoid ℂ}

variable {s : Finset ι} {v w : ι → D}

lemma proportional.symm (h : proportional s v w) : proportional s w v := by
  intro i j
  rw [mul_comm,mul_comm (w j),h j i]

lemma proportional.restrict (h : proportional s v w) {t : Finset ι} (ht : t ⊆ s) :
    proportional t v w :=
  fun i j => h ⟨i.val,ht i.property⟩ ⟨j.val,ht j.property⟩

lemma proportional.normalize_eq (hz : (0:ℂ) ∉ D) (j : ↥s) (h : proportional s v w) :
    normalize s j v = normalize s j w := by
  funext i
  apply (div_eq_div_iff (val_ne hz _) (val_ne hz _)).mpr
  rw [mul_comm (w i : ℂ)]
  exact congrArg (fun a : D => (a:ℂ)) (h i j)

lemma minimal_transport (hz : (0:ℂ) ∉ D) (h : proportional s v w) {c : ι → Bool}
    (p : minimal s c v) : minimal s c w :=
  ⟨h.transfer hz p.1,fun t ht he q => p.2 t ht he ((h.symm.restrict ht.1).transfer hz q)⟩

theorem Sums.algebraic (h : Sums D) (hz : (0:ℂ) ∉ D) (hr : FiniteRatios D) :
    AlgebraicRelations D := by
  intro ι _ s j c x hx
  exact ⟨minimal s c,h.minimal_test s c,fun _ _ p =>
    ⟨minimal_transport hz p,minimal_transport hz p.symm⟩,hx,hr ι s c j⟩

lemma ProjectiveType.refl (s : Finset ι) (x : ι → D) : ProjectiveType s x x :=
  fun _ _ _ => Iff.rfl

lemma ProjectiveType.trans {x y z : ι → D} (p : ProjectiveType s x y)
    (q : ProjectiveType s y z) : ProjectiveType s x z :=
  fun a d i => (p a d i).trans (q a d i)

lemma proportional.sameType (p : proportional s v w) : ProjectiveType s v w :=
  fun _ _ h => h v w p

end MonoidTrace
end
