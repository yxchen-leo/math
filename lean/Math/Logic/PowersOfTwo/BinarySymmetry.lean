module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Logic.PowersOfTwo.LaurentMonoids
public import Math.Logic.PowersOfTwo.RigidCriterion

/-!
# Symmetries of binary monoids

On a dissociated monoid, any equality x + y = z forces x = y.
Hence a multiplicative involution fixing two preserves both graphs.
-/

@[expose] public section
noncomputable section
namespace MonoidTrace
open FirstOrder FirstOrder.Language OMA.S_mo_484017
set_option autoImplicit false

variable {ι κ : Type} {D : Submonoid ℂ}

lemma Dissociated.addition (h : Dissociated D) (x y z : D) :
    (x:ℂ) + (y:ℂ) = (z:ℂ) ↔ x = y ∧ (2:ℂ) * (x:ℂ) = (z:ℂ) := by
  classical
  rw [two_mul]
  constructor
  · intro e
    have p : x = y := by
      by_contra hn
      have q : ({x,y} : Finset D) = {z} := h (by simp [hn,e])
      have ha : x = z := Finset.mem_singleton.mp (q ▸ (by simp : x ∈ ({x,y} : Finset D)))
      have hb : y = z := Finset.mem_singleton.mp (q ▸ (by simp : y ∈ ({x,y} : Finset D)))
      exact hn (ha.trans hb.symm)
    exact ⟨p,by rw [p] at e ⊢; exact e⟩
  · rintro ⟨rfl,hz⟩
    exact hz

theorem binary_involution (hd : Dissociated D) (two : (2:ℂ) ∈ D)
    (f : D → D) (inv : Function.Involutive f) (fixed : f ⟨2,two⟩ = ⟨2,two⟩)
    (prod : ∀ x y, f (x*y) = f x * f y) :
    ∃ e : D ≃[arithmeticLanguage] D, ∀ x, e x = f x := by
  have mul (x y z : D) :
      (f x:ℂ) * (f y:ℂ) = (f z:ℂ) ↔ (x:ℂ) * (y:ℂ) = (z:ℂ) := by
    have g : f x * f y = f z ↔ x * y = z := by rw [← prod,inv.injective.eq_iff]
    exact Subtype.val_inj.trans (g.trans Subtype.val_inj.symm)
  have add (x y z : D) :
      (f x:ℂ) + (f y:ℂ) = (f z:ℂ) ↔ (x:ℂ) + (y:ℂ) = (z:ℂ) := by
    rw [hd.addition,hd.addition,inv.injective.eq_iff]
    have r := mul ⟨2,two⟩ x z
    rw [fixed] at r
    exact and_congr_right fun _ => r
  let e : D ≃[arithmeticLanguage] D :=
    { toEquiv := Equiv.ofBijective f inv.bijective
      map_fun' := by intro n r; exact nomatch r
      map_rel' := by
        intro n r z
        change ArithmeticRelation n at r
        cases r
        · exact add (z 0) (z 1) (z 2)
        · exact mul (z 0) (z 1) (z 2) }
  exact ⟨e,fun _ => rfl⟩

end MonoidTrace
end
