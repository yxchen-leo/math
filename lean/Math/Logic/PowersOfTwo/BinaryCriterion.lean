module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Logic.PowersOfTwo.BinaryCarry

/-!
# Normalizing two sums

Merge two equal elements on one side of an equality at a time. When
neither side contains a repetition, dissociation turns equality of
sums into equality of the two finite supports.
-/

@[expose] public section
noncomputable section
namespace MonoidTrace
open FirstOrder FirstOrder.Language OMA.S_mo_484017
set_option autoImplicit false

variable {ι κ : Type} {D : Submonoid ℂ}

namespace Binary
open scoped Classical
variable {μ : Type}

theorem reduce (two : (2:ℂ) ∈ D) (F : (ι → D) → ℂ → Prop)
    (done : ∀ (s : Finset κ) (x : κ → Entry D ι),
      Defined arithmeticLanguage (fun v => F v (∑ z ∈ support s x v, (z:ℂ))))
    (s : Finset κ) (x : κ → Entry D ι) :
    Defined arithmeticLanguage (fun v => F v (total s x v)) := by
  classical
  induction s using Finset.strongInductionOn generalizing x with
  | _ s ih =>
    let R := {u : (↥s × ↥s) // u.1.val ≠ u.2.val}
    let I (u : R) := u.val.1.val
    let J (u : R) := u.val.2.val
    let dup (u : R) (v : ι → D) := (x (I u)).e v = (x (J u)).e v
    have hd (u : R) : Defined arithmeticLanguage (dup u) := Graph.equal (x (I u)).word (x (J u)).word
    let step (u : R) (v : ι → D) := F v (total (s.erase (I u))
      (carryAt two x (J u)) v)
    have hs (u : R) : Defined arithmeticLanguage (step u) := ih _ (Finset.erase_ssubset u.val.1.property) _
    have act := Defined.anyOf (T := fun u v => dup u v ∧ step u v) (fun u => (hd u).conj (hs u))
    have no := (Defined.anyOf hd).neg
    apply (act.disj (no.conj (done s x))).congr
    intro v
    have move (u : R) (e : dup u v) : step u v ↔ F v (total s x v) := by
      unfold step
      rw [carry_total two u.val.1.property u.val.2.property u.property x e]
    have stop (h : ¬ ∃ u, dup u v) : (total s x v) = ∑ z ∈ support s x v, (z:ℂ) := by
      have inj : Set.InjOn (fun i => (x i).e v) ↑s := by
        intro i hi j hj eq
        exact Classical.byContradiction fun ne => h ⟨⟨(⟨i,hi⟩,⟨j,hj⟩),ne⟩,eq⟩
      exact (Finset.sum_image inj).symm
    constructor
    · rintro (⟨u,e,r⟩|⟨h,t⟩)
      · exact (move u e).mp r
      · rwa [stop h]
    · intro hit
      by_cases h : ∃ u, dup u v
      · obtain ⟨u,e⟩ := h
        exact .inl ⟨u,e,(move u e).mpr hit⟩
      · rw [stop h] at hit
        exact .inr ⟨h,hit⟩

lemma totalEq (two : (2:ℂ) ∈ D) (hd : Dissociated D)
    (s : Finset κ) (x : κ → Entry D ι) (t : Finset μ) (y : μ → Entry D ι) :
    Defined arithmeticLanguage (fun v => total s x v = total t y v) := by
  apply reduce two (fun v a => a = total t y v) _ s x
  intro u z
  apply reduce two (fun v b => (∑ a ∈ support u z v, (a:ℂ)) = b) _ t y
  intro b m
  exact (supportEq u z b m).congr (fun _ => hd.eq_iff.symm)

end Binary

theorem Dissociated.sums (h : Dissociated D) (two : (2:ℂ) ∈ D) : Sums D := by
  intro ι κ _ _
  exact Binary.totalEq two h Finset.univ
    (fun i : ι => ⟨fun v : ι ⊕ κ → D => v (.inl i), Graph.var _⟩)
    Finset.univ (fun j : κ => ⟨fun v : ι ⊕ κ → D => v (.inr j), Graph.var _⟩)

theorem binary_criterion (D : Submonoid ℂ) (hc : (D : Set ℂ).Countable)
    (two : (2:ℂ) ∈ D) (hd : Dissociated D) : Conservative D :=
  (trace_iff_sums D hc).mpr (hd.sums two)

end MonoidTrace
end
