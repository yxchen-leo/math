module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Logic.PowersOfTwo.PowersSpec
public import Mathlib.Algebra.Group.Submonoid.Basic
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Tauto

/-!
# Graph formulas and substitution

A graph definition remains usable under renaming, including in a larger
variable context. All introduced witnesses are bound variables.
-/

@[expose] public section
noncomputable section
namespace MonoidTrace
open FirstOrder FirstOrder.Language OMA.S_mo_484017
set_option autoImplicit false

variable {ι κ μ : Type}

/-- An output can be specified by a formula, also when the inputs are renamed. -/
def Graph (L : Language.{0,0}) {M : Type} [L.Structure M] (f : (ι → M) → M) : Prop :=
  ∀ ⦃κ : Type⦄ (α : ι → κ) (j : κ), Defined L (fun v : κ → M => f (v ∘ α) = v j)

variable {L : Language.{0,0}} {M : Type} [L.Structure M]
variable {P Q : (ι → M) → Prop}

lemma Defined.congr (h : Defined L P) (e : ∀ v, P v ↔ Q v) : Defined L Q :=
  (funext (fun v => propext (e v))) ▸ h

lemma Defined.neg (h : Defined L P) : Defined L (fun v => ¬P v) := by
  obtain ⟨φ,e⟩ := h
  exact ⟨φ.not,fun v => Formula.realize_not.trans (not_congr (e v))⟩

lemma Defined.conj (h : Defined L P) (g : Defined L Q) : Defined L (fun v => P v ∧ Q v) := by
  obtain ⟨φ,e⟩ := h
  obtain ⟨ψ,f⟩ := g
  exact ⟨φ ⊓ ψ,fun v => Formula.realize_inf.trans (and_congr (e v) (f v))⟩

lemma Defined.allOf [Finite κ] {T : κ → (ι → M) → Prop}
    (h : ∀ j, Defined L (T j)) : Defined L (fun v => ∀ j, T j v) := by
  classical
  have aux (s : Finset κ) : Defined L (fun v => ∀ j ∈ s, T j v) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨⊤,fun _ => by simp⟩
    | insert i s hi ih => exact ((h i).conj ih).congr fun _ => by simp
  let _ := Fintype.ofFinite κ
  simpa using aux Finset.univ

lemma Defined.disj (p : Defined L P) (q : Defined L Q) :
    Defined L (fun v => P v ∨ Q v) := by
  apply (p.neg.conj q.neg).neg.congr
  intro v
  tauto

lemma Defined.anyOf [Finite κ] {T : κ → (ι → M) → Prop}
    (h : ∀ j, Defined L (T j)) : Defined L (fun v => ∃ j, T j v) := by
  apply (Defined.allOf (T := fun i v => ¬ T i v) (fun i => (h i).neg)).neg.congr
  simp

lemma Defined.trivial : Defined L (fun _ : ι → M => True) :=
  ⟨⊤,by simp⟩

lemma Defined.bind [Finite κ] {T : (ι ⊕ κ → M) → Prop} (h : Defined L T) :
    Defined L (fun v : ι → M => ∃ w : κ → M, T (Sum.elim v w)) := by
  obtain ⟨φ,e⟩ := h
  exact ⟨φ.iExs κ,fun _ => Formula.realize_iExs.trans (exists_congr fun _ => e _)⟩

lemma Defined.pull (h : Defined L P) (α : ι → κ) :
    Defined L (fun v : κ → M => P (v ∘ α)) := by
  obtain ⟨φ,e⟩ := h
  exact ⟨φ.relabel α,fun _ => Formula.realize_relabel.trans (e _)⟩

lemma Defined.diag (i j : ι) : Defined L (fun v : ι → M => v i = v j) :=
  ⟨Term.equal (L := L) (.var i) (.var j),fun _ => Formula.realize_equal⟩

lemma Graph.var (i : ι) : Graph L (fun v : ι → M => v i) :=
  by intro κ α j; exact Defined.diag (α i) j

lemma Graph.pull {f : (ι → M) → M} (h : Graph L f) (α : ι → κ) :
    Graph L (fun v : κ → M => f (v ∘ α)) :=
  by intro μ β j; exact h (β ∘ α) j

/-- Existentially bind one value for each argument, then use the defining formula. -/
theorem Defined.substitute [Finite ι] (h : Defined L P)
    {f : ι → (κ → M) → M} (g : ∀ i, Graph L (f i)) :
    Defined L (fun v => P (fun i => f i v)) := by
  have t : Defined L (fun v : κ ⊕ ι → M => ∀ i, f i (v ∘ Sum.inl) = v (.inr i)) :=
    Defined.allOf (T := fun i v => f i (v ∘ Sum.inl) = v (.inr i))
      fun i => g i Sum.inl (.inr i)
  apply (t.conj (h.pull Sum.inr)).bind.congr
  intro v
  constructor
  · rintro ⟨w,hw,hp⟩
    have e : (fun i => f i v) = w := funext hw
    rw [e]
    exact hp
  · exact fun hp => ⟨_,fun _ => rfl,hp⟩

/-- Compose two definable functions using the ternary graph of a binary operation. -/
theorem Graph.combine {op : M → M → M}
    (rule : ∀ {ν : Type} (i j k : ν), Defined L (fun v : ν → M => op (v i) (v j) = v k))
    {f g : (ι → M) → M} (hf : Graph L f) (hg : Graph L g) :
    Graph L (fun v => op (f v) (g v)) := by
  intro ν α k
  have hf' := hf (Sum.inl ∘ α) (Sum.inr true : ν ⊕ Bool)
  have hg' := hg (Sum.inl ∘ α) (Sum.inr false : ν ⊕ Bool)
  have ht := rule (.inr true) (.inr false) (Sum.inl k : ν ⊕ Bool)
  apply (hf'.conj (hg'.conj ht)).bind.congr
  intro v
  change (∃ w : Bool → M, f (v ∘ α) = w true ∧ g (v ∘ α) = w false ∧
    op (w true) (w false) = v k) ↔ _
  constructor
  · rintro ⟨w,h₁,h₂,h₃⟩
    rw [← h₁,← h₂] at h₃
    exact h₃
  · exact fun h => ⟨fun t => if t then f (v ∘ α) else g (v ∘ α),rfl,rfl,h⟩

lemma Graph.equal {f g : (ι → M) → M} (hf : Graph L f) (hg : Graph L g) :
    Defined L (fun v => f v = g v) := by
  have a := hf Sum.inl (Sum.inr () : ι ⊕ Unit)
  have b := hg Sum.inl (Sum.inr () : ι ⊕ Unit)
  apply (a.conj b).bind.congr
  intro v
  exact ⟨fun ⟨_,e,h⟩ => e.trans h.symm,fun e => ⟨fun _ => g v,e,rfl⟩⟩

lemma Defined.symmetry (h : Defined L P) (e : M ≃[L] M) (v : ι → M) :
    P (e ∘ v) ↔ P v := by
  obtain ⟨φ,hφ⟩ := h
  exact (hφ _).symm.trans ((StrongHomClass.realize_formula e φ).trans (hφ v))

end MonoidTrace
end
