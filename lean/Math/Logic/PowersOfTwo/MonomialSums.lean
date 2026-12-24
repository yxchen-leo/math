module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Logic.PowersOfTwo.FiniteSums

/-!
# Turning integer polynomials into finite sums

Each product in a polynomial is monoid-valued. Its graph uses only
multiplication, so equality of two sums can be tested without introducing
a variable for a partial sum in the monoid.
-/

@[expose] public section
noncomputable section
namespace MonoidTrace
open FirstOrder FirstOrder.Language OMA.S_mo_484017
set_option autoImplicit false

variable {ι κ : Type} {D : Submonoid ℂ}

variable {f g : (ι → D) → ℂ}

def PositiveSum (f : (ι → D) → ℂ) : Prop :=
  ∃ (α : Type) (_ : Fintype α) (u : α → (ι → D) → D),
    (∀ i, Graph arithmeticLanguage (u i)) ∧ ∀ v, f v = ∑ i, (u i v : ℂ)

def Diff (f : (ι → D) → ℂ) : Prop :=
  ∃ g h, PositiveSum g ∧ PositiveSum h ∧ ∀ v, f v = g v - h v

lemma PositiveSum.zero : PositiveSum (fun _ : ι → D => 0) := by
  refine ⟨Empty,inferInstance,Empty.elim,fun i => Empty.elim i,?_⟩
  simp

lemma PositiveSum.single {w : (ι → D) → D} (h : Graph arithmeticLanguage w) :
    PositiveSum (fun v => (w v : ℂ)) := by
  refine ⟨Unit,inferInstance,fun _ => w,fun _ => h,?_⟩
  simp

lemma PositiveSum.one : PositiveSum (fun _ : ι → D => 1) :=
  PositiveSum.single (w := fun _ : ι → D => 1) monomial_one

lemma PositiveSum.add (p : PositiveSum f) (q : PositiveSum g) :
    PositiveSum (fun v => f v + g v) := by
  obtain ⟨I,si,x,hx,e⟩ := p
  obtain ⟨K,sk,y,hy,h⟩ := q
  refine ⟨I ⊕ K,inferInstance,Sum.elim x y,Sum.rec hx hy,?_⟩
  intro v
  simp only [e,h,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]

lemma PositiveSum.mul (p : PositiveSum f) (q : PositiveSum g) :
    PositiveSum (fun v => f v * g v) := by
  obtain ⟨I,si,x,hx,e⟩ := p
  obtain ⟨K,sk,y,hy,h⟩ := q
  refine ⟨I × K,inferInstance,fun t v => x t.1 v * y t.2 v,
    fun t => monomial_mul (hx _) (hy _),?_⟩
  intro v
  simp only [e,h,Fintype.sum_prod_type,Finset.sum_mul_sum,Submonoid.coe_mul]

lemma PositiveSum.equal (p : PositiveSum f) (q : PositiveSum g) (hs : Sums D) :
    Defined arithmeticLanguage (fun v => f v = g v) := by
  obtain ⟨I,si,x,hx,e⟩ := p
  obtain ⟨K,sk,y,hy,h⟩ := q
  exact (hs.compare hx hy).congr fun v => by rw [e,h]

lemma PositiveSum.pull (p : PositiveSum f) (m : ι → κ) :
    PositiveSum (fun v : κ → D => f (v ∘ m)) := by
  obtain ⟨I,si,x,hx,e⟩ := p
  exact ⟨I,si,fun i v => x i (v ∘ m),fun i => (hx i).pull m,fun v => e (v ∘ m)⟩

lemma PositiveSum.diff (p : PositiveSum f) : Diff f :=
  ⟨_,_,p,PositiveSum.zero,fun _ => (sub_zero _).symm⟩

lemma Diff.var (i : ι) : Diff (fun v : ι → D => (v i : ℂ)) :=
  (PositiveSum.single (Graph.var i)).diff

lemma Diff.pull (p : Diff f) (m : ι → κ) : Diff (fun v : κ → D => f (v ∘ m)) := by
  obtain ⟨_,_,u,t,e⟩ := p
  exact ⟨_,_,u.pull m,t.pull m,fun v => e (v ∘ m)⟩

lemma Diff.add (p : Diff f) (q : Diff g) : Diff (fun v => f v + g v) := by
  obtain ⟨_,_,u,t,e⟩ := p
  obtain ⟨_,_,l,r,h⟩ := q
  exact ⟨_,_,u.add l,t.add r,fun v => by simp only [e,h]; ring⟩

lemma Diff.neg (p : Diff f) : Diff (fun v => -f v) := by
  obtain ⟨_,_,u,t,e⟩ := p
  exact ⟨_,_,t,u,fun v => by simp only [e,neg_sub]⟩

lemma Diff.mul (p : Diff f) (q : Diff g) : Diff (fun v => f v * g v) := by
  obtain ⟨_,_,u,t,e⟩ := p
  obtain ⟨_,_,l,r,h⟩ := q
  exact ⟨_,_,(u.mul l).add (t.mul r),(u.mul r).add (t.mul l),fun v => by simp only [e,h]; ring⟩

lemma Diff.isZero (p : Diff f) (hs : Sums D) :
    Defined arithmeticLanguage (fun v => f v = 0) := by
  obtain ⟨_,_,u,t,e⟩ := p
  exact (u.equal t hs).congr fun v => by rw [e,sub_eq_zero]

end MonoidTrace
end
