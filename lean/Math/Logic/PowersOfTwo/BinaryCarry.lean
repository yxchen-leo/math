module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Logic.PowersOfTwo.TraceCriterion

/-!
# Addition by binary carrying in a multiplicative monoid

We only require that the monoid contain two and that distinct finite
subsets have distinct sums. The elements can be complex, and the monoid
may have infinitely many units.
-/

@[expose] public section
noncomputable section
namespace MonoidTrace
open FirstOrder FirstOrder.Language OMA.S_mo_484017
set_option autoImplicit false

variable {ι κ : Type} {D : Submonoid ℂ}

variable {μ : Type}

namespace Binary

def double (h : (2:ℂ) ∈ D) (a : D) : D := ⟨2,h⟩ * a

lemma double_value (h : (2:ℂ) ∈ D) (a : D) :
    (double h a:ℂ) = (a:ℂ) + (a:ℂ) := two_mul _

lemma double_graph (h : (2:ℂ) ∈ D) {f : (ι → D) → D} (hf : Graph arithmeticLanguage f) :
    Graph arithmeticLanguage (fun v => double h (f v)) := by
  apply Graph.combine (op:=fun a _ => double h a) _ hf hf
  intro ν i _ k
  refine ⟨Relations.formula (L := arithmeticLanguage) ArithmeticRelation.add
    ![.var i,.var i,.var k],?_⟩
  intro v
  change (v i : ℂ) + (v i : ℂ) = (v k : ℂ) ↔ double h (v i) = v k
  rw [← double_value]
  exact Subtype.val_inj

structure Entry (D : Submonoid ℂ) (ι : Type) where
  e : (ι → D) → D
  word : Graph arithmeticLanguage e

open scoped Classical

def support (s : Finset κ) (x : κ → Entry D ι) (v : ι → D) :=
  s.image (fun i => (x i).e v)

def total (s : Finset κ) (x : κ → Entry D ι) (v : ι → D) : ℂ :=
  ∑ i ∈ s, ((x i).e v : ℂ)

lemma supportSubset (s : Finset κ) (x : κ → Entry D ι) (t : Finset μ) (y : μ → Entry D ι) :
    Defined arithmeticLanguage (fun v => support s x v ⊆ support t y v) := by
  have h := Defined.allOf (T := fun i : s => fun v => ∃ j : t, (x i).e v = (y j).e v)
    (fun i => Defined.anyOf (T := fun j : t => fun v => (x i).e v = (y j).e v)
      (fun j => Graph.equal (x i).word (y j).word))
  apply h.congr
  intro v
  constructor
  · intro f m hm
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨j,hj⟩ := f ⟨i,hi⟩
    exact Finset.mem_image.mpr ⟨j,j.property,hj.symm⟩
  · intro f i
    have h0 : (x i).e v ∈ support s x v :=
      Finset.mem_image.mpr ⟨i,i.property,rfl⟩
    obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp (f h0)
    exact ⟨⟨j,hj⟩,eq.symm⟩

lemma supportEq (s : Finset κ) (x : κ → Entry D ι) (t : Finset μ) (y : μ → Entry D ι) :
    Defined arithmeticLanguage (fun v => support s x v = support t y v) :=
  ((supportSubset s x t y).conj (supportSubset t y s x)).congr fun _ =>
    ⟨fun e => Finset.Subset.antisymm e.1 e.2,fun e => ⟨e.le,e.ge⟩⟩

def carryAt (h : (2:ℂ) ∈ D) (x : κ → Entry D ι) (j : κ) (k : κ) : Entry D ι :=
  if k = j then ⟨fun v => double h ((x j).e v), double_graph h (x j).word⟩ else x k

lemma carry_total (h : (2:ℂ) ∈ D) {s : Finset κ} {i j : κ} (hi : i ∈ s)
    (hj : j ∈ s) (hne : i ≠ j) (x : κ → Entry D ι) {v : ι → D}
    (he : (x i).e v = (x j).e v) :
    total (s.erase i) (carryAt h x j) v = total s x v := by
  have hj' : j ∈ s.erase i := Finset.mem_erase.mpr ⟨hne.symm,hj⟩
  have rest : (∑ k ∈ (s.erase i).erase j, ((carryAt h x j k).e v:ℂ)) =
      ∑ k ∈ (s.erase i).erase j, ((x k).e v:ℂ) := by
    apply Finset.sum_congr rfl
    intro k hk
    simp [carryAt,(Finset.mem_erase.mp hk).1]
  unfold total
  rw [← Finset.add_sum_erase _ _ hi,← Finset.add_sum_erase _ _ hj',
      ← Finset.add_sum_erase (s.erase i) (fun k => ((x k).e v:ℂ)) hj',rest,he]
  simp [carryAt,double_value,add_assoc]

end Binary

end MonoidTrace
end
