module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Logic.PowersOfTwo.NamedElements
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Coefficients outside the generated field

Only finitely many coordinates in a basis of the complex numbers over the
generated field occur in a fixed polynomial. A zero test for each of these
coordinates is sufficient, even for transcendental parameters.
-/

@[expose] public section
noncomputable section
namespace MonoidTrace
open FirstOrder FirstOrder.Language OMA.S_mo_484017
set_option autoImplicit false

variable {ι κ : Type} {D : Submonoid ℂ}

variable {f g : (ι → D) → ℂ}

/-- A finite complex linear combination of differences of sums of monomials. -/
inductive Combination : ((ι → D) → ℂ) → Prop
  | term (c : ℂ) {u} : Diff u → Combination (fun v => c * u v)
  | add {u w} : Combination u → Combination w → Combination (fun v => u v + w v)

lemma PositiveSum.member (t : PositiveSum f) (v : ι → D) : f v ∈ generated D := by
  obtain ⟨I,_,u,_,h⟩ := t
  rw [h]
  exact (generated D).sum_mem (fun i _ => (includeD D (u i v)).property)

lemma Diff.member (t : Diff f) (v : ι → D) : f v ∈ generated D := by
  obtain ⟨g,h,hg,hh,e⟩ := t
  rw [e]
  exact (generated D).sub_mem (hg.member v) (hh.member v)

lemma Diff.map_scaled (p : Diff f) (c : ℂ) (v : ι → D) (l : ℂ →ₗ[generated D] generated D) :
    (l (c * f v) : ℂ) = (l c : ℂ) * f v := by
  let z : generated D := ⟨f v,p.member v⟩
  have h : c * f v = z • c := mul_comm _ _
  rw [h,map_smul,smul_eq_mul,mul_comm]
  rfl

lemma Diff.map_vanish (p : Diff f) {c : ℂ} {l : ℂ →ₗ[generated D] generated D}
    (hl : l c = 0) (v : ι → D) : l (c * f v) = 0 := by
  apply Subtype.ext
  rw [p.map_scaled c v l,hl]
  exact zero_mul _

variable {β : Type}

open scoped Classical in
lemma Combination.finiteSupport (p : Combination f) (b : Module.Basis β (generated D) ℂ) :
    ∃ s : Finset β, ∀ i, i ∉ s → ∀ v, b.coord i (f v) = 0 :=
  Combination.rec
    (motive := fun u _ => ∃ s : Finset β, ∀ i, i ∉ s → ∀ v, b.coord i (u v) = 0)
    (fun c {_} h =>
      ⟨(b.repr c).support, fun i hi =>
        h.map_vanish ((b.coord_apply i c).trans (Finsupp.notMem_support_iff.mp hi))⟩)
    (fun _ _ ⟨s, hs⟩ ⟨t, ht⟩ =>
      ⟨s ∪ t, fun i hi v => (map_add (b.coord i) _ _).trans
        ((congrArg₂ (· + ·)
          (hs i (fun h => hi (Finset.mem_union_left t h)) v)
          (ht i (fun h => hi (Finset.mem_union_right s h)) v)).trans (zero_add _))⟩) p

lemma Combination.cleared (p : Combination f) (hp : Pointwise D)
    (l : ℂ →ₗ[generated D] generated D) : Cleared (fun v => (l (f v) : ℂ)) := by
  induction p with
  | term c h => exact (h.scaled hp (l c)).congr fun v => (h.map_scaled c v l).symm
  | add _ _ ih jh => exact (ih.add jh).congr fun v => by rw [map_add]; rfl

lemma Combination.component (p : Combination f) (hp : Pointwise D) (hs : Sums D)
    (l : ℂ →ₗ[generated D] generated D) :
    Defined arithmeticLanguage (fun v => l (f v) = 0) :=
  ((p.cleared hp l).test hs).congr fun _ =>
    ⟨fun h => Subtype.ext h,fun h => congrArg (fun z : generated D => (z:ℂ)) h⟩

lemma Combination.isZero (p : Combination f) (hp : Pointwise D) (ht : Sums D) :
    Defined arithmeticLanguage (fun v => f v = 0) := by
  let b := Module.Free.chooseBasis (generated D) ℂ
  obtain ⟨s, hs⟩ := p.finiteSupport b
  exact (Defined.allOf (T := fun i : s => fun v => b.coord i (f v) = 0)
    (fun i => p.component hp ht (b.coord i))).congr fun v =>
    ⟨fun h => b.repr.injective
      ((Finsupp.ext fun i => (b.coord_apply i (f v)).symm.trans
        (Classical.byCases (fun hi : i ∈ s => h ⟨i, hi⟩)
          (fun hi => hs i hi v))).trans (map_zero b.repr).symm),
     fun h i => h.symm ▸ map_zero (b.coord i)⟩

end MonoidTrace
end
