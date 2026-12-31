module

public import Math.Library.Analysis.HeatPulse
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Spatial differentiation of a vector-valued heat expansion

A first-order operator is linear in the value and derivative, with
smooth variable coefficients. We expand a composition of two such
operators on a scalar exponential multiplying an arbitrary smooth
vector-valued function. All coefficients are local in the support
of the input. The eikonal condition used later follows from a
pointwise symbol identity and a scalar equation for the phase.

Chen Yanxi (@yxchen-leo) and OpenAI Codex (gpt-6.3-astra).
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff
noncomputable section
namespace TraceBalance

/-! ## Products for one first-order operator -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

structure FirstOrder (E F G : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] where
  A : E → F →L[ℝ] G
  B : E → (E →L[ℝ] F) →L[ℝ] G
  lower : ContDiff ℝ ∞ A
  upper : ContDiff ℝ ∞ B

def FirstOrder.act (D : FirstOrder E F G) (f : E → F) (x : E) :=
  D.A x (f x) + D.B x (fderiv ℝ f x)

def FirstOrder.symbol (D : FirstOrder E F G) (σ : E → ℝ) (f : E → F) (x : E) :=
  D.B x ((fderiv ℝ σ x).smulRight (f x))

theorem FirstOrder.regular (D : FirstOrder E F G) {f : E → F} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (D.act f) :=
  (D.lower.clm_apply hf).add (D.upper.clm_apply (hf.fderiv_right (by simp)))

theorem FirstOrder.regular_symbol (D : FirstOrder E F G) {σ : E → ℝ} {f : E → F}
    (h : ContDiff ℝ ∞ σ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (D.symbol σ f) :=
  D.upper.clm_apply ((h.fderiv_right (by simp)).smulRight hf)

theorem FirstOrder.const (D : FirstOrder E F G) {f : E → F} (hf : ContDiff ℝ ∞ f)
    (s : ℝ) : D.act (s • f) = s • (D.act f) := by
  funext x
  simp only [act,Pi.smul_apply,fderiv_const_smul (hf.differentiable (by simp) x),map_smul,smul_add]

theorem FirstOrder.add (D : FirstOrder E F G) {f g : E → F}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) : D.act (f + g) = D.act f + D.act g := by
  funext x
  simp only [act,Pi.add_apply,fderiv_add (hf.differentiable (by simp) x)
    (hg.differentiable (by simp) x),map_add]
  abel

theorem FirstOrder.sum (D : FirstOrder E F G) {ι : Type} {s : Finset ι}
    {f : ι → E → F} (h : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) :
    D.act (fun x => ∑ i ∈ s, f i x) = fun x => ∑ i ∈ s, D.act (f i) x := by
  funext x
  simp only [act,fderiv_fun_sum (A := f) (fun i hi => (h i hi).differentiable (by simp) x),
    map_sum,Finset.sum_add_distrib]

theorem bell_smooth {σ : E → ℝ} (h : ContDiff ℝ ∞ σ) (t : ℝ) : ContDiff ℝ ∞ (bell σ t) :=
  (h.const_smul (-t⁻¹)).exp

theorem bell_deriv {σ : E → ℝ} (h : ContDiff ℝ ∞ σ) (t : ℝ) (x : E) :
    fderiv ℝ (bell σ t) x = bell σ t x • ((-t⁻¹) • fderiv ℝ σ x) :=
  (((h.differentiable (by simp) x).hasFDerivAt.const_smul (-t⁻¹)).exp).fderiv

theorem FirstOrder.exponential (D : FirstOrder E F G) {σ : E → ℝ} {f : E → F}
    (h : ContDiff ℝ ∞ σ) (hf : ContDiff ℝ ∞ f) (t : ℝ) :
    D.act (bell σ t • f) = bell σ t • (D.act f + (-t⁻¹) • D.symbol σ f) := by
  funext x
  have e : (fderiv ℝ (bell σ t) x).smulRight (f x) =
      bell σ t x • ((-t⁻¹) • (fderiv ℝ σ x).smulRight (f x)) := by
    rw [bell_deriv h]
    ext v
    simp [smul_smul,mul_assoc]
  simp only [act,symbol,Pi.smul_apply',Pi.smul_apply,Pi.add_apply,
    fderiv_smul ((bell_smooth h t).differentiable (by simp) x) (hf.differentiable (by simp) x),
    map_smul,e,map_add,smul_add,add_assoc]

theorem FirstOrder.plus_symbol (D : FirstOrder E F G) (σ : E → ℝ) (f g : E → F)
    (s : ℝ) : D.symbol σ (f + s • g) = D.symbol σ f + s • D.symbol σ g := by
  funext x
  have e : (fderiv ℝ σ x).smulRight (f x + s • g x) =
      (fderiv ℝ σ x).smulRight (f x) + s • (fderiv ℝ σ x).smulRight (g x) := by
    ext
    simp [smul_add,smul_comm s]
  simp only [symbol,Pi.smul_apply,Pi.add_apply,e,map_add,map_smul]

end

/-! ## A composition of two first-order operators -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

structure PairOp (E F G : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] where
  right : FirstOrder E F G
  left : FirstOrder E G F

def PairOp.lap (D : PairOp E F G) (f : E → F) := D.left.act (D.right.act f)

def PairOp.cross (D : PairOp E F G) (σ : E → ℝ) (f : E → F) :=
  D.left.act (D.right.symbol σ f) + D.left.symbol σ (D.right.act f)

def PairOp.square (D : PairOp E F G) (σ : E → ℝ) (f : E → F) :=
  D.left.symbol σ (D.right.symbol σ f)

theorem PairOp.regular (D : PairOp E F G) {f : E → F} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (D.lap f) :=
  D.left.regular (D.right.regular hf)

theorem PairOp.cross_smooth (D : PairOp E F G) {σ : E → ℝ} {f : E → F}
    (h : ContDiff ℝ ∞ σ) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (D.cross σ f) :=
  (D.left.regular (D.right.regular_symbol h hf)).add
    (D.left.regular_symbol h (D.right.regular hf))

theorem PairOp.exponential (D : PairOp E F G) {σ : E → ℝ} {f : E → F}
    (h : ContDiff ℝ ∞ σ) (hf : ContDiff ℝ ∞ f) (t : ℝ) :
    D.lap (bell σ t • f) =
      bell σ t • (D.lap f + (-t⁻¹) • D.cross σ f + (t⁻¹ ^ 2) • D.square σ f) := by
  have a := D.right.regular hf
  have b := D.right.regular_symbol h hf
  unfold lap cross square
  rw [D.right.exponential h hf,D.left.exponential (f := D.right.act f + (-t⁻¹) • D.right.symbol σ f)
      h (a.add (b.const_smul _)),
    D.left.plus_symbol,D.left.add (g := (-t⁻¹) • D.right.symbol σ f) a (b.const_smul _),D.left.const b]
  congr 1
  module

theorem PairOp.const (D : PairOp E F G) {f : E → F} (hf : ContDiff ℝ ∞ f)
    (s : ℝ) : D.lap (s • f) = s • D.lap f := by
  unfold lap
  rw [D.right.const hf,D.left.const (D.right.regular hf)]

theorem PairOp.sum (D : PairOp E F G) {ι : Type} {s : Finset ι}
    {f : ι → E → F} (h : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) :
    D.lap (fun x => ∑ i ∈ s, f i x) = fun x => ∑ i ∈ s, D.lap (f i) x := by
  unfold lap
  rw [D.right.sum h,D.left.sum (f := fun i => D.right.act (f i))
    (s := s) (fun i hi => D.right.regular (h i hi))]

def PairOp.transport (D : PairOp E F G) (σ : E → ℝ) (f : E → F) (j m : ℕ) :=
  ((j : ℝ) - m) • f - D.cross σ f

theorem PairOp.transport_smooth (D : PairOp E F G) {σ : E → ℝ} {f : E → F}
    (h : ContDiff ℝ ∞ σ) (hf : ContDiff ℝ ∞ f) (j m : ℕ) :
    ContDiff ℝ ∞ (D.transport σ f j m) :=
  (hf.const_smul _).sub (D.cross_smooth h hf)

end

/-! ## Localization and principal symbol -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem FirstOrder.support (D : FirstOrder E F G) (f : E → F) :
    tsupport (D.act f) ⊆ tsupport f := by
  refine closure_minimal ?_ (isClosed_tsupport _)
  intro x hx
  by_contra e
  have k : x ∉ tsupport (fderiv ℝ f) := fun b => e (tsupport_fderiv_subset _ b)
  apply hx
  simp [act,(notMem_tsupport_iff_eventuallyEq.mp e).eq_of_nhds,
    (notMem_tsupport_iff_eventuallyEq.mp k).eq_of_nhds]

theorem FirstOrder.support_symbol (D : FirstOrder E F G) (σ : E → ℝ) (f : E → F) :
    tsupport (D.symbol σ f) ⊆ tsupport f := by
  refine closure_minimal ?_ (isClosed_tsupport _)
  intro x hx
  by_contra e
  apply hx
  simp [symbol,(notMem_tsupport_iff_eventuallyEq.mp e).eq_of_nhds]

theorem PairOp.support (D : PairOp E F G) (f : E → F) :
    tsupport (D.lap f) ⊆ tsupport f :=
  (D.left.support _).trans (D.right.support f)

theorem PairOp.support_cross (D : PairOp E F G) (σ : E → ℝ) (f : E → F) :
    tsupport (D.cross σ f) ⊆ tsupport f :=
  (tsupport_add _ _).trans (union_subset
    ((D.left.support _).trans (D.right.support_symbol σ f))
    ((D.left.support_symbol σ _).trans (D.right.support f)))

theorem PairOp.support_transport (D : PairOp E F G) (σ : E → ℝ) (f : E → F) (j m : ℕ) :
    tsupport (D.transport σ f j m) ⊆ tsupport f :=
  (tsupport_sub _ _).trans (union_subset
    (tsupport_smul_subset_right (fun _ => (j : ℝ) - m) f) (D.support_cross σ f))

def PairOp.Eikonal (D : PairOp E F G) (σ : E → ℝ) (S : Set E) : Prop :=
  ∀ x ∈ S, ∀ u : F,
    D.left.B x ((fderiv ℝ σ x).smulRight
      (D.right.B x ((fderiv ℝ σ x).smulRight u))) = (-σ x) • u

theorem PairOp.Eikonal.square_eq {D : PairOp E F G} {σ : E → ℝ} {S : Set E}
    (h : D.Eikonal σ S) {f : E → F} (b : tsupport f ⊆ S) (x : E) :
    D.square σ f x = (-σ x) • f x := by
  by_cases hx : x ∈ tsupport f
  · exact h x (b hx) (f x)
  simp [PairOp.square,FirstOrder.symbol,(notMem_tsupport_iff_eventuallyEq.mp hx).eq_of_nhds]

theorem PairOp.Eikonal.of_symbol {D : PairOp E F G} {σ : E → ℝ} {S : Set E}
    (q : E → (E →L[ℝ] ℝ) → ℝ)
    (clifford : ∀ x ∈ S, ∀ (ξ : E →L[ℝ] ℝ) (u : F),
      D.left.B x (ξ.smulRight (D.right.B x (ξ.smulRight u))) = (-q x ξ) • u)
    (phase : ∀ x ∈ S, q x (fderiv ℝ σ x) = σ x) : D.Eikonal σ S := by
  intro x hx u
  rw [clifford x hx,phase x hx]

end

end TraceBalance
end
