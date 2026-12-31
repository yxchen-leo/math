module

public import Math.Library.Analysis.NormalChart
public import Mathlib.Tactic.Module

@[expose] public section

/-!
# Changing coordinates and frames in the heat expansion

The coordinates in the rectangular kernel factorization are fixed.
Straight rays and parallel frames can instead depend on the column
parameter. Pull a normal-coordinate expansion back to the fixed
coordinates, using the value and derivative laws of two first-order
operators. The laws are only needed on a neighborhood of the support.
Recover the identities on the diagonal and the uniform residual bound.

Chen Yanxi (@yxchen-leo) and OpenAI Codex (gpt-6.3-astra).
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
noncomputable section
namespace TraceBalance

/-! ## The first-order change of frame -/

section
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

def reframe (q : E → E) (C : E → F →L[ℝ] F) (f : E → F) (x : E) := C x (f (q x))

theorem reframe_smooth {q : E → E} {C : E → F →L[ℝ] F}
    (h : ContDiff ℝ ∞ q) (c : ContDiff ℝ ∞ C) {f : E → F} (p : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (reframe q C f) := by
  exact c.clm_apply (p.comp h)

structure FrameLaw (D A : FirstOrder E F G) (q : E → E)
    (C : E → F →L[ℝ] F) (B : E → G →L[ℝ] G) (x : E) : Prop where
  value : ∀ u, A.A x (C x u) + A.B x ((fderiv ℝ C x).flip u) = B x (D.A (q x) u)
  jet : ∀ L : E →L[ℝ] F, A.B x ((C x).comp (L.comp (fderiv ℝ q x))) = B x (D.B (q x) L)

theorem FrameLaw.act {D A : FirstOrder E F G} {q : E → E}
    {C : E → F →L[ℝ] F} {B : E → G →L[ℝ] G} {x : E}
    (h : FrameLaw D A q C B x) (r : ContDiff ℝ ∞ q) (c : ContDiff ℝ ∞ C)
    {f : E → F} (p : ContDiff ℝ ∞ f) :
    A.act (reframe q C f) x = B x (D.act f (q x)) := by
  have e : fderiv ℝ (reframe q C f) x = (C x).comp
      ((fderiv ℝ f (q x)).comp (fderiv ℝ q x)) + (fderiv ℝ C x).flip (f (q x)) := by
    have k := fderiv_clm_apply (c.differentiable (by simp) x)
      ((p.comp r).differentiable (by simp) x)
    rw [fderiv_comp x (p.differentiable (by simp) _) (r.differentiable (by simp) x)] at k
    exact k
  rw [FirstOrder.act,FirstOrder.act,e,reframe,map_add,h.jet,map_add,add_left_comm]
  rw [add_comm (B x _),h.value]

theorem FrameLaw.symbol {D A : FirstOrder E F G} {q : E → E}
    {C : E → F →L[ℝ] F} {B : E → G →L[ℝ] G} {x : E}
    (h : FrameLaw D A q C B x) (r : ContDiff ℝ ∞ q)
    {σ : E → ℝ} (s : ContDiff ℝ ∞ σ) (f : E → F) :
    A.symbol (σ ∘ q) (reframe q C f) x = B x (D.symbol σ f (q x)) := by
  have m : (fderiv ℝ (σ ∘ q) x).smulRight (C x (f (q x))) =
      (C x).comp (((fderiv ℝ σ (q x)).smulRight (f (q x))).comp (fderiv ℝ q x)) := by
    rw [fderiv_comp x (s.differentiable (by simp) _) (r.differentiable (by simp) x)]
    ext y
    simp
  rw [FirstOrder.symbol,FirstOrder.symbol,reframe,m,h.jet]

structure Moving (D A : PairOp E F G) (S : Set E) where
  q : E → E
  C : E → F →L[ℝ] F
  B : E → G →L[ℝ] G
  coords : ContDiff ℝ ∞ q
  plus : ContDiff ℝ ∞ C
  minus : ContDiff ℝ ∞ B
  K : Set E
  compact : IsCompact K
  land : MapsTo q K S
  outside : ∀ x ∉ K, q x ∉ S ∨ C x = 0
  onto : ∀ x ∈ K, Function.Surjective (C x)
  U : Set E
  opens : IsOpen U
  inside : K ⊆ U
  right : ∀ x ∈ U, FrameLaw D.right A.right q C B x
  left : ∀ x ∈ U, FrameLaw D.left A.left q B C x

end

/-! ## Intertwining the composite operator -/

section
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {D A : PairOp E F G} {S : Set E} (P : Moving D A S)
  {σ : E → ℝ} {x : E} {f : E → F}

theorem Moving.adapt (hx : x ∈ P.U) (p : ContDiff ℝ ∞ f) :
    A.right.act (reframe P.q P.C f) =ᶠ[𝓝 x] reframe P.q P.B (D.right.act f) := by
  filter_upwards [P.opens.mem_nhds hx] with y hy
  exact (P.right y hy).act P.coords P.plus p

theorem Moving.symbol (hx : x ∈ P.U) (s : ContDiff ℝ ∞ σ) (f : E → F) :
    A.right.symbol (σ ∘ P.q) (reframe P.q P.C f) =ᶠ[𝓝 x]
      reframe P.q P.B (D.right.symbol σ f) := by
  filter_upwards [P.opens.mem_nhds hx] with y hy
  exact (P.right y hy).symbol P.coords s f

theorem Moving.lap (hx : x ∈ P.U) (p : ContDiff ℝ ∞ f) :
    A.lap (reframe P.q P.C f) x = P.C x (D.lap f (P.q x)) := by
  exact (A.left.locality (P.adapt hx p)).eq_of_nhds.trans
    ((P.left x hx).act P.coords P.minus (D.right.regular p))

theorem Moving.cross (hx : x ∈ P.U) (s : ContDiff ℝ ∞ σ) (p : ContDiff ℝ ∞ f) :
    A.cross (σ ∘ P.q) (reframe P.q P.C f) x = P.C x (D.cross σ f (P.q x)) := by
  simp only [PairOp.cross, Pi.add_apply,map_add]
  apply congrArg₂ (· + ·)
  · exact (A.left.locality (P.symbol hx s f)).eq_of_nhds.trans
      ((P.left x hx).act P.coords P.minus (D.right.regular_symbol s p))
  · refine Eq.trans ?_ ((P.left x hx).symbol P.coords s (D.right.act f))
    rw [FirstOrder.symbol,FirstOrder.symbol,(P.adapt hx p).eq_of_nhds]

theorem Moving.square (hx : x ∈ P.U) (s : ContDiff ℝ ∞ σ) (f : E → F) :
    A.square (σ ∘ P.q) (reframe P.q P.C f) x = P.C x (D.square σ f (P.q x)) := by
  refine Eq.trans ?_ ((P.left x hx).symbol P.coords s (D.right.symbol σ f))
  exact congrArg (fun w => A.left.B x ((fderiv ℝ (σ ∘ P.q) x).smulRight w))
    (P.symbol hx s f).eq_of_nhds

theorem Moving.eikonal (s : ContDiff ℝ ∞ σ) (e : D.Eikonal σ S) :
    A.Eikonal (σ ∘ P.q) P.K := by
  intro y hy u
  obtain ⟨v,rfl⟩ := P.onto y hy u
  have z := P.square (P.inside hy) s (fun _ => v)
  have b : D.square σ (fun _ => v) (P.q y) = (-σ (P.q y)) • v :=
    e _ (P.land hy) v
  rw [b,map_smul] at z
  change A.square (σ ∘ P.q) (reframe P.q P.C (fun _ => v)) y = _
  exact z

theorem Moving.transport (hx : x ∈ P.U) (s : ContDiff ℝ ∞ σ) (p : ContDiff ℝ ∞ f)
    (j m : ℕ) : A.transport (σ ∘ P.q) (reframe P.q P.C f) j m x =
      P.C x (D.transport σ f j m (P.q x)) := by
  simp only [PairOp.transport,Pi.sub_apply,Pi.smul_apply,map_sub,map_smul,P.cross hx s p]
  rfl

theorem Moving.error (hx : x ∈ P.U) (s : ContDiff ℝ ∞ σ)
    {a : ℕ → E → F} (p : ∀ i, ContDiff ℝ ∞ (a i)) (m j : ℕ) :
    A.error (σ ∘ P.q) (fun i => reframe P.q P.C (a i)) m j x =
      P.C x (D.error σ a m j (P.q x)) := by
  cases j with
  | zero => exact P.transport hx s (p 0) 0 m
  | succ j =>
    simp only [PairOp.error,Pi.add_apply,map_add,P.lap hx (p j),P.transport hx s (p (j+1))]

theorem Moving.support (u : tsupport f ⊆ S) : tsupport (reframe P.q P.C f) ⊆ P.K := by
  apply closure_minimal _ P.compact.isClosed
  intro y hy
  by_contra h
  apply hy
  rcases P.outside y h with q|c
  · have a : f (P.q y) = 0 :=
      (notMem_tsupport_iff_eventuallyEq.mp (fun k => q (u k))).eq_of_nhds
    rw [reframe,a,map_zero]
  · simp [reframe,c]

end

/-! ## Transport of the complete local heat expansion -/

section
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {D A : PairOp E F G} {N m : ℕ} (H : LocalHeat D N m) (P : Moving D A H.S)

theorem LocalHeat.transfer_transport (x : E) (hx : x ∈ P.K)
    (e : (H.σ ∘ P.q) x = 0) (j : ℕ) (hj : j ≤ N) :
    ∀ᶠ y in 𝓝 x, A.error (H.σ ∘ P.q) (fun i => reframe P.q P.C (H.a i)) m j y = 0 := by
  have z := (P.coords.continuous.tendsto x).eventually
    (H.transport _ (P.land hx) e j hj)
  filter_upwards [P.opens.mem_nhds (P.inside hx),z] with y hy u
  rw [P.error hy H.phase H.regular, u, map_zero]

def LocalHeat.transfer : LocalHeat A N m where
  S := P.K
  compact := P.compact
  σ := H.σ ∘ P.q
  phase := H.phase.comp P.coords
  sign := fun _ h => H.sign _ (P.land h)
  eikonal := P.eikonal H.phase H.eikonal
  a := fun j => reframe P.q P.C (H.a j)
  regular := fun j => reframe_smooth P.coords P.plus (H.regular j)
  box := fun j => P.support (H.box j)
  transport := H.transfer_transport P

theorem LocalHeat.transfer_series (t : ℝ) :
    series N m (H.transfer P).σ (H.transfer P).a t =
      reframe P.q P.C (series N m H.σ H.a t) := by
  funext x
  simp [transfer,reframe,series,layer,bell,map_sum]

end

/-! ## Normal coordinates depending on the column -/

section
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {D A : PairOp E F G} {m : ℕ} {S : Set E}

def Moving.ident (D : PairOp E F G) (h : IsCompact S) : Moving D D S where
  q := id
  C := fun _ => ContinuousLinearMap.id ℝ F
  B := fun _ => ContinuousLinearMap.id ℝ G
  coords := contDiff_id
  plus := contDiff_const
  minus := contDiff_const
  K := S
  compact := h
  land := mapsTo_id _
  outside := fun _ h => Or.inl h
  onto := fun _ _ => Function.surjective_id
  U := univ
  opens := isOpen_univ
  inside := subset_univ _
  right := by
    intro x _
    constructor
    · intro u
      simp
    · intro L
      simp
  left := by
    intro x _
    constructor
    · intro u
      simp
    · intro L
      simp

structure MovingChart (A : PairOp E F G) (m : ℕ) where
  normal : PairOp E F G
  chart : NormalChart normal m
  frame : Moving normal A (tsupport chart.c)

def NormalChart.toMoving (H : NormalChart D m) : MovingChart D m where
  normal := D
  chart := H
  frame := Moving.ident D H.compact

def MovingChart.build [FiniteDimensional ℝ E] [CompleteSpace F]
    (C : MovingChart A m) (N : ℕ) {b : E → F} (p : ContDiff ℝ ∞ b) : LocalHeat A N m :=
  (C.chart.build N p).transfer C.frame

theorem MovingChart.leading [FiniteDimensional ℝ E] [CompleteSpace F]
    (C : MovingChart A m) (N : ℕ) {b : E → F} (p : ContDiff ℝ ∞ b)
    {x : E} (hx : x ∈ C.frame.K) (hz : (C.build N p).σ x = 0) :
    (C.build N p).a 0 x =
      C.chart.c (C.frame.q x) • C.frame.C x (b (C.frame.q x)) := by
  change C.frame.C x ((C.chart.build N p).a 0 (C.frame.q x)) = _
  rw [C.chart.leading N p (C.chart.inside (C.frame.land hx)) hz,map_smul]

theorem MovingChart.next [FiniteDimensional ℝ E] [CompleteSpace F]
    (C : MovingChart A m) (N : ℕ) {b : E → F} (p : ContDiff ℝ ∞ b)
    {x : E} (hx : x ∈ C.frame.K) (hz : (C.build N p).σ x = 0) (j : ℕ) :
    A.lap ((C.build N p).a j) x + ((j+1 : ℕ) : ℝ) • (C.build N p).a (j+1) x = 0 := by
  let H := C.chart.build N p
  have k := C.chart.next N p (C.frame.land hx) hz j
  have r := congrArg (C.frame.C x) k
  rw [map_add,map_smul,map_zero] at r
  change A.lap (reframe C.frame.q C.frame.C (H.a j)) x +
    ((j+1 : ℕ) : ℝ) • C.frame.C x (H.a (j+1) (C.frame.q x)) = 0
  rw [C.frame.lap (C.frame.inside hx) (H.regular j)]
  exact r

theorem MovingChart.uniform [FiniteDimensional ℝ E] [CompleteSpace F]
    (C : MovingChart A m) {b : E → F} (p : ContDiff ℝ ∞ b)
    {d N : ℕ} (cut : m+d ≤ N) (L : F →L[ℝ] ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Ioc (0:ℝ) 1, ∀ x,
      ‖iteratedFDeriv ℝ d (L ∘ A.remainder N m (C.build N p).σ (C.build N p).a t) x‖ ≤ B := by
  exact (C.build N p).remainder_bound L cut

end

end TraceBalance
end
