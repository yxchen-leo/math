module

public import Math.Support.Topology.K3FlowObstruction
public import Math.Library.Analysis.FamilyInverse

@[expose] public section

/-!
# A smooth section from a time map of a C¹ flow

The main step is a uniform approximation theorem controlling the value
and the derivative along the flow. With it we smooth a circle coordinate
while keeping the speed strictly positive. The corrected phase is smooth
in local lifts on open neighborhoods. A common atlas works at all orders.

The return map constructed here and its inverse have regularity C¹.
The last theorem is conditional on the stated four-dimensional obstruction.
Chen Yanxi (@yxchen-leo) and OpenAI Codex (gpt-6.3-astra).
-/

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory
noncomputable section
namespace PhaseObstruction
namespace SmoothSection

/-! ## Smoothing a transverse phase -/

section
universe u
variable {n : ℕ} {M : Type u} [MetricSpace M]
  [ChartedSpace (Coord n) M] [IsManifold (𝓡 n) ∞ M]
variable [CompactSpace M]

/-- A real C¹ correction to a circle coordinate whose corrected local lifts
are smooth. No global real lift of the coordinate is required. -/
theorem phase_correction {p : M → Circle200} (hp : Continuous p)
    (h : ∀ x, ContMDiffAt (𝓡 n) 𝓘(ℝ,ℝ) 1 (turn p x) x) :
    ∃ g : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ,ℝ) 1 g ∧
      ∀ x, ContMDiffAt (𝓡 n) 𝓘(ℝ,ℝ) ∞ (fun y => turn p x y + g y) x := by
  let U := fun z => p ⁻¹' Metric.ball (p z) 1
  obtain ⟨S,w,r,t,b⟩ := partition (n := n) U
    (fun _ => Metric.isOpen_ball.preimage hp) (fun _ => Metric.mem_ball_self zero_lt_one)
  let g := fun x => ∑ i, w i x * turn p x i.val
  have small {x z : M} (a : x ∈ U z) : |turn p x z| ≤ 40 := by
    rw [turn,liftShort_norm,← dist_eq_norm,dist_comm]
    exact (Metric.mem_ball.mp a).le.trans (by norm_num)
  have L (x : M) : ContMDiffAt (𝓡 n) 𝓘(ℝ,ℝ) ∞ (fun y => turn p x y + g y) x := by
    have A : ContMDiff (𝓡 n) 𝓘(ℝ,ℝ) ∞ (fun y => ∑ i, w i y * turn p x i.val) :=
      ContMDiff.sum (f := fun i y => w i y * turn p x i.val) (t := Finset.univ)
        fun i _ => (contDiff_mul (𝕜 := ℝ) (𝔸 := ℝ)).contMDiff.comp ((r i).prodMk_space contMDiff_const)
    apply (A x).congr_of_eventuallyEq
    filter_upwards [((Metric.isOpen_ball.preimage hp).mem_nhds
      (show x ∈ U x from Metric.mem_ball_self zero_lt_one))] with y hy
    have a : |turn p x y| ≤ 40 := by
      rw [turn,liftShort_norm,← dist_eq_norm]
      exact (Metric.mem_ball.mp hy).le.trans (by norm_num)
    have e (i : ↥S) (_ : i ∈ Finset.univ) :
        w i y * turn p x i.val = w i y * (turn p x y + turn p y i.val) := by
      by_cases z : w i y = 0
      · simp [z]
      rw [turn_add p x y i.val a (small (b i (subset_tsupport _ z)))]
    rw [Finset.sum_congr rfl e]
    simp only [g,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,t,one_mul]
  refine ⟨g,fun x => ?_,L⟩
  have A := ((L x).of_le (show 1 ≤ ∞ by simp)).sub (h x)
  simpa only [Pi.sub_def,add_sub_cancel_left] using A

theorem near_phase {B : CircleMotion M} (h : B.COne n) {δ : ℝ} (d : 0 < δ) :
    ∃ f : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ,ℝ) 1 f ∧
      (∀ x, ‖f x‖ + ‖along B.act f x‖ ≤ δ) ∧
      ∀ x, ContMDiffAt (𝓡 n) 𝓘(ℝ,ℝ) ∞
        (turn (fun y => B.phase y + (f y : Circle200)) x) x := by
  obtain ⟨g,hg,L⟩ := phase_correction B.cont h.1
  obtain ⟨a,ha,A⟩ := smooth_along h.2 hg δ d
  have c := ha.of_le (show 1 ≤ ∞ by simp)
  let f := fun x => g x - a x
  have cf : ContMDiff (𝓡 n) 𝓘(ℝ,ℝ) 1 f := hg.sub c
  refine ⟨f,cf,?_,?_⟩
  · intro x
    have E : along B.act f x = along B.act g x - along B.act a x :=
      ((along_at h.2 (hg x)).sub (along_at h.2 (c x))).deriv
    rw [E,show f x = g x - a x from rfl,norm_sub_rev,norm_sub_rev (along B.act g x)]
    exact A x
  intro x
  apply (((L x).sub (ha x)).sub (contMDiffAt_const (c := f x))).congr_of_eventuallyEq
  filter_upwards [turn_shift B.cont cf.continuous x] with y hy
  rw [hy]
  change turn B.phase x y + (g y - a y) - f x = turn B.phase x y + g y - a y - f x
  ring

def SmoothPhase (n : ℕ) [ChartedSpace (Coord n) M] (A : CircleMotion M) : Prop :=
  (∀ x, ContMDiffAt (𝓡 n) 𝓘(ℝ,ℝ) ∞ (turn A.phase x) x) ∧
    ContMDiff ((𝓘(ℝ,ℝ)).prod (𝓡 n)) (𝓡 n) 1 (fun p : ℝ × M => A.act p.1 p.2)

theorem adjust {B : CircleMotion M} (h : B.COne n) {f : M → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ,ℝ) 1 f)
    (u : ∀ x, ‖f x‖ + ‖along B.act f x‖ ≤ (1:ℝ)/2)
    (s : ∀ x, ContMDiffAt (𝓡 n) 𝓘(ℝ,ℝ) ∞
      (turn (fun y => B.phase y + (f y : Circle200)) x) x) :
    ∃ A : CircleMotion M, (∀ x, A.phase x = B.phase x + (f x : Circle200)) ∧ SmoothPhase n A := by
  let L : OrbitLift B.act B.phase :=
    ⟨fun t _ => t,continuous_fst,fun _ => rfl,fun t x => by rw [B.move,add_sub_cancel_right]⟩
  let v := fun x => 1 + along B.act f x
  have hv : Continuous v :=
    continuous_const.add (continuous_iff_continuousAt.mpr fun x => along_continuousAt h.2 (hf x))
  have ht (x : M) : v x ≠ 0 := by
    have a : ‖along B.act f x‖ ≤ (1:ℝ)/2 := by linarith only [u x,norm_nonneg (f x)]
    rw [Real.norm_eq_abs,abs_le] at a
    unfold v
    linarith
  have D (x : M) : HasDerivAt (fun t => (L.shift f hf.continuous).step t x) (v x) 0 :=
    ((hasDerivAt_id' (0:ℝ)).add (along_at h.2 (hf x))).sub_const (f x)
  obtain ⟨T⟩ := (L.shift f hf.continuous).inverse_nonempty hv ht D
  have c : Continuous (fun x => B.phase x + (f x : Circle200)) :=
    B.cont.add ((AddCircle.continuous_mk' 200).comp hf.continuous)
  refine ⟨T.motion c,fun x => rfl,s,?_⟩
  exact h.2.comp ((T.smooth h.2 (fun x => (s x).of_le (by simp)) ht D).prodMk contMDiff_snd)

theorem smooth_motion {B : CircleMotion M} (h : B.COne n)
    {p : M → Circle200} (w : SameClass p B.phase) :
    ∃ A : CircleMotion M, SameClass p A.phase ∧ SmoothPhase n A := by
  obtain ⟨f,hf,u,s⟩ := near_phase h (by norm_num : 0 < (1:ℝ)/2)
  obtain ⟨A,e,r⟩ := adjust h hf u s
  obtain ⟨H,c,l,d⟩ := w
  refine ⟨A,⟨fun z => H z + ((z.1 * f z.2 : ℝ) : Circle200),?_,?_,?_⟩,r⟩
  · exact c.add ((AddCircle.continuous_mk' 200).comp
      (continuous_fst.mul (hf.continuous.comp continuous_snd)))
  · intro x; simp [l]
  intro x; simp [d,e]

theorem smooth_motion_of_time_map {p : M → Circle200} (hp : Continuous p)
    (Ψ : Flow ℝ M)
    (hΨ : ContMDiff ((𝓘(ℝ,ℝ)).prod (𝓡 n)) (𝓡 n) 1 (fun z : ℝ × M => Ψ z.1 z.2))
    (T : ℝ) (hm : ∀ x, p (Ψ T x) ≠ p x) :
    ∃ A : CircleMotion M, SameClass p A.phase ∧ SmoothPhase n A := by
  obtain ⟨B,h,b⟩ := motion_of_time_map hp Ψ hΨ T hm
  exact smooth_motion b h

end

/-! ## Changing the base point of a lift -/

section
universe u
variable {n : ℕ} {M : Type u} [MetricSpace M]
  [ChartedSpace (Coord n) M] [IsManifold (𝓡 n) ∞ M]

omit [IsManifold (𝓡 n) ∞ M] in
theorem turn_near {p : M → Circle200} (hp : Continuous p)
    (h : ∀ x, ContMDiffAt (𝓡 n) 𝓘(ℝ,ℝ) ∞ (turn p x) x) (x : M) :
    ∀ᶠ y in 𝓝 x, ContMDiffAt (𝓡 n) 𝓘(ℝ,ℝ) ∞ (turn p x) y := by
  have o (a : M) : ∀ᶠ b in 𝓝 a, |turn p a b| ≤ 40 :=
    ((turn_continuousAt hp a).abs.eventually
      (gt_mem_nhds (by simp [turn_self] : |turn p a a| < 40))).mono fun _ e => e.le
  filter_upwards [o x] with y hy
  apply ((contMDiffAt_const (c := turn p x y)).add (h y)).congr_of_eventuallyEq
  filter_upwards [o y] with z hz
  exact turn_add p x y z hy hz

end

/-! ## Smooth graphs on neighborhoods -/

section
universe u
variable {d : ℕ}

theorem split_local {F : Coord (d+1) → ℝ} {a : Coord (d+1)}
    (h : ∀ᶠ z in 𝓝 a, ContDiffAt ℝ ∞ F z) (h0 : F a = 0) (hv : ∃ v, fderiv ℝ F a v = 1) :
    ∃ K : Coord (d+1) →L[ℝ] Coord d, ∃ G : Coord d → Coord (d+1),
      (∀ᶠ y in 𝓝 (K a), ContDiffAt ℝ ∞ G y) ∧ G (K a) = a ∧
      (∀ᶠ z in 𝓝 a, F z = 0 → G (K z) = z) ∧
      (∀ᶠ y in 𝓝 (K a), F (G y) = 0 ∧ K (G y) = y) := by
  obtain ⟨K,L,e⟩ := split_scalar _ hv
  let P := fun z => (F z,K z)
  have c := h.self_of_nhds.of_le (show 1 ≤ ∞ by simp)
  have D : HasFDerivAt P L.toContinuousLinearMap a := by
    rw [← e]
    exact (c.differentiableAt one_ne_zero).hasFDerivAt.prodMk K.hasFDerivAt
  have H : ContDiffAt ℝ 1 P a := c.prodMk K.contDiff.contDiffAt
  let U := ContDiffAt.toOpenPartialHomeomorph P H D one_ne_zero
  have A : a ∈ U.source := H.mem_toOpenPartialHomeomorph_source D one_ne_zero
  let i : Coord d → ℝ × Coord d := fun y => (0,y)
  have B : i (K a) = P a := by simp [i,P,h0]
  have C : ContDiff ℝ ∞ i := contDiff_const.prodMk contDiff_id
  refine ⟨K,U.symm ∘ i,?_,?_,?_,?_⟩
  · have V : ∀ᶠ z in 𝓝 a, ContDiffAt ℝ ∞ U z :=
      h.mono fun _ hz => hz.prodMk K.contDiff.contDiffAt
    have X : ∀ᶠ y in 𝓝 (i (K a)), ContDiffAt ℝ ∞ U.symm y := B.symm ▸ smooth_inverse U A V D
    exact ((C.continuous.continuousAt (x := K a)).eventually X).mono fun y hy =>
      hy.comp _ C.contDiffAt
  · exact (congrArg U.symm B).trans (U.left_inv A)
  · filter_upwards [U.open_source.mem_nhds A] with z hz e0
    have J : i (K z) = U z := by change ((0:ℝ),K z) = (F z,K z); rw [e0]
    exact (congrArg U.symm J).trans (U.left_inv hz)
  have Z : i (K a) ∈ U.target := B.symm ▸ U.map_source A
  filter_upwards [(C.continuous.continuousAt (x := K a)).eventually (U.open_target.mem_nhds Z)] with y hy
  exact ⟨congrArg Prod.fst (U.right_inv hy),congrArg Prod.snd (U.right_inv hy)⟩

/-- A parametrization of a slice and an ambient coordinate map, on neighborhoods. -/
def SmoothSlice (d : ℕ) {W : Type*} [TopologicalSpace W] [ChartedSpace (Coord (d+1)) W]
    (S : Set W) (x : W) : Prop :=
  ∃ p : W → Coord d, ∃ g : Coord d → W,
    (∀ᶠ z in 𝓝 x, ContMDiffAt (𝓡 (d+1)) (𝓡 d) ∞ p z) ∧
    (∀ᶠ y in 𝓝 (p x), ContMDiffAt (𝓡 d) (𝓡 (d+1)) ∞ g y) ∧
    g (p x) = x ∧ (∀ᶠ z in 𝓝 x, z ∈ S → g (p z) = z) ∧
    (∀ᶠ y in 𝓝 (p x), g y ∈ S ∧ p (g y) = y)

end

/-! ## Passing through a chart -/

section
universe u
variable {d : ℕ}
variable {W : Type u} [TopologicalSpace W] [ChartedSpace (Coord (d+1)) W]
  [IsManifold (𝓡 (d+1)) ∞ W]

theorem smooth_slice_at {x : W} {f : W → ℝ} (hx : f x = 0)
    (hf : ∀ᶠ z in 𝓝 x, ContMDiffAt (𝓡 (d+1)) 𝓘(ℝ,ℝ) ∞ f z)
    (γ : ℝ → W) (hγ : ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 (d+1)) 1 γ 0)
    (h0 : γ 0 = x) (h1 : HasDerivAt (f ∘ γ) 1 0) :
    SmoothSlice d {z | f z = 0} x := by
  let e := extChartAt (𝓡 (d+1)) x
  have he : ContMDiffAt (𝓡 (d+1)) (𝓡 (d+1)) ∞ (fun y : W => e y) x := contMDiffAt_extChartAt
  have D : ∀ᶠ z in 𝓝 (e x), ContMDiffAt (𝓡 (d+1)) (𝓡 (d+1)) ∞ e.symm z := by
    have m : ∀ᶠ z in 𝓝 (e x), z ∈ e.target := extChartAt_target_mem_nhds x
    exact (eventually_mem_nhds_iff.mpr m).mono fun y hy =>
      ((contMDiffOn_extChartAt_symm x) y (mem_of_mem_nhds hy)).contMDiffAt hy
  have L : e.symm (e x) = x := extChartAt_to_inv x
  have T : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    simpa only [ContinuousAt,L] using D.self_of_nhds.continuousAt
  have C : ∀ᶠ z in 𝓝 (e x), ContDiffAt ℝ ∞ (f ∘ e.symm) z := by
    filter_upwards [T.eventually hf,D] with y a b
    exact (a.comp y b).contDiffAt
  have J : (f ∘ e.symm) (e x) = 0 := (congrArg f L).trans hx
  obtain ⟨K,G,hG,G0,Q,B⟩ := split_local C J
    (transverse_coordinate (hf.self_of_nhds.of_le (by simp)) γ hγ h0 h1)
  have CG : Tendsto G (𝓝 (K (e x))) (𝓝 (e x)) := by
    simpa only [ContinuousAt,G0] using hG.self_of_nhds.continuousAt
  refine ⟨K ∘ e,e.symm ∘ G,?_,?_,(congrArg e.symm G0).trans L,?_,?_⟩
  · have m : ∀ᶠ z in 𝓝 x, z ∈ (chartAt (Coord (d+1)) x).source := chart_source_mem_nhds _ _
    filter_upwards [(eventually_mem_nhds_iff.mpr m)] with z hz
    exact K.contDiff.contMDiff.contMDiffAt.comp z
      ((contMDiffOn_extChartAt z (mem_of_mem_nhds hz)).contMDiffAt hz)
  · filter_upwards [CG.eventually D,hG] with y a b
    exact a.comp y b.contMDiffAt
  · filter_upwards [he.continuousAt.eventually Q,show e.source ∈ 𝓝 x from extChartAt_source_mem_nhds x] with z hz hs fz
    have c : (f ∘ e.symm) (e z) = 0 := (congrArg f (e.left_inv hs)).trans fz
    exact (congrArg e.symm (hz c)).trans (e.left_inv hs)
  filter_upwards [B,CG.eventually (show ∀ᶠ z in 𝓝 (e x), z ∈ e.target from extChartAt_target_mem_nhds x)] with y hy ht
  exact ⟨hy.1,(congrArg K (e.right_inv ht)).trans hy.2⟩

end

/-! ## A single atlas for all orders -/

section
universe u
variable {d : ℕ}
variable {W : Type u} [TopologicalSpace W] [ChartedSpace (Coord (d+1)) W]
  [IsManifold (𝓡 (d+1)) ∞ W]
variable {S : Set W}

def SmoothChart (d : ℕ) {W : Type*} [TopologicalSpace W] [ChartedSpace (Coord (d+1)) W]
    {S : Set W} (e : OpenPartialHomeomorph (↥S) (Coord d)) : Prop :=
  ∃ p : W → Coord d, (∀ z, e z = p z.val) ∧
    (∀ z ∈ e.source, ContMDiffAt (𝓡 (d+1)) (𝓡 d) ∞ p z.val) ∧
    ∀ y ∈ e.target, ContMDiffAt (𝓡 d) (𝓡 (d+1)) ∞ (Subtype.val ∘ e.symm) y

omit [IsManifold (𝓡 (d+1)) ∞ W] in
theorem SmoothSlice.chart (x : ↥S) (h : SmoothSlice d S x.val) :
    ∃ e : OpenPartialHomeomorph (↥S) (Coord d), x ∈ e.source ∧ SmoothChart d e := by
  classical
  obtain ⟨p,g,hp,hg,_,L,R⟩ := h
  let f := fun z : ↥S => p z.val
  let j : Coord d → ↥S := fun y => if e : g y ∈ S then ⟨g y,e⟩ else x
  have w (y : Coord d) (e : g y ∈ S) : (j y).val = g y := by simp [j,e]
  let A := fun z : ↥S => ContMDiffAt (𝓡 (d+1)) (𝓡 d) ∞ p z.val
  let B := fun y => ContMDiffAt (𝓡 d) (𝓡 (d+1)) ∞ (Subtype.val ∘ j) y
  have V : ∀ᶠ y in 𝓝 (p x.val), (j y).val = g y := R.mono (fun y hy => w y hy.1)
  have U : ∀ᶠ z in 𝓝 x, ContinuousAt f z ∧ j (f z) = z ∧ A z := by
    have K := hp
    have C : Tendsto (@Subtype.val W (· ∈ S)) (𝓝 x) (𝓝 x.val) := continuous_subtype_val.continuousAt
    filter_upwards [C.eventually L,C.eventually K] with z hz hz'
    have e : g (f z) = z.val := hz z.property
    exact ⟨hz'.continuousAt.comp continuous_subtype_val.continuousAt,
      Subtype.ext ((w _ (e.symm ▸ z.property)).trans e),hz'⟩
  have J : ∀ᶠ y in 𝓝 (f x), ContinuousAt j y ∧ f (j y) = y ∧ B y := by
    have K : ∀ᶠ y in 𝓝 (f x), B y := by
      filter_upwards [hg,eventually_mem_nhds_iff.mpr V] with y hy vy
      exact hy.congr_of_eventuallyEq vy
    filter_upwards [K,V,R] with y hy e hy'
    exact ⟨Topology.IsInducing.subtypeVal.continuousAt_iff.mpr hy.continuousAt,
      (congrArg p e).trans hy'.2,hy⟩
  obtain ⟨e,hx,he,hj,u,v⟩ := chart_of_germs A B U J
  refine ⟨e,hx,p,fun z => congr_fun he z,u,?_⟩
  rw [hj]
  exact v

omit [IsManifold (𝓡 (d+1)) ∞ W] in
theorem SmoothChart.compatible {e f : OpenPartialHomeomorph (↥S) (Coord d)}
    (he : SmoothChart d e) (hf : SmoothChart d f)
    {x : Coord d} (hx : x ∈ e.target) (hy : e.symm x ∈ f.source) :
    ContDiffAt ℝ ∞ (fun y => f (e.symm y)) x := by
  obtain ⟨_,_,_,E⟩ := he
  obtain ⟨p,hp,H,_⟩ := hf
  have r := ((H _ hy).comp_of_eq (E _ hx) rfl).contDiffAt
  simpa only [hp, Function.comp_def] using r

omit [IsManifold (𝓡 (d+1)) ∞ W] in
theorem SmoothChart.manifold [ChartedSpace (Coord d) (↥S)]
    (good : ∀ e ∈ atlas (Coord d) (↥S), SmoothChart d e) :
    IsManifold (𝓡 d) ∞ (↥S) := by
  apply isManifold_of_contDiffOn
  intro e f he hf x hx
  have h : x ∈ e.target ∧ e.symm x ∈ f.source := hx.1
  exact ((good _ he).compatible (good _ hf) h.1 h.2).contDiffWithinAt

omit [IsManifold (𝓡 (d+1)) ∞ W] in
theorem smooth_atlas (hs : ∀ z ∈ S, SmoothSlice d S z) :
    ∃ (_ : ChartedSpace (Coord d) (↥S)), IsManifold (𝓡 d) ∞ (↥S) ∧
      ∀ e ∈ atlas (Coord d) (↥S), SmoothChart d e := by
  choose e he h using fun z : ↥S => (hs z.val z.property).chart z
  let A : ChartedSpace (Coord d) (↥S) := ⟨range e,e,he,fun z => mem_range_self z⟩
  let _ := A
  have H : ∀ c ∈ atlas (Coord d) (↥S), SmoothChart d c := by
    rintro _ ⟨z,rfl⟩
    exact h z
  exact ⟨A,SmoothChart.manifold H,H⟩

end

/-! ## The return diffeomorphism on a smooth manifold -/

section
universe u
variable {d : ℕ}
variable {W : Type u} [MetricSpace W] [ChartedSpace (Coord (d+1)) W]
  [IsManifold (𝓡 (d+1)) ∞ W]

theorem SmoothPhase.level {B : CircleMotion W} (h : SmoothPhase (d+1) B) :
    ∀ z ∈ {w : W | B.phase w = 0}, SmoothSlice d {w : W | B.phase w = 0} z := by
  intro z hz
  have L : {w : W | B.phase w = 0} = {w | turn B.phase z w = 0} := by
    ext w
    have h0 : B.phase z = 0 := hz
    change B.phase w = 0 ↔ turn B.phase z w = 0
    constructor
    · intro hw
      rw [turn,hw,h0,sub_zero,← AddCircle.coe_zero (200:ℝ)]
      exact liftShort_coe (by norm_num)
    intro hw
    have E := coe_liftShort (B.phase w - B.phase z)
    rw [show liftShort (B.phase w - B.phase z) = 0 from hw,AddCircle.coe_zero,h0,sub_zero] at E
    exact E.symm
  let γ := fun t => B.act t z
  have H : ContMDiff 𝓘(ℝ,ℝ) (𝓡 (d+1)) 1 γ := h.2.comp (contMDiff_id.prodMk contMDiff_const)
  have A : HasDerivAt (turn B.phase z ∘ γ) 1 0 := by
    apply (hasDerivAt_id' (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) (by norm_num : (0:ℝ)<80)] with t ht
    have a : |t| < 80 := by simpa [Metric.mem_ball] using ht
    change liftShort (B.phase (B.act t z) - B.phase z) = t
    rw [B.move,add_sub_cancel_right,liftShort_coe a.le]
  rw [L]
  exact smooth_slice_at (turn_self B.phase z) (turn_near B.cont h.1 z)
    γ (H 0) (by simp [γ,B.act.map_zero]) A

/-- A C¹ diffeomorphism for an actual smooth atlas. -/
def SmoothReturn (d : ℕ) {Y : Type*} [TopologicalSpace Y] (s : Y ≃ₜ Y) : Prop :=
  ∃ (_ : ChartedSpace (Coord d) Y), IsManifold (𝓡 d) ∞ Y ∧
    ContMDiff (𝓡 d) (𝓡 d) 1 s ∧ ContMDiff (𝓡 d) (𝓡 d) 1 s.symm

theorem SmoothPhase.return_map {B : CircleMotion W} (h : SmoothPhase (d+1) B) :
    SmoothReturn d B.returnHomeomorph := by
  obtain ⟨a,i,H⟩ := smooth_atlas h.level
  have A : ∀ e ∈ atlas (Coord d) (↥{w : W | B.phase w = 0}), SliceChart d e := by
    intro e he
    obtain ⟨p,P,u,v⟩ := H e he
    exact ⟨p,P,fun x b => (u x b).of_le (by simp),fun y b => (v y b).of_le (by simp)⟩
  refine ⟨a,i,?_,?_⟩
  · exact SliceChart.restrict_map A B.returnHomeomorph.continuous (B.act 200)
      (h.2.comp (contMDiff_const.prodMk contMDiff_id)) (fun _ => rfl)
  exact SliceChart.restrict_map A B.returnHomeomorph.symm.continuous (B.act (-200))
    (h.2.comp (contMDiff_const.prodMk contMDiff_id)) (fun _ => rfl)

end

/-! ## Uniform separation from all time maps -/

section
universe u
variable {M : Type u} [MetricSpace M] [CompactSpace M] {d : ℕ}
  [ChartedSpace (Coord (d+1)) M] [IsManifold (𝓡 (d+1)) ∞ M]

/-- Every smooth section and every C¹ return on it are allowed. -/
def Obstruction (d : ℕ) {X : Type u} [TopologicalSpace X] (τ : X → X) : Prop :=
  ∀ (Y : Type u) [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [SecondCountableTopology Y] (s : Y ≃ₜ Y), SmoothReturn d s →
      ¬ CircleMotion.Related τ s

theorem forced (P : CircleMotion M) (o : Obstruction d P.monodromy) (Ψ : Flow ℝ M)
    (hΨ : ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 (d+1))) (𝓡 (d+1)) 1 (fun z : ℝ × M => Ψ z.1 z.2))
    (T : ℝ) : ∃ x, P.phase (Ψ T x) = P.phase x := by
  by_contra! H
  obtain ⟨B,⟨V,hV,h0,h1⟩,hB⟩ := smooth_motion_of_time_map P.cont Ψ hΨ T H
  have cls : IsClosed {x | B.phase x = 0} := isClosed_eq B.cont continuous_const
  let _ : CompactSpace B.Fiber := isCompact_iff_compactSpace.mp cls.isCompact
  obtain ⟨l⟩ := CircleMotion.change_of_homotopy P B V hV h0 h1
  exact o B.Fiber B.returnHomeomorph hB.return_map l.related

/-- Uniform separation from every time map, even if the comparison
map f has no given isotopy or flow, provided f moves the entire phase. -/
theorem separation (P : CircleMotion M) (o : Obstruction d P.monodromy)
    (f : C(M,M)) (h : ∀ x, P.phase (f x) ≠ P.phase x) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ Ψ : Flow ℝ M,
      ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 (d+1))) (𝓡 (d+1)) 1 (fun p : ℝ × M => Ψ p.1 p.2) →
        ∀ T : ℝ, ∃ x, ε ≤ dist (f x) (Ψ T x) := by
  let _ : Fact (0 < (200:ℝ)) := period_pos
  have dc := (P.cont.comp f.continuous).dist P.cont
  obtain ⟨δ,hδ,H⟩ := isCompact_univ.exists_forall_le' dc.continuousOn
    (a := (0:ℝ)) (fun x _ => dist_pos.mpr (h x))
  obtain ⟨ε,hε,Q⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous P.cont) δ hδ
  refine ⟨ε,hε,fun Ψ hΨ T => ?_⟩
  obtain ⟨x,hx⟩ := forced P o Ψ hΨ T
  refine ⟨x,le_of_not_gt fun z => ?_⟩
  have E := Q z
  rw [hx] at E
  exact E.not_ge (H x (mem_univ x))

theorem refutation (P : CircleMotion M) (o : Obstruction d P.monodromy) :
    ¬ (∀ (n : ℕ) (M : Type u) [MetricSpace M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (Φ : Flow ℝ M) (ε : ℝ), 0 < ε →
    ∃ Ψ : Flow ℝ M,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) 1
        (fun p : ℝ × M => Ψ p.1 p.2) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : M, dist (Φ t x) (Ψ t x) < ε) := by
  let f : C(M,M) := ⟨P.act 100,P.act.continuous continuous_const continuous_id⟩
  have mv (x : M) : P.phase (f x) ≠ P.phase x := by
    change P.phase (P.act 100 x) ≠ _
    rw [P.move]
    exact fun h => Involution.half_nonzero (add_right_cancel (h.trans (zero_add _).symm))
  obtain ⟨ε,hε,E⟩ := separation P o f mv
  let Φ : Flow ℝ M := ⟨fun t x => P.act (100*t) x,
    P.act.continuous ((continuous_const (y := (100:ℝ))).mul continuous_fst) continuous_snd,
    fun t s x => by rw [mul_add,P.act.map_add],fun x => by simp [P.act.map_zero]⟩
  intro h
  obtain ⟨Ψ,hΨ,H⟩ := h (d+1) M Φ ε hε
  obtain ⟨x,hx⟩ := E Ψ hΨ 1
  have w := H 1 (right_mem_Icc.mpr zero_le_one) x
  change dist (P.act (100*1) x) (Ψ 1 x) < ε at w
  rw [mul_one] at w
  exact hx.not_gt w

end

end SmoothSection
end PhaseObstruction
end
