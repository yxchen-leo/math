module

public import Math.Support.Topology.K3FlowObstruction.SmoothSection
public import Mathlib.Geometry.Manifold.Algebra.Structures

@[expose] public section

/-!
# A smooth representative for monodromy

Local translations in submersion charts can be summed by composition,
provided all weights use the original source point. A parametric inverse
argument on a compact manifold upgrades the short translations to
diffeomorphisms. Iteration through one period, followed by restriction,
gives a smooth representative. The intertwining homotopy is explicit.

The last application still assumes a four-dimensional obstruction.
Chen Yanxi (@yxchen-leo) and OpenAI Codex (gpt-6.3-astra).
-/

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory
noncomputable section
namespace PhaseObstruction
namespace SmoothSection

/-! ## Local translations in the model space -/

section
universe u
variable {d : ℕ}

theorem split_shift {F : Coord (d+1) → ℝ} {a : Coord (d+1)}
    (h : ∀ᶠ z in 𝓝 a, ContDiffAt ℝ ∞ F z) (hv : ∃ v, fderiv ℝ F a v = 1) :
    ∃ G : ℝ × Coord (d+1) → Coord (d+1),
      (∀ᶠ z in 𝓝 a, G (0,z) = z) ∧
      (∀ᶠ y in 𝓝 ((0 : ℝ),a), ContDiffAt ℝ ∞ G y ∧ F (G y) = y.1 + F y.2) := by
  obtain ⟨K,L,e⟩ := split_scalar _ hv
  let P := fun z => (F z,K z)
  have c := h.self_of_nhds.of_le (show 1 ≤ ∞ by simp)
  have D : HasFDerivAt P L.toContinuousLinearMap a := by
    rw [← e]
    exact (c.differentiableAt one_ne_zero).hasFDerivAt.prodMk K.hasFDerivAt
  have H : ContDiffAt ℝ 1 P a := c.prodMk K.contDiff.contDiffAt
  let U := ContDiffAt.toOpenPartialHomeomorph P H D one_ne_zero
  have A : a ∈ U.source := H.mem_toOpenPartialHomeomorph_source D one_ne_zero
  let i : ℝ × Coord (d+1) → ℝ × Coord d := fun y => (y.1 + F y.2,K y.2)
  have B (x) : i (0,x) = U x := by change ((0:ℝ)+F x,K x) = (F x,K x); rw [zero_add]
  have C : ∀ᶠ y in 𝓝 ((0:ℝ),a), ContDiffAt ℝ ∞ i y := by
    filter_upwards [continuousAt_snd.eventually h] with y hy
    exact (contDiffAt_fst.add (hy.comp y contDiffAt_snd)).prodMk (K.contDiff.contDiffAt.comp y contDiffAt_snd)
  have T : Tendsto i (𝓝 ((0:ℝ),a)) (𝓝 (U a)) := by rw [← B]; exact C.self_of_nhds.continuousAt
  refine ⟨U.symm ∘ i,?_,?_⟩
  · filter_upwards [U.open_source.mem_nhds A] with z hz
    exact (congrArg U.symm (B z)).trans (U.left_inv hz)
  have V : ∀ᶠ z in 𝓝 a, ContDiffAt ℝ ∞ U z := h.mono fun _ hz => hz.prodMk K.contDiff.contDiffAt
  filter_upwards [T.eventually (U.open_target.mem_nhds (U.map_source A)),C,
    T.eventually (smooth_inverse U A V D)] with y hy hc hd
  exact ⟨hd.comp _ hc,congrArg Prod.fst (U.right_inv hy)⟩

end

/-! ## Lift a short interval in a submersion chart -/

section
universe u
variable {d : ℕ}
variable {W : Type u} [MetricSpace W] [ChartedSpace (Coord (d+1)) W]
  [IsManifold (𝓡 (d+1)) ∞ W]

theorem SmoothPhase.local_translation {B : CircleMotion W} (h : SmoothPhase (d+1) B) (z : W) :
    ∃ R : ℝ × W → W, (∀ᶠ x in 𝓝 z, R (0,x) = x) ∧
      (∀ᶠ y in 𝓝 ((0:ℝ),z), ContMDiffAt ((𝓘(ℝ,ℝ)).prod (𝓡 (d+1))) (𝓡 (d+1)) ∞ R y ∧
        B.phase (R y) = (y.1 : Circle200) + B.phase y.2) := by
  let γ := fun t => B.act t z
  have H : ContMDiff 𝓘(ℝ,ℝ) (𝓡 (d+1)) 1 γ := h.2.comp (contMDiff_id.prodMk contMDiff_const)
  have A : HasDerivAt (turn B.phase z ∘ γ) 1 0 := by
    apply (hasDerivAt_id' (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) (by norm_num : (0:ℝ)<80)] with t ht
    have a : |t| < 80 := by simpa [Metric.mem_ball] using ht
    change liftShort (B.phase (B.act t z) - B.phase z) = t
    rw [B.move,add_sub_cancel_right,liftShort_coe a.le]
  let e := extChartAt (𝓡 (d+1)) z
  have E := (near_chart (n := d+1) z).1
  have D := (near_chart (n := d+1) z).2
  have L : e.symm (e z) = z := extChartAt_to_inv z
  have T : Tendsto e.symm (𝓝 (e z)) (𝓝 z) := by
    have c : ContinuousAt e.symm (e z) := D.self_of_nhds.1.continuousAt
    simpa only [ContinuousAt,L] using c
  let f := turn B.phase z
  have hf := turn_near B.cont h.1 z
  have C : ∀ᶠ u in 𝓝 (e z), ContDiffAt ℝ ∞ (f ∘ e.symm) u := by
    filter_upwards [T.eventually hf,D] with y a b
    exact (a.comp y b.1).contDiffAt
  obtain ⟨G,G0,hG⟩ := split_shift C (transverse_coordinate (hf.self_of_nhds.of_le (by simp))
    γ (H 0) (by simp [γ,B.act.map_zero]) A)
  let j : ℝ × W → ℝ × Coord (d+1) := fun y => (y.1,e y.2)
  have J : ∀ᶠ y in 𝓝 ((0:ℝ),z),
      ContMDiffAt ((𝓘(ℝ,ℝ)).prod (𝓡 (d+1))) (𝓘(ℝ,ℝ × Coord (d+1))) ∞ j y := by
    filter_upwards [continuousAt_snd.eventually E] with y hy
    exact contMDiffAt_fst.prodMk_space (hy.1.comp y contMDiffAt_snd)
  have K : Tendsto j (𝓝 ((0:ℝ),z)) (𝓝 ((0:ℝ),e z)) := J.self_of_nhds.continuousAt
  have Q : Tendsto G (𝓝 ((0:ℝ),e z)) (𝓝 (e z)) := by
    simpa only [ContinuousAt,G0.self_of_nhds] using hG.self_of_nhds.1.continuousAt
  refine ⟨e.symm ∘ G ∘ j,?_,?_⟩
  · filter_upwards [E,E.self_of_nhds.1.continuousAt.eventually G0] with x hx hx'
    exact (congrArg e.symm hx').trans hx.2
  filter_upwards [J,K.eventually hG,(Q.comp K).eventually D,
    continuousAt_snd.eventually E] with y hy g k ey
  refine ⟨k.1.comp y (g.1.contMDiffAt.comp y hy),?_⟩
  have eq : f (e.symm (G (j y))) = y.1 + f y.2 := by
    have b : (f ∘ e.symm) (e y.2) = f y.2 := congrArg f ey.2
    exact g.2.trans (congrArg (y.1 + ·) b)
  have v := congrArg (fun t : ℝ => (t : Circle200)) eq
  change B.phase (e.symm (G (j y))) = _
  simp only [f,turn,coe_liftShort,AddCircle.coe_add] at v
  rw [← add_sub_assoc] at v
  exact sub_left_injective v

end

/-! ## Extend by the identity at zero time -/

section
universe u
variable {n : ℕ}
variable {W : Type u} [TopologicalSpace W] [ChartedSpace (Coord n) W]
  [IsManifold (𝓡 n) ∞ W]

/-- A translation with variable speed at the original point. -/
def Translates (n : ℕ) {W : Type*} [TopologicalSpace W] [ChartedSpace (Coord n) W]
    (p : W → Circle200) (w : W → ℝ) (R : ℝ × W → W) (z : W) : Prop :=
  ∀ᶠ y in 𝓝 ((0:ℝ),z), ContMDiffAt ((𝓘(ℝ,ℝ)).prod (𝓡 n)) (𝓡 n) ∞ R y ∧
    p (R y) = ((y.1 * w y.2 : ℝ) : Circle200) + p y.2

omit [IsManifold (𝓡 n) ∞ W] in
theorem extend_translation (p : W → Circle200) (R : ℝ × W → W) (z : W)
    (h0 : ∀ᶠ x in 𝓝 z, R (0,x) = x) (hr : Translates n p (fun _ => 1) R z) :
    ∃ S : ℝ × W → W, (∀ x, S (0,x) = x) ∧ ∀ᶠ y in 𝓝 z, Translates n p (fun _ => 1) S y := by
  classical
  let S : ℝ × W → W := fun y => if y.1 = 0 then y.2 else R y
  have E : S =ᶠ[𝓝 ((0:ℝ),z)] R := by
    filter_upwards [continuousAt_snd.eventually h0] with ⟨t,x⟩ hx
    change (if t = 0 then x else R (t,x)) = R (t,x)
    split_ifs with h
    · rw [h]; exact hx.symm
    rfl
  have K : Translates n p (fun _ => 1) S z := by
    filter_upwards [hr,E.eventuallyEq_nhds] with y hy ey
    exact ⟨hy.1.congr_of_eventuallyEq ey,by rw [ey.eq_of_nhds]; exact hy.2⟩
  have H : ContinuousAt (fun x : W => ((0:ℝ),x)) z := continuousAt_const.prodMk continuousAt_id
  exact ⟨S,fun x => by simp [S],H.eventually (Filter.Eventually.eventually_nhds K)⟩

end

/-! ## Composition with frozen weights -/

section
universe u
variable {n : ℕ}
variable {W : Type u} [TopologicalSpace W] [ChartedSpace (Coord n) W]

theorem insert_translation {w v : W → ℝ} {p : W → Circle200} {R S : ℝ × W → W}
    (hw : ContMDiff (𝓡 n) 𝓘(ℝ,ℝ) ∞ w)
    (hS : ∀ x, S (0,x) = x) (hs : ∀ x ∈ tsupport w, Translates n p (fun _ => 1) S x)
    (hR : ∀ x, R (0,x) = x) (hr : ∀ x, Translates n p v R x) :
    ∃ T : ℝ × W → W, (∀ x, T (0,x) = x) ∧
      (∀ x, Translates n p (fun u => w u + v u) T x) := by
  let j : ℝ × W → ℝ × W := fun y => (y.1 * w y.2,R y)
  have L (x : W) : j (0,x) = ((0:ℝ),x) := by simp [j,hR]
  refine ⟨S ∘ j,fun x => (congrArg S (L x)).trans (hS x),fun x => ?_⟩
  by_cases hx : x ∈ tsupport w
  · have J : ∀ᶠ y in 𝓝 ((0:ℝ),x),
        ContMDiffAt ((𝓘(ℝ,ℝ)).prod (𝓡 n)) ((𝓘(ℝ,ℝ)).prod (𝓡 n)) ∞ j y := by
      filter_upwards [hr x] with y hy
      exact (contMDiffAt_fst.mul ((hw y.2).comp y contMDiffAt_snd)).prodMk hy.1
    have Q : Tendsto j (𝓝 ((0:ℝ),x)) (𝓝 ((0:ℝ),x)) := by
      simpa only [ContinuousAt,L] using J.self_of_nhds.continuousAt
    filter_upwards [hr x,J,Q.eventually (hs x hx)] with y r e s
    refine ⟨s.1.comp y e,?_⟩
    change p (S (j y)) = _
    rw [s.2,mul_one,mul_add,AddCircle.coe_add,add_assoc]
    exact congrArg ((↑(y.1*w y.2) : Circle200) + ·) r.2
  have Z : ∀ᶠ y in 𝓝 ((0:ℝ),x), w y.2 = 0 :=
    continuousAt_snd.eventually (notMem_tsupport_iff_eventuallyEq.mp hx)
  have E : S ∘ j =ᶠ[𝓝 ((0:ℝ),x)] R := by
    filter_upwards [Z] with y hy
    simp [j,hy,hS]
  filter_upwards [Z,hr x,E.eventuallyEq_nhds] with y hy r ey
  refine ⟨r.1.congr_of_eventuallyEq ey,?_⟩
  rw [ey.eq_of_nhds,hy,zero_add]
  exact r.2

end

/-! ## Global translations as germs near the zero section -/

section
universe u
variable {d : ℕ}
variable {W : Type u} [MetricSpace W] [ChartedSpace (Coord (d+1)) W]
  [IsManifold (𝓡 (d+1)) ∞ W]
variable [CompactSpace W]

/-- The weights are always evaluated on the starting point. The intermediate
points need only stay in the translation charts for small parameters. -/
theorem SmoothPhase.translation {B : CircleMotion W} (h : SmoothPhase (d+1) B) :
    ∃ R : ℝ × W → W, (∀ x, R (0,x) = x) ∧
      ∀ x, Translates (d+1) B.phase (fun _ => 1) R x := by
  classical
  have step (x : W) : ∃ R : ℝ × W → W, (∀ y, R (0,y) = y) ∧
      ∀ᶠ y in 𝓝 x, Translates (d+1) B.phase (fun _ => 1) R y := by
    obtain ⟨R,hR,hr⟩ := h.local_translation x
    apply extend_translation _ _ x hR
    simpa only [Translates,mul_one] using hr
  choose R hR hr using step
  let U (x : W) := interior {y | Translates (d+1) B.phase (fun _ => 1) (R x) y}
  obtain ⟨S,w,hw,H,I⟩ := partition (n := d+1) U (fun _ => isOpen_interior)
    (fun x => mem_interior_iff_mem_nhds.mpr (hr x))
  have A (s : Finset ↥S) : ∃ T : ℝ × W → W, (∀ y, T (0,y) = y) ∧
      ∀ y, Translates (d+1) B.phase (fun u => ∑ i ∈ s, w i u) T y := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨Prod.snd,fun _ => rfl,fun y => ?_⟩
      filter_upwards with t
      exact ⟨contMDiffAt_snd,by simp⟩
    | @insert i s hi ih =>
      obtain ⟨T,z,t⟩ := ih
      simpa only [Finset.sum_insert hi] using
        insert_translation (hw i) (hR i.val) (p := B.phase)
          (fun _ e => by have b := interior_subset (I i e); exact b) z t
  simpa only [H] using A Finset.univ

end

/-! ## From small times to a full turn -/

section
universe u
variable {d : ℕ}
variable {W : Type u} [MetricSpace W] [ChartedSpace (Coord (d+1)) W]
  [IsManifold (𝓡 (d+1)) ∞ W]
variable [CompactSpace W]

theorem SmoothPhase.short_path {B : CircleMotion W} (h : SmoothPhase (d+1) B) :
    ∃ N : ℕ, ∃ a : ℝ → ℝ, ∃ H : ℝ × W → W, ∃ e : W ≃ₘ^∞⟮𝓡 (d+1),𝓡 (d+1)⟯ W,
      Continuous a ∧ a 0 = 0 ∧ N * a 1 = 200 ∧ Continuous H ∧
      (∀ x, H (0,x) = x) ∧ (∀ x, H (1,x) = e x) ∧
      (∀ y, B.phase (H y) = (a y.1 : Circle200) + B.phase y.2) := by
  obtain ⟨R,hR,r⟩ := h.translation
  have C := family_diffeomorph R hR (fun x => (r x).mono fun _ hy => hy.1)
  have S := uniformize (fun x => show ∀ᶠ y in 𝓝 ((0:ℝ),x),
      ContinuousAt R y ∧ B.phase (R y) = (y.1 : Circle200) + B.phase y.2 from
    (r x).mono fun _ hy => ⟨hy.1.continuousAt,by simpa only [mul_one] using hy.2⟩)
  obtain ⟨δ,hδ,I⟩ := Metric.eventually_nhds_iff.mp (C.and S)
  obtain ⟨N,hN,hn⟩ := (eventually_gt_atTop (0:ℕ) |>.and
    ((tendsto_const_div_atTop_nhds_zero_nat (200:ℝ)).eventually (gt_mem_nhds hδ))).exists
  let t := 200 / (N:ℝ)
  have ht : 0 < t := by unfold t; positivity
  have hlt : t < δ := hn
  let a : ℝ → ℝ := fun u => min t (max 0 (u*t))
  have A : Continuous a := continuous_const.min (continuous_const.max (continuous_id.mul continuous_const))
  have a0 : a 0 = 0 := by simp [a,ht.le]
  have a1 : a 1 = t := by simp [a,ht.le]
  have U (u : ℝ) : dist (a u) 0 < δ := by
    have k : 0 ≤ a u := le_min ht.le (le_max_left _ _)
    rw [Real.dist_eq,sub_zero,abs_of_nonneg k]
    exact (min_le_left _ _).trans_lt hlt
  obtain ⟨e,E⟩ := (I (U 1)).1
  let j := fun y : ℝ × W => (a y.1,y.2)
  have J : Continuous j := (A.comp continuous_fst).prodMk continuous_snd
  refine ⟨N,a,R ∘ j,e,A,a0,?_,?_,?_,fun x => (E x).symm,fun y => ((I (U y.1)).2 y.2).2⟩
  · rw [a1]
    exact mul_div_cancel₀ _ (by positivity : (N:ℝ) ≠ 0)
  · exact continuous_iff_continuousAt.mpr fun y =>
      (show ContinuousAt R (j y) from ((I (U y.1)).2 y.2).1).comp J.continuousAt
  intro x
  change R (a 0,x) = x
  rw [a0,hR]

theorem SmoothPhase.full_path {B : CircleMotion W} (h : SmoothPhase (d+1) B) :
    ∃ a : ℝ → ℝ, ∃ H : ℝ × W → W, ∃ e : W ≃ₘ^∞⟮𝓡 (d+1),𝓡 (d+1)⟯ W,
      Continuous a ∧ a 0 = 0 ∧ a 1 = 200 ∧ Continuous H ∧
      (∀ x, H (0,x) = x) ∧ (∀ x, H (1,x) = e x) ∧
      (∀ y, B.phase (H y) = (a y.1 : Circle200) + B.phase y.2) := by
  obtain ⟨N,a,H,e,c,a0,a1,C,h0,h1,P⟩ := h.short_path
  have A (k : ℕ) : ∃ R : ℝ × W → W, ∃ f : W ≃ₘ^∞⟮𝓡 (d+1),𝓡 (d+1)⟯ W,
      Continuous R ∧ (∀ x, R (0,x) = x) ∧ (∀ x, R (1,x) = f x) ∧
      (∀ y, B.phase (R y) = ((k * a y.1 : ℝ) : Circle200) + B.phase y.2) := by
    induction k with
    | zero =>
      exact ⟨Prod.snd,Diffeomorph.refl _ _ _,continuous_snd,fun _ => rfl,fun _ => rfl,fun _ => by simp⟩
    | succ k ih =>
      obtain ⟨R,f,r,r0,r1,V⟩ := ih
      refine ⟨fun y => H (y.1,R y),f.trans e,C.comp (continuous_fst.prodMk r),?_,?_,?_⟩
      · intro x; simp only [r0,h0]
      · intro x; simp only [r1,h1]; rfl
      intro y
      simp only [P,V,← add_assoc,← AddCircle.coe_add]
      rw [Nat.cast_succ,add_mul,one_mul,add_comm (a y.1)]
  obtain ⟨R,f,r,r0,r1,V⟩ := A N
  exact ⟨fun x => N * a x,R,f,continuous_const.mul c,by simp [a0],a1,r,r0,r1,V⟩

end

/-! ## Restriction to the section -/

section
universe u
variable {d : ℕ}
variable {W : Type u} [TopologicalSpace W] [ChartedSpace (Coord (d+1)) W]
variable {S : Set W}

theorem SmoothChart.restrict_map [ChartedSpace (Coord d) (↥S)]
    (good : ∀ e ∈ atlas (Coord d) (↥S), SmoothChart d e)
    {f : ↥S → ↥S} (hc : Continuous f) (g : W → W)
    (hg : ContMDiff (𝓡 (d+1)) (𝓡 (d+1)) ∞ g) (h : ∀ z, (f z).val = g z.val) :
    ContMDiff (𝓡 d) (𝓡 d) ∞ f := by
  intro x
  apply contMDiffAt_iff.mpr
  refine ⟨hc.continuousAt,?_⟩
  let e := chartAt (Coord d) x
  let b := chartAt (Coord d) (f x)
  obtain ⟨_,_,_,I⟩ := good e (chart_mem_atlas _ _)
  obtain ⟨p,hp,P,_⟩ := good b (chart_mem_atlas _ _)
  have hx : x ∈ e.source := mem_chart_source _ _
  have hy : f x ∈ b.source := mem_chart_source _ _
  have J := I (e x) (e.map_source hx)
  have G := (hg _).comp (e x) J
  have E : (g ∘ (Subtype.val ∘ e.symm)) (e x) = (f x).val := by
    simp only [Function.comp_apply,e.left_inv hx,h]
  have D := ((P _ hy).comp_of_eq G E).contDiffAt
  have V : ContDiffAt ℝ ∞ (fun t => b (f (e.symm t))) (e x) := by
    simpa only [hp,h,Function.comp_def] using D
  exact V.contDiffWithinAt

/-- The monodromy class contains a genuine smooth diffeomorphism. -/
def SmoothDiffeo (d : ℕ) {Y : Type*} [TopologicalSpace Y] (s : Y ≃ₜ Y) : Prop :=
  ∃ (_ : ChartedSpace (Coord d) Y), IsManifold (𝓡 d) ∞ Y ∧
    ContMDiff (𝓡 d) (𝓡 d) ∞ s ∧ ContMDiff (𝓡 d) (𝓡 d) ∞ s.symm

end

/-! ## Restriction preserves smooth invertibility -/

section
universe u
variable {d : ℕ}
variable {W : Type u} [MetricSpace W] [ChartedSpace (Coord (d+1)) W]
  [IsManifold (𝓡 (d+1)) ∞ W]

theorem SmoothPhase.restrict {B : CircleMotion W} (h : SmoothPhase (d+1) B)
    (e : W ≃ₘ^∞⟮𝓡 (d+1),𝓡 (d+1)⟯ W) (he : ∀ w, B.phase (e w) = B.phase w) :
    ∃ s : B.Fiber ≃ₜ B.Fiber, SmoothDiffeo d s ∧ ∀ z, (s z).val = e z.val := by
  let s : B.Fiber ≃ₜ B.Fiber := e.toHomeomorph.subtype (fun w => iff_of_eq (congrArg (· = 0) (he w).symm))
  obtain ⟨a,i,H⟩ := smooth_atlas h.level
  refine ⟨s,⟨a,i,?_,?_⟩,fun _ => rfl⟩
  · exact SmoothChart.restrict_map H s.continuous e e.contMDiff (fun _ => rfl)
  exact SmoothChart.restrict_map H s.symm.continuous e.symm e.symm.contMDiff (fun _ => rfl)

end

/-! ## The smooth representative -/

section
universe u
variable {d : ℕ}
variable {W : Type u} [MetricSpace W] [ChartedSpace (Coord (d+1)) W]
  [IsManifold (𝓡 (d+1)) ∞ W]
variable [CompactSpace W]

/-- Slide the initial endpoint of any intertwining homotopy along the lift
of one full turn. Neither differentiability of that homotopy nor an
approximation theorem for self-diffeomorphisms is needed. -/
theorem SmoothPhase.representative {B : CircleMotion W} (h : SmoothPhase (d+1) B) :
    ∃ s : B.Fiber ≃ₜ B.Fiber, SmoothDiffeo d s ∧
      ∀ {X : Type u} [TopologicalSpace X] {r : X → X},
      CircleMotion.Related r B.monodromy → CircleMotion.Related r s := by
  obtain ⟨a,H,e,c,a0,a1,C,h0,h1,P⟩ := h.full_path
  have L (w : W) : B.phase (e w) = B.phase w := by
    simpa only [h1,a1,AddCircle.coe_period,zero_add] using P (1,w)
  obtain ⟨s,i,m⟩ := h.restrict e L
  refine ⟨s,i,?_⟩
  rintro X _ r ⟨f,g,hf,hg,V,Z,⟨K,k,k0,k1⟩⟩
  let u := fun z : ℝ × X => 1 - z.1
  let x := fun z => B.act (-200) (K z).val
  let y := fun z => H (u z,x z)
  let b := fun z => 200 - a (u z)
  have A : Continuous u := continuous_const.sub continuous_fst
  have D : Continuous x := B.act.continuous continuous_const (continuous_subtype_val.comp k)
  have E : Continuous y := C.comp (A.prodMk D)
  have U : Continuous b := continuous_const.sub (c.comp A)
  have T (z : ℝ × X) : B.phase (B.act (b z) (y z)) = 0 := by
    have q : B.phase (x z) = 0 := by
      rw [show x z = B.act (-200) (K z).val from rfl,B.move,AddCircle.coe_neg,
        AddCircle.coe_period,(K z).property,neg_zero,zero_add]
    simp only [B.move,b,y,P,q,add_zero,AddCircle.coe_sub,AddCircle.coe_period,sub_add_cancel]
  refine ⟨f,g,hf,hg,V,Z,fun z => ⟨_,T z⟩,(B.act.continuous U E).subtype_mk T,?_,?_⟩
  · intro z
    apply Subtype.ext
    simp [m,b,u,a1,y,x,k0,CircleMotion.monodromy,h1,← B.act.map_add,B.act.map_zero]
  intro z
  apply Subtype.ext
  simp [b,u,a0,y,x,k1,h0,← B.act.map_add,B.act.map_zero]

end

/-! ## Application to uniform separation -/

section
universe u
variable {M : Type u} [MetricSpace M] [CompactSpace M] {d : ℕ}
  [ChartedSpace (Coord (d+1)) M] [IsManifold (𝓡 (d+1)) ∞ M]

/-- An obstruction restricted to smooth representatives. -/
def SmoothExclusion (d : ℕ) {X : Type u} [TopologicalSpace X] (τ : X → X) : Prop :=
  ∀ (Y : Type u) [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [SecondCountableTopology Y] (s : Y ≃ₜ Y), SmoothDiffeo d s →
      ¬ CircleMotion.Related τ s

theorem forced_of_smooth (P : CircleMotion M) (o : SmoothExclusion d P.monodromy) (Ψ : Flow ℝ M)
    (hΨ : ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 (d+1))) (𝓡 (d+1)) 1 (fun z : ℝ × M => Ψ z.1 z.2))
    (T : ℝ) : ∃ x, P.phase (Ψ T x) = P.phase x := by
  by_contra! H
  obtain ⟨B,⟨V,hV,h0,h1⟩,hB⟩ := smooth_motion_of_time_map P.cont Ψ hΨ T H
  have cls : IsClosed {x | B.phase x = 0} := isClosed_eq B.cont continuous_const
  let _ : CompactSpace B.Fiber := isCompact_iff_compactSpace.mp cls.isCompact
  obtain ⟨l⟩ := CircleMotion.change_of_homotopy P B V hV h0 h1
  obtain ⟨s,i,H⟩ := hB.representative
  exact o B.Fiber s i (H l.related)

/-- Uniform separation from every time map, even if the comparison
map f has no given isotopy or flow, provided f moves the entire phase. -/
theorem separation_of_smooth (P : CircleMotion M) (o : SmoothExclusion d P.monodromy)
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
  obtain ⟨x,hx⟩ := forced_of_smooth P o Ψ hΨ T
  refine ⟨x,le_of_not_gt fun z => ?_⟩
  have E := Q z
  rw [hx] at E
  exact E.not_ge (H x (mem_univ x))

theorem refutation_of_smooth (P : CircleMotion M) (o : SmoothExclusion d P.monodromy) :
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
  obtain ⟨ε,hε,E⟩ := separation_of_smooth P o f mv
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
