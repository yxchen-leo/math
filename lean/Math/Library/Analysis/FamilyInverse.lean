module

public import Math.Library.Analysis.FlowApproximation

@[expose] public section

/-!
# Smooth families near the identity

The inverse on a manifold is constructed in a chart using the derivative
of a parameter-preserving map. Compactness makes the injectivity and
local inverse estimates uniform in the parameter.

Chen Yanxi (@yxchen-leo) and OpenAI Codex (gpt-6.3-astra).
-/

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory
noncomputable section
namespace PhaseObstruction
namespace SmoothSection

/-! ## A smooth inverse on an open neighborhood -/

/-- The forward map is smooth on a neighborhood. Invertibility of
its derivative persists there after shrinking. -/
theorem smooth_inverse {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (U : OpenPartialHomeomorph E F) {a : E}
    (ha : a ∈ U.source) (h : ∀ᶠ x in 𝓝 a, ContDiffAt ℝ ∞ U x)
    {L : E ≃L[ℝ] F} (e : HasFDerivAt U L.toContinuousLinearMap a) :
    ∀ᶠ y in 𝓝 (U a), ContDiffAt ℝ ∞ U.symm y := by
  have b : Tendsto U.symm (𝓝 (U a)) (𝓝 a) := by
    simpa [ContinuousAt,U.left_inv ha] using U.symm.continuousAt (U.map_source ha)
  have d : Tendsto (fderiv ℝ U) (𝓝 a) (𝓝 (L : E →L[ℝ] F)) :=
    e.fderiv ▸ h.self_of_nhds.continuousAt_fderiv (by simp)
  filter_upwards [U.open_target.mem_nhds (U.map_source ha),b.eventually h,
    (d.comp b).eventually L.nhds] with y hy c k
  obtain ⟨A,w⟩ := k
  apply U.contDiffAt_symm (f₀' := A) hy _ c
  rw [w]
  exact (c.differentiableAt (by simp)).hasFDerivAt

/-! ## Smooth charts near a point -/

section
universe u
variable {n : ℕ}
variable {W : Type u} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin n)) W]
  [IsManifold (𝓡 n) ∞ W]

theorem near_chart (x : W) :
    let e := extChartAt (𝓡 n) x
    (∀ᶠ z in 𝓝 x, ContMDiffAt (𝓡 n) (𝓡 n) ∞ e z ∧ e.symm (e z) = z) ∧
    (∀ᶠ z in 𝓝 (e x), ContMDiffAt (𝓡 n) (𝓡 n) ∞ e.symm z ∧ e (e.symm z) = z) := by
  let e := extChartAt (𝓡 n) x
  constructor
  · have m : ∀ᶠ z in 𝓝 x, z ∈ (chartAt (EuclideanSpace ℝ (Fin n)) x).source := chart_source_mem_nhds _ _
    filter_upwards [eventually_mem_nhds_iff.mpr m,show e.source ∈ 𝓝 x from extChartAt_source_mem_nhds x] with z hz hs
    exact ⟨(contMDiffOn_extChartAt z (mem_of_mem_nhds hz)).contMDiffAt hz,
      e.left_inv hs⟩
  have m : ∀ᶠ z in 𝓝 (e x), z ∈ e.target := extChartAt_target_mem_nhds x
  filter_upwards [eventually_mem_nhds_iff.mpr m] with z hz
  exact ⟨((contMDiffOn_extChartAt_symm x) z (mem_of_mem_nhds hz)).contMDiffAt hz,
    e.right_inv (mem_of_mem_nhds hz)⟩

end

/-! ## Parametric inversion in the model space -/

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem family_derivative (F : ℝ × E → E) (a : E)
    (h0 : ∀ᶠ z in 𝓝 a, F (0,z) = z)
    (hf : DifferentiableAt ℝ F (0,a)) :
    ∃ L : (ℝ × E) ≃L[ℝ] (ℝ × E),
      HasFDerivAt (fun p : ℝ × E => (p.1,F p)) L.toContinuousLinearMap (0,a) := by
  let D := fderiv ℝ F (0,a)
  have H : HasFDerivAt F D (0,a) := hf.hasFDerivAt
  let i := ContinuousLinearMap.inr ℝ ℝ E
  have A : HasFDerivAt (F ∘ i) (ContinuousLinearMap.id ℝ E) a :=
    (hasFDerivAt_id (𝕜 := ℝ) a).congr_of_eventuallyEq h0
  have B : D.comp i = ContinuousLinearMap.id ℝ E := (H.comp a i.hasFDerivAt).unique A
  let L := (ContinuousLinearEquiv.refl ℝ ℝ).skewProd (ContinuousLinearEquiv.refl ℝ E)
    (D.comp (ContinuousLinearMap.inl ℝ ℝ E))
  have J : L.toContinuousLinearMap = (ContinuousLinearMap.fst ℝ ℝ E).prod D := by
    apply ContinuousLinearMap.ext
    rintro ⟨t,x⟩
    apply Prod.ext
    · rfl
    have U : D (0,x) = x := DFunLike.congr_fun B x
    change x + D (t,0) = D (t,x)
    exact (congrArg (· + D (t,0)) U.symm).trans
      ((map_add D (0,x) (t,0)).symm.trans (by simp))
  exact ⟨L,J.symm ▸ hasFDerivAt_fst.prodMk H⟩

theorem model_inverse (F : ℝ × E → E) (a : E)
    (h0 : ∀ᶠ z in 𝓝 a, F (0,z) = z)
    (hf : ∀ᶠ y in 𝓝 ((0:ℝ),a), ContDiffAt ℝ ∞ F y) :
    ∃ G : ℝ × E → E, G (0,a) = a ∧
      (∀ᶠ y in 𝓝 ((0:ℝ),a), ContDiffAt ℝ ∞ G y) ∧
      (∀ᶠ y in 𝓝 ((0:ℝ),a), G (y.1,F y) = y.2) ∧
      (∀ᶠ y in 𝓝 ((0:ℝ),a), F (y.1,G y) = y.2) := by
  let P := fun y : ℝ × E => (y.1,F y)
  have H : ∀ᶠ y in 𝓝 ((0:ℝ),a), ContDiffAt ℝ ∞ P y := hf.mono fun _ h => contDiffAt_fst.prodMk h
  have C := H.self_of_nhds.of_le (show 1 ≤ ∞ by simp)
  obtain ⟨L,D⟩ := family_derivative F a h0 (hf.self_of_nhds.differentiableAt (by simp))
  let U := ContDiffAt.toOpenPartialHomeomorph P C D one_ne_zero
  have A : ((0:ℝ),a) ∈ U.source := C.mem_toOpenPartialHomeomorph_source D one_ne_zero
  have B : U (0,a) = ((0:ℝ),a) := Prod.ext rfl h0.self_of_nhds
  have V : ∀ᶠ y in 𝓝 ((0:ℝ),a), ContDiffAt ℝ ∞ U.symm y := B ▸ smooth_inverse U A H D
  refine ⟨Prod.snd ∘ U.symm,?_,V.mono fun _ hy => hy.snd,?_,?_⟩
  · exact congrArg Prod.snd ((congrArg U.symm B.symm).trans (U.left_inv A))
  · filter_upwards [U.open_source.mem_nhds A] with y hy
    exact congrArg Prod.snd (U.left_inv hy)
  have T : ((0:ℝ),a) ∈ U.target := B ▸ U.map_source A
  filter_upwards [U.open_target.mem_nhds T] with y hy
  have eq : ((U.symm y).1,F (U.symm y)) = y := U.right_inv hy
  change F (y.1,(U.symm y).2) = y.2
  have p := congrArg Prod.fst eq
  change (U.symm y).1 = y.1 at p
  rw [← p]
  have c := congrArg Prod.snd eq
  exact c

end

/-! ## Parametric inversion on a smooth manifold -/

section
universe u
variable {n : ℕ}
variable {W : Type u} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin n)) W]
  [IsManifold (𝓡 n) ∞ W]

theorem local_inverse (F : ℝ × W → W) (x : W)
    (h0 : ∀ z, F (0,z) = z)
    (hf : ∀ᶠ y in 𝓝 ((0:ℝ),x), ContMDiffAt ((𝓘(ℝ,ℝ)).prod (𝓡 n)) (𝓡 n) ∞ F y) :
    ∃ G : ℝ × W → W,
      (∀ᶠ y in 𝓝 ((0:ℝ),x), ContMDiffAt ((𝓘(ℝ,ℝ)).prod (𝓡 n)) (𝓡 n) ∞ G y) ∧
      (∀ᶠ y in 𝓝 ((0:ℝ),x), G (y.1,F y) = y.2) ∧
      (∀ᶠ y in 𝓝 ((0:ℝ),x), F (y.1,G y) = y.2) := by
  let e := extChartAt (𝓡 n) x
  have C := (near_chart (n := n) x).1
  have D := (near_chart (n := n) x).2
  have L : e.symm (e x) = x := extChartAt_to_inv x
  let i : ℝ × W → ℝ × EuclideanSpace ℝ (Fin n) := fun y => (y.1,e y.2)
  let j : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × W := fun y => (y.1,e.symm y.2)
  have I : ∀ᶠ y in 𝓝 ((0:ℝ),x),
      ContMDiffAt ((𝓘(ℝ,ℝ)).prod (𝓡 n)) 𝓘(ℝ,ℝ × EuclideanSpace ℝ (Fin n)) ∞ i y := by
    filter_upwards [continuousAt_snd.eventually C] with y hy
    exact contMDiffAt_fst.prodMk_space (hy.1.comp y contMDiffAt_snd)
  have J : ∀ᶠ y in 𝓝 ((0:ℝ),e x),
      ContMDiffAt 𝓘(ℝ,ℝ × EuclideanSpace ℝ (Fin n)) ((𝓘(ℝ,ℝ)).prod (𝓡 n)) ∞ j y := by
    filter_upwards [continuousAt_snd.eventually D] with y hy
    exact contDiffAt_fst.contMDiffAt.prodMk (hy.1.comp y contDiffAt_snd.contMDiffAt)
  have A : Tendsto i (𝓝 ((0:ℝ),x)) (𝓝 ((0:ℝ),e x)) := I.self_of_nhds.continuousAt
  have B : Tendsto j (𝓝 ((0:ℝ),e x)) (𝓝 ((0:ℝ),x)) := by
    simpa only [ContinuousAt,show j (0,e x) = ((0:ℝ),x) from Prod.ext rfl L]
      using J.self_of_nhds.continuousAt
  have T : Tendsto F (𝓝 ((0:ℝ),x)) (𝓝 x) := by
    simpa only [ContinuousAt,h0] using hf.self_of_nhds.continuousAt
  let f := e ∘ F ∘ j
  have f0 : ∀ᶠ z in 𝓝 (e x), f (0,z) = z := by
    filter_upwards [D] with z hz
    change e (F (0,e.symm z)) = z
    rw [h0]
    exact hz.2
  have K : ∀ᶠ y in 𝓝 ((0:ℝ),e x), ContDiffAt ℝ ∞ f y := by
    filter_upwards [J,B.eventually hf,(T.comp B).eventually C] with y j' h g
    exact (g.1.comp y (h.comp y j')).contDiffAt
  obtain ⟨g,g0,hg,U,V⟩ := model_inverse f (e x) f0 K
  have R : Tendsto g (𝓝 ((0:ℝ),e x)) (𝓝 (e x)) := by
    simpa only [ContinuousAt,g0] using hg.self_of_nhds.continuousAt
  let G := e.symm ∘ g ∘ i
  refine ⟨G,?_,?_,?_⟩
  · filter_upwards [I,A.eventually hg,(R.comp A).eventually D] with y i' d k
    exact k.1.comp y (d.contMDiffAt.comp y i')
  · filter_upwards [A.eventually U,continuousAt_snd.eventually C] with y u c
    have k : j (i y) = y := Prod.ext rfl c.2
    change g (y.1,e (F (j (i y)))) = e y.2 at u
    rw [k] at u
    exact (congrArg e.symm u).trans c.2
  have X : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    have r : ContinuousAt e.symm (e x) := D.self_of_nhds.1.continuousAt
    simpa only [ContinuousAt,L] using r
  have Y : Tendsto (fun y => (y.1,G y)) (𝓝 ((0:ℝ),x)) (𝓝 ((0:ℝ),x)) :=
    continuousAt_fst.prodMk_nhds (X.comp (R.comp A))
  filter_upwards [A.eventually V,continuousAt_snd.eventually C,(T.comp Y).eventually C] with y v c b
  change e (F (y.1,G y)) = e y.2 at v
  exact b.2.symm.trans ((congrArg e.symm v).trans c.2)

end

/-! ## Uniformity over a compact space -/

section
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

theorem uniformize {P : ℝ × X → Prop}
    (h : ∀ z, ∀ᶠ y in 𝓝 ((0:ℝ),z), P y) : ∀ᶠ t in 𝓝 (0:ℝ), ∀ z, P (t,z) := by
  let O := interior {y | P y}
  have c : ({0} : Set ℝ) ×ˢ (univ : Set X) ⊆ O := by
    rintro ⟨t,z⟩ ⟨ht,_⟩
    obtain rfl : t = 0 := ht
    exact mem_interior_iff_mem_nhds.mpr (h z)
  obtain ⟨u,v,hu,_,a,b,d⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ
    isOpen_interior c
  filter_upwards [hu.mem_nhds (a (mem_singleton (0:ℝ)))] with t ht z
  exact (show (t,z) ∈ {y | P y} from interior_subset (d ⟨ht,b (mem_univ z)⟩))

end

/-! ## A family of diffeomorphisms for all small times -/

section
universe u
variable {n : ℕ}
variable {W : Type u} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin n)) W]
  [IsManifold (𝓡 n) ∞ W]
variable [CompactSpace W] [T2Space W]

theorem family_injective (F : ℝ × W → W) (h0 : ∀ z, F (0,z) = z)
    (hf : ∀ x, ∀ᶠ y in 𝓝 ((0:ℝ),x), ContMDiffAt ((𝓘(ℝ,ℝ)).prod (𝓡 n)) (𝓡 n) ∞ F y) :
    ∀ᶠ t in 𝓝 (0:ℝ), Function.Injective (fun x => F (t,x)) := by
  let P (p : ℝ × W × W) := F (p.1,p.2.1) = F (p.1,p.2.2) → p.2.1 = p.2.2
  suffices ∀ᶠ t in 𝓝 (0:ℝ), ∀ z, P (t,z) from
    this.mono fun _ h x y => h (x,y)
  apply uniformize
  rintro ⟨x,y⟩
  let a := ((0:ℝ),x,y)
  have I : Tendsto (fun p : ℝ × W × W => (p.1,p.2.1)) (𝓝 a) (𝓝 ((0:ℝ),x)) :=
    (continuous_fst.prodMk continuous_snd.fst).continuousAt
  have J : Tendsto (fun p : ℝ × W × W => (p.1,p.2.2)) (𝓝 a) (𝓝 ((0:ℝ),y)) :=
    (continuous_fst.prodMk continuous_snd.snd).continuousAt
  by_cases xy : x = y
  · subst y
    obtain ⟨g,_,l,_⟩ := local_inverse F x h0 (hf x)
    filter_upwards [I.eventually l,J.eventually l] with p b c eq
    exact b.symm.trans ((congrArg (fun v => g (p.1,v)) eq).trans c)
  have T (z : W) : Tendsto F (𝓝 ((0:ℝ),z)) (𝓝 z) := by
    simpa only [ContinuousAt,h0] using (hf z).self_of_nhds.continuousAt
  have D : (diagonal W)ᶜ ∈ 𝓝 (x,y) := isClosed_diagonal.isOpen_compl.mem_nhds xy
  filter_upwards [((T x).comp I |>.prodMk_nhds ((T y).comp J)) D] with p hp eq
  exact (hp eq).elim

/-- Uniform local invertibility of a smooth family through the identity. -/
theorem family_diffeomorph (F : ℝ × W → W) (h0 : ∀ z, F (0,z) = z)
    (hf : ∀ x, ∀ᶠ y in 𝓝 ((0:ℝ),x), ContMDiffAt ((𝓘(ℝ,ℝ)).prod (𝓡 n)) (𝓡 n) ∞ F y) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∃ e : W ≃ₘ^∞⟮𝓡 n,𝓡 n⟯ W, ∀ x, e x = F (t,x) := by
  let P (y : ℝ × W) := ∃ G : ℝ × W → W, ContMDiffAt ((𝓘(ℝ,ℝ)).prod (𝓡 n)) (𝓡 n) ∞ G y ∧
    ∀ᶠ z in 𝓝 y, F (z.1,G z) = z.2
  have H : ∀ x, ∀ᶠ y in 𝓝 ((0:ℝ),x), P y := by
    intro x
    obtain ⟨G,A,_,R⟩ := local_inverse F x h0 (hf x)
    filter_upwards [A,R.eventually_nhds] with y hy r
    exact ⟨G,hy,r⟩
  filter_upwards [family_injective F h0 hf,uniformize H,uniformize hf] with t inj S c
  have J : Function.Surjective (fun x => F (t,x)) := by
    intro x
    obtain ⟨G,_,r⟩ := S x
    exact ⟨G (t,x),r.self_of_nhds⟩
  let e := Equiv.ofBijective _ ⟨inj,J⟩
  have A : ContMDiff (𝓡 n) ((𝓘(ℝ,ℝ)).prod (𝓡 n)) ∞ (fun z : W => (t,z)) :=
    contMDiff_const.prodMk contMDiff_id
  have C : ContMDiff (𝓡 n) (𝓡 n) ∞ e := fun x => (c x).comp x (A x)
  have D : ContMDiff (𝓡 n) (𝓡 n) ∞ e.symm := by
    intro x
    obtain ⟨G,B,r⟩ := S x
    apply (B.comp x (A x)).congr_of_eventuallyEq
    filter_upwards [(A x).continuousAt.eventually r] with y hy
    exact e.injective ((e.apply_symm_apply y).trans hy.symm)
  exact ⟨⟨e,C,D⟩,fun _ => rfl⟩

end

end SmoothSection
end PhaseObstruction
end
