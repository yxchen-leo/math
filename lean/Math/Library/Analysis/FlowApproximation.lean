module

public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Dynamics.Flow
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Geometry.Manifold.Algebra.SMul
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
public import Mathlib.Geometry.Manifold.SmoothApprox

@[expose] public section

/-!
# Smooth approximation with control along a flow

A partition of unity reduces the problem to one Euclidean mollification
per chart. Derivatives of the charts are only needed where the cutoff
has support. The flow itself is only assumed to be jointly C¹.

Chen Yanxi (@yxchen-leo) and OpenAI Codex (gpt-6.3-astra).
-/

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory
noncomputable section
namespace PhaseObstruction
namespace SmoothSection

/-! ## Uniform approximation for scalar functions on a vector space -/

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Uniform C¹ approximation by a single mollifier, simultaneously for
the value and the derivative in operator norm. -/
theorem euclidean {f : E → ℝ} (h : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    {ε : ℝ} (p : 0 < ε) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧
      (∀ x, ‖g x - f x‖ ≤ ε) ∧ (∀ x, ‖fderiv ℝ g x - fderiv ℝ f x‖ ≤ ε) := by
  borelize E
  let μ : Measure E := Measure.addHaar
  have u := hc.uniformContinuous_of_continuous h.continuous
  have c := h.continuous_fderiv one_ne_zero
  have v := (hc.fderiv ℝ).uniformContinuous_of_continuous c
  obtain ⟨δ,a,A⟩ := Metric.uniformContinuous_iff.mp u ε p
  obtain ⟨ρ,b,B⟩ := Metric.uniformContinuous_iff.mp v ε p
  let r := min δ ρ
  have t : 0 < r := lt_min a b
  let φ : ContDiffBump (0 : E) := ⟨r/2,r,half_pos t,half_lt_self t⟩
  let L := ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)
  refine ⟨convolution (φ.normed μ) f L μ,?_,?_,?_⟩
  · exact φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed
      h.continuous.locallyIntegrable
  · intro x
    rw [← dist_eq_norm]
    exact φ.dist_normed_convolution_le h.continuous.aestronglyMeasurable fun y hy =>
      (A (lt_of_lt_of_le (Metric.mem_ball.mp hy) (min_le_left δ ρ))).le
  intro x
  rw [(hc.hasFDerivAt_convolution_right L φ.continuous_normed.locallyIntegrable h x).fderiv,
    ← dist_eq_norm]
  exact φ.dist_normed_convolution_le c.aestronglyMeasurable fun y hy =>
    (B (lt_of_lt_of_le (Metric.mem_ball.mp hy) (min_le_right δ ρ))).le

end

/-! ## The derivative along a flow -/

section
universe u
variable {n : ℕ} {M : Type u} [MetricSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
variable {Ψ : Flow ℝ M}
variable (hΨ : ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 n)) (𝓡 n) 1 (fun p : ℝ × M => Ψ p.1 p.2))
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def along (Ψ : Flow ℝ M) (g : M → Y) (x : M) := deriv (fun t => g (Ψ t x)) (0:ℝ)

omit [IsManifold (𝓡 n) ∞ M] in
include hΨ in
theorem along_at {x : M} {e : M → Y}
    (he : ContMDiffAt (𝓡 n) 𝓘(ℝ,Y) 1 e x) :
    HasDerivAt (fun t => e (Ψ t x)) (along Ψ e x) 0 := by
  have h : ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 n) 1 (fun t : ℝ => Ψ t x) 0 :=
    (hΨ.comp (contMDiff_id.prodMk contMDiff_const)) _
  exact ((he.comp_of_eq h (congrFun Ψ.map_zero x)).contDiffAt.differentiableAt one_ne_zero).hasDerivAt

include hΨ in
theorem along_continuousAt {x : M} {e : M → Y}
    (he : ContMDiffAt (𝓡 n) 𝓘(ℝ,Y) 1 e x) :
    ContinuousAt (along Ψ e) x := by
  let f := fun (y : M) (r : ℝ) => e (Ψ r y)
  have a : ContMDiffAt ((𝓡 n).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,Y) 1 (Function.uncurry f) (x,0) :=
    he.comp_of_eq ((hΨ.comp (contMDiff_snd.prodMk contMDiff_fst)) _) (congrFun Ψ.map_zero x)
  have h := ContMDiffAt.mfderiv_apply (J := 𝓡 n) (J' := 𝓡 n)
    (I := 𝓘(ℝ,ℝ)) (I' := 𝓘(ℝ,Y)) (m := 0) (n := 1) (x₀ := x)
    f (fun _ : M => (0:ℝ)) id (fun _ => 1) a contMDiffAt_const contMDiffAt_id contMDiffAt_const (by simp)
  have z : ContinuousAt (fun y : M =>
      (inTangentCoordinates 𝓘(ℝ,ℝ) 𝓘(ℝ,Y) (fun _ : M => (0:ℝ)) (fun z => f z 0)
        (fun z => fderiv ℝ (f z) 0) x y) 1) x := by
    simpa only [mfderiv_eq_fderiv,id_eq] using! h.continuousAt
  have eq := inTangentCoordinates_model_space (I := 𝓘(ℝ,ℝ)) (I' := 𝓘(ℝ,Y))
    (fun _ : M => (0:ℝ)) (fun z => f z 0) (fun z => fderiv ℝ (f z) 0) x
  exact (congrArg (fun L : M → ℝ →L[ℝ] Y => ContinuousAt (fun y => L y 1) x) eq).mp z

end

/-! ## Compactly supported chart representatives -/

section
universe u
variable {n : ℕ} {M : Type u} [MetricSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
variable [CompactSpace M]

theorem chart_extension (c : M) {f : M → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ,ℝ) 1 f)
    (h : tsupport f ⊆ (chartAt (EuclideanSpace ℝ (Fin n)) c).source) :
    ∃ u : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 u ∧ HasCompactSupport u ∧
      ∀ x ∈ (chartAt (EuclideanSpace ℝ (Fin n)) c).source, u (chartAt (EuclideanSpace ℝ (Fin n)) c x) = f x := by
  classical
  let e := chartAt (EuclideanSpace ℝ (Fin n)) c
  let u := e.target.indicator (f ∘ e.symm)
  have k : IsCompact (e '' tsupport f) :=
    (isClosed_tsupport f).isCompact.image_of_continuousOn (e.continuousOn.mono h)
  have d : Function.support u ⊆ e '' tsupport f := by
    intro y hy
    have t : y ∈ e.target := by
      by_contra b
      exact hy (indicator_of_notMem b _)
    refine ⟨e.symm y,subset_tsupport _ ?_,e.right_inv t⟩
    exact fun w => hy ((indicator_of_mem t _).trans w)
  refine ⟨u,?_,HasCompactSupport.of_support_subset_isCompact k d,?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro y
    by_cases r : y ∈ e.target
    · have e1 : ContMDiffAt (𝓡 n) (𝓡 n) ∞ e.symm y :=
        (contMDiffOn_chart_symm y r).contMDiffAt (e.open_target.mem_nhds r)
      apply ((hf _).comp y (e1.of_le (by simp))).contDiffAt.congr_of_eventuallyEq
      exact e.open_target.eventually_mem r |>.mono fun _ hy => indicator_of_mem hy _
    have o : y ∉ e '' tsupport f := fun ⟨x,b,hx⟩ => r (hx ▸ e.map_source (h b))
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [k.isClosed.isOpen_compl.mem_nhds o] with z hz
    exact Function.notMem_support.mp fun w => hz (d w)
  intro x hx
  change u (e x) = _
  rw [show u (e x) = f (e.symm (e x)) from indicator_of_mem (e.map_source hx) _,e.left_inv hx]

end

/-! ## Cutoffs along the flow -/

section
universe u
variable {n : ℕ} {M : Type u} [MetricSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
variable {Ψ : Flow ℝ M}
variable (hΨ : ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 n)) (𝓡 n) 1 (fun p : ℝ × M => Ψ p.1 p.2))

theorem chart_product (c : M) {m : M → ℝ} (hm : ContMDiff (𝓡 n) 𝓘(ℝ,ℝ) ∞ m)
    (h : tsupport m ⊆ (chartAt (EuclideanSpace ℝ (Fin n)) c).source)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContMDiff (𝓡 n) 𝓘(ℝ,ℝ) ∞ (fun x => m x * g (chartAt (EuclideanSpace ℝ (Fin n)) c x)) := by
  intro x
  by_cases b : x ∈ tsupport m
  · have d : ContMDiffAt (𝓡 n) (𝓡 n) ∞ (chartAt (EuclideanSpace ℝ (Fin n)) c) x :=
      (contMDiffOn_chart x (h b)).contMDiffAt ((chartAt (EuclideanSpace ℝ (Fin n)) c).open_source.mem_nhds (h b))
    exact (contDiff_mul (𝕜 := ℝ) (𝔸 := ℝ)).contMDiff.contMDiffAt.comp x
      ((hm x).prodMk_space ((hg.contMDiff _).comp x d))
  apply (contMDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
  filter_upwards [(isClosed_tsupport m).isOpen_compl.mem_nhds b] with y hy
  rw [Function.notMem_support.mp (fun e => hy (subset_tsupport m e)),zero_mul]

omit [IsManifold (𝓡 n) ∞ M] in
include hΨ in
theorem along_product {x : M} {m : M → ℝ} (hm : ContMDiffAt (𝓡 n) 𝓘(ℝ,ℝ) 1 m x)
    {e : M → EuclideanSpace ℝ (Fin n)} (he : ContMDiffAt (𝓡 n) (𝓡 n) 1 e x)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 1 f) :
    along Ψ (fun y => m y * f (e y)) x =
      along Ψ m x * f (e x) + m x * (fderiv ℝ f (e x) (along Ψ e x)) := by
  have d := (hf.differentiable one_ne_zero (e (Ψ 0 x))).hasFDerivAt
  have u := d.comp_hasDerivAt (0:ℝ) (along_at hΨ he)
  have b := (along_at hΨ hm).mul u
  simp only [Ψ.map_zero,id_eq,Function.comp_apply] at b
  exact b.deriv

theorem along_off (Ψ : Flow ℝ M) {x : M} {m : M → ℝ} (h : x ∉ tsupport m)
    (f : M → ℝ) : along Ψ (fun y => m y * f y) x = 0 := by
  have d : Continuous (fun t => Ψ t x) := Ψ.continuous continuous_id continuous_const
  have s : Ψ 0 x ∉ tsupport m := by simpa [Ψ.map_zero] using h
  apply HasDerivAt.deriv
  apply (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq
  filter_upwards [d.continuousAt.eventually ((isClosed_tsupport m).isOpen_compl.mem_nhds s)] with t ht
  rw [Function.notMem_support.mp (fun b => ht (subset_tsupport m b)),zero_mul]

end

/-! ## Controlling the weighted error -/

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem weighted_bound (m w : ℝ) (v : E) {a b δ : ℝ}
    {A B : E →L[ℝ] ℝ} (h : ‖a-b‖ ≤ δ) (d : ‖A-B‖ ≤ δ) :
    ‖m*a - m*b‖ + ‖(w*a + m * A v) - (w*b + m * B v)‖ ≤
      (‖m‖ + ‖w‖ + ‖m‖*‖v‖) * δ := by
  have e : ‖(A-B) v‖ ≤ δ * ‖v‖ := ((A-B).le_of_opNorm_le d v)
  rw [add_sub_add_comm,← mul_sub,← mul_sub,← mul_sub]
  apply (add_le_add le_rfl (norm_add_le _ _)).trans
  rw [norm_mul,norm_mul,norm_mul]
  have b₁ := mul_le_mul_of_nonneg_left h (norm_nonneg m)
  have b₂ := mul_le_mul_of_nonneg_left h (norm_nonneg w)
  have b₃ : ‖m‖ * ‖A v - B v‖ ≤ ‖m‖ * (δ * ‖v‖) := mul_le_mul_of_nonneg_left e (norm_nonneg m)
  linarith only [b₁,b₂,b₃]

end

/-! ## Approximation inside a chart -/

section
universe u
variable {n : ℕ} {M : Type u} [MetricSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
variable {Ψ : Flow ℝ M}
variable (hΨ : ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 n)) (𝓡 n) 1 (fun p : ℝ × M => Ψ p.1 p.2))
variable [CompactSpace M]

def Approx (n : ℕ) [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (Ψ : Flow ℝ M) (f : M → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ g : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ,ℝ) ∞ g ∧
    ∀ x, ‖g x - f x‖ + ‖along Ψ g x - along Ψ f x‖ ≤ ε

include hΨ in
theorem chart_approx (c : M) {m : M → ℝ} (hm : ContMDiff (𝓡 n) 𝓘(ℝ,ℝ) ∞ m)
    (s : tsupport m ⊆ (chartAt (EuclideanSpace ℝ (Fin n)) c).source)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    Approx n Ψ (fun x => m x * f (chartAt (EuclideanSpace ℝ (Fin n)) c x)) := by
  intro ε p
  let e := chartAt (EuclideanSpace ℝ (Fin n)) c
  have a := hm.of_le (show 1 ≤ ∞ by simp)
  have b (x : M) (h : x ∈ tsupport m) : ContMDiffAt (𝓡 n) (𝓡 n) 1 e x :=
    ((show ContMDiffOn (𝓡 n) (𝓡 n) ∞ e e.source from contMDiffOn_chart)
      x (s h)).contMDiffAt (e.open_source.mem_nhds (s h)) |>.of_le (by simp)
  let H := fun x => ‖m x‖ + ‖along Ψ m x‖ + ‖m x‖ * ‖along Ψ e x‖
  have con : ContinuousOn H (tsupport m) := by
    intro x hx
    have t := (hm.continuous.continuousAt (x := x)).norm
    exact ((t.add (along_continuousAt hΨ (a x)).norm).add
      (t.mul (along_continuousAt hΨ (b x hx)).norm)).continuousWithinAt
  obtain ⟨d,u⟩ := (isClosed_tsupport m).isCompact.exists_bound_of_continuousOn con
  let D := max d 1
  have q : 0 < D := lt_max_of_lt_right zero_lt_one
  obtain ⟨g,hg,v,w⟩ := euclidean hf hc (div_pos p q)
  refine ⟨_,chart_product c hm s hg,?_⟩
  intro x
  by_cases r : x ∈ tsupport m
  · rw [along_product hΨ (a x) (b x r) (hg.of_le (show 1 ≤ ∞ by simp)),
      along_product hΨ (a x) (b x r) hf]
    refine (weighted_bound (m x) (along Ψ m x) (along Ψ e x) (v (e x)) (w (e x))).trans ?_
    have l : H x ≤ D := (le_abs_self _).trans ((u x r).trans (le_max_left _ _))
    exact (mul_le_mul_of_nonneg_right l (div_pos p q).le).trans_eq (mul_div_cancel₀ ε q.ne')
  have z : m x = 0 := Function.notMem_support.mp fun t => r (subset_tsupport m t)
  rw [along_off Ψ r (fun y => g (e y)),along_off Ψ r (fun y => f (e y))]
  simp [z,p.le]

end

/-! ## Finite sums -/

section
universe u
variable {n : ℕ} {M : Type u} [MetricSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
variable {Ψ : Flow ℝ M}
variable (hΨ : ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 n)) (𝓡 n) 1 (fun p : ℝ × M => Ψ p.1 p.2))

omit [IsManifold (𝓡 n) ∞ M] in
include hΨ in
theorem along_sum {ι : Type*} [Fintype ι] {f : ι → M → ℝ}
    (h : ∀ i, ContMDiff (𝓡 n) 𝓘(ℝ,ℝ) 1 (f i)) (x : M) :
    along Ψ (fun y => ∑ i, f i y) x = ∑ i, along Ψ (f i) x := by
  exact (HasDerivAt.fun_sum (A := fun i t => f i (Ψ t x))
    (u := Finset.univ) (fun i _ => along_at hΨ (h i x))).deriv

omit [IsManifold (𝓡 n) ∞ M] in
include hΨ in
theorem approx_sum {ι : Type*} [Fintype ι] {f : ι → M → ℝ}
    (h : ∀ i, ContMDiff (𝓡 n) 𝓘(ℝ,ℝ) 1 (f i)) (a : ∀ i, Approx n Ψ (f i)) :
    Approx n Ψ (fun x => ∑ i, f i x) := by
  intro ε p
  let k := (Fintype.card ι : ℝ)
  have l : 0 ≤ k := Nat.cast_nonneg _
  have q : 0 < k+1 := by positivity
  let δ := ε / (k+1)
  have d : 0 < δ := div_pos p q
  choose g hg b using fun i => a i δ d
  refine ⟨_,ContMDiff.sum (f := g) (t := Finset.univ) (fun i _ => hg i),?_⟩
  intro x
  rw [along_sum hΨ (f := g) (fun i => (hg i).of_le (by simp)),along_sum hΨ h,
    ← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  refine (add_le_add (norm_sum_le _ _) (norm_sum_le _ _)).trans ?_
  rw [← Finset.sum_add_distrib]
  apply (Finset.sum_le_sum (fun i _ => b i x)).trans
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (show k ≤ k+1 by linarith) d.le).trans_eq
    (mul_div_cancel₀ ε q.ne')

end

/-! ## Uniform approximation on a compact manifold -/

section
universe u
variable {n : ℕ} {M : Type u} [MetricSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
variable {Ψ : Flow ℝ M}
variable (hΨ : ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 n)) (𝓡 n) 1 (fun p : ℝ × M => Ψ p.1 p.2))
variable [CompactSpace M]

include hΨ in
theorem approx_weighted (c : M) {m : M → ℝ} (hm : ContMDiff (𝓡 n) 𝓘(ℝ,ℝ) ∞ m)
    (s : tsupport m ⊆ (chartAt (EuclideanSpace ℝ (Fin n)) c).source)
    {f : M → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ,ℝ) 1 f) (h : tsupport f ⊆ tsupport m) :
    Approx n Ψ (fun x => m x * f x) := by
  obtain ⟨u,hu,k,d⟩ := chart_extension c hf (h.trans s)
  have e : (fun x => m x * f x) = fun x => m x * u (chartAt (EuclideanSpace ℝ (Fin n)) c x) := by
    funext x
    by_cases b : x ∈ tsupport m
    · rw [d x (s b)]
    rw [Function.notMem_support.mp (fun w => b (subset_tsupport m w)),zero_mul,zero_mul]
  rw [e]
  exact chart_approx hΨ c hm s hu k

theorem partition (U : M → Set M) (o : ∀ x, IsOpen (U x))
    (a : ∀ x, x ∈ U x) : ∃ S : Finset M, ∃ w : ↥S → M → ℝ,
      (∀ i, ContMDiff (𝓡 n) 𝓘(ℝ,ℝ) ∞ (w i)) ∧ (∀ x, ∑ i, w i x = 1) ∧
      ∀ i, tsupport (w i) ⊆ U i.val := by
  classical
  have cov : (univ : Set M) ⊆ ⋃ c, U c := fun x _ => mem_iUnion.mpr ⟨x,a x⟩
  obtain ⟨S,hs⟩ := isCompact_univ.elim_finite_subcover U o cov
  have sub : (univ : Set M) ⊆ ⋃ c : ↥S, U c.val := by
    intro x hx
    obtain ⟨c,hc⟩ := mem_iUnion.mp (hs hx)
    obtain ⟨v,hv⟩ := mem_iUnion.mp hc
    exact mem_iUnion.mpr ⟨⟨c,v⟩,hv⟩
  obtain ⟨w,hw⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡 n) isClosed_univ
    (fun c : ↥S => U c.val) (fun i => o i.val) sub
  refine ⟨S,fun i x => w i x,fun i => (w i).contMDiff,?_,hw⟩
  intro x
  simpa only [finsum_eq_sum_of_fintype] using w.sum_eq_one (mem_univ x)

omit [IsManifold (𝓡 n) ∞ M] [CompactSpace M] in
theorem product_reg {f g : M → ℝ} (h : ContMDiff (𝓡 n) 𝓘(ℝ,ℝ) 1 f)
    (b : ContMDiff (𝓡 n) 𝓘(ℝ,ℝ) 1 g) :
    ContMDiff (𝓡 n) 𝓘(ℝ,ℝ) 1 (fun x => f x * g x) := by
  exact (contDiff_mul (𝕜 := ℝ) (𝔸 := ℝ)).contMDiff.comp (h.prodMk_space b)

include hΨ in
theorem smooth_along {f : M → ℝ} (h : ContMDiff (𝓡 n) 𝓘(ℝ,ℝ) 1 f) : Approx n Ψ f := by
  obtain ⟨S,w,r,t,b⟩ := partition (n := n) (fun x : M => (chartAt (EuclideanSpace ℝ (Fin n)) x).source)
    (fun x => (chartAt (EuclideanSpace ℝ (Fin n)) x).open_source) (fun x => mem_chart_source (EuclideanSpace ℝ (Fin n)) x)
  let d := fun x => ∑ i, w i x * w i x
  have pos (x : M) : d x ≠ 0 := by
    obtain ⟨i,hi,e⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((t x).symm ▸ one_ne_zero : ∑ i, w i x ≠ 0)
    exact (Finset.sum_pos' (fun i _ => mul_self_nonneg (w i x)) ⟨i,hi,mul_self_pos.mpr e⟩).ne'
  have R (i) := (r i).of_le (show 1 ≤ ∞ by simp)
  have c : ContMDiff (𝓡 n) 𝓘(ℝ,ℝ) 1 d :=
    ContMDiff.sum (f := fun i x => w i x * w i x) (t := Finset.univ) (fun i _ => product_reg (R i) (R i))
  have l : ContMDiff (𝓡 n) 𝓘(ℝ,ℝ) 1 (fun x => (d x)⁻¹) := by
    intro x
    exact (contDiffAt_inv ℝ (pos x)).contMDiffAt.comp x (c x)
  let u := fun i x => w i x * (f x * (d x)⁻¹)
  have m (i) : ContMDiff (𝓡 n) 𝓘(ℝ,ℝ) 1 (u i) := product_reg (R i) (product_reg h l)
  have e : f = fun x => ∑ i, w i x * u i x := by
    funext x
    simp only [u,← mul_assoc,← Finset.sum_mul]
    change f x = d x * f x * (d x)⁻¹
    rw [mul_comm (d x),mul_assoc,mul_inv_cancel₀ (pos x),mul_one]
  rw [e]
  exact approx_sum hΨ (f := fun i x => w i x * u i x) (fun i => product_reg (R i) (m i))
    (fun i => approx_weighted hΨ i.val (r i) (b i) (m i) tsupport_mul_subset_left)

end

end SmoothSection
end PhaseObstruction
end
