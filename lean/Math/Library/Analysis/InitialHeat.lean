module

public import Math.Library.Analysis.WeakHeat
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.GCongr

@[expose] public section

/-!
# Signed approximate identities and initial spectral limits

Uniform row and column bounds for the absolute value give a Schur
estimate. Approximation of the identity on continuous functions uses
only convergence of the row mass to one and decay of absolute mass
outside every neighborhood, at almost every point. Density in L² then
gives convergence for all mixed tests, without boundedness assumptions
on the Hilbert basis elements.

The final construction uses local transport, concentration and weak
column identities. These inputs and the geometry providing them are
not proved for any particular four-manifold here.

Chen Yanxi (@yxchen-leo) and OpenAI Codex (gpt-6.3-astra).
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
noncomputable section
namespace TraceBalance

/-! ## A weighted Cauchy–Schwarz estimate -/

section
variable {X Z : Type} [MeasurableSpace X] [MeasurableSpace Z]
  {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure Z} [IsFiniteMeasure ν]

omit [IsFiniteMeasure μ] in
theorem norm_square (u : Lp ℝ 2 μ) : ∫ x, u x ^ 2 ∂μ = ‖u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [Real.inner_apply,sq]

omit [IsFiniteMeasure μ] in
theorem test_norm {f : X → ℝ} (h : MemLp f 2 μ) :
    Real.sqrt (∫ x, f x ^ 2 ∂μ) = ‖h.toLp f‖ := by
  have a : ∫ x, f x ^ 2 ∂μ = ‖h.toLp f‖ ^ 2 := by
    rw [← norm_square]
    exact integral_congr_ae (h.coeFn_toLp.symm.mono fun _ p => congrArg (· ^ 2) p)
  rw [a,Real.sqrt_sq (norm_nonneg _)]

omit [IsFiniteMeasure μ] in
theorem integral_product {f g : X → ℝ} (h : MemLp f 2 μ) (k : MemLp g 2 μ) :
    (∫ x, f x * g x ∂μ) ≤
      Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  rw [test_norm h,test_norm k]
  have a : ∫ x, f x * g x ∂μ = ⟪h.toLp f,k.toLp g⟫ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [h.coeFn_toLp,k.coeFn_toLp] with x s t
    rw [Real.inner_apply,s,t]
  rw [a]
  exact le_trans (le_abs_self _) (abs_real_inner_le_norm _ _)

omit [IsFiniteMeasure μ] in
theorem weighted_product {f g k : X → ℝ}
    (mf : Measurable f) (mg : Measurable g) (mk : Measurable k)
    (h : Integrable (fun x => |k x| * f x ^ 2) μ)
    (l : Integrable (fun x => |k x| * g x ^ 2) μ) :
    |∫ x, k x * (f x * g x) ∂μ| ≤
      Real.sqrt (∫ x, |k x| * f x ^ 2 ∂μ) * Real.sqrt (∫ x, |k x| * g x ^ 2 ∂μ) := by
  let W := fun (v : X → ℝ) (x : X) => Real.sqrt |k x| * |v x|
  have e (v : X → ℝ) (x : X) : W v x ^ 2 = |k x| * v x ^ 2 := by
    simp only [W,mul_pow,Real.sq_sqrt (abs_nonneg _),sq_abs]
  have r (v : X → ℝ) (m : Measurable v) (c : Integrable (fun x => |k x| * v x ^ 2) μ) :
      MemLp (W v) 2 μ := by
    apply (memLp_two_iff_integrable_sq (mk.norm.sqrt.mul m.norm).aestronglyMeasurable).mpr
    change Integrable (fun x => W v x ^ 2) μ
    simpa only [e] using c
  have b (x : X) : ‖k x * (f x * g x)‖ = W f x * W g x := by
    rw [Real.norm_eq_abs,abs_mul,abs_mul]
    unfold W
    rw [mul_mul_mul_comm,← sq,Real.sq_sqrt (abs_nonneg _)]
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have a := integral_product (r f mf h) (r g mg l)
  simp only [b]
  simpa only [e] using a

structure Schur (μ : Measure X) (K : X → X → ℝ) (C : ℝ) : Prop where
  pos : 0 ≤ C
  meas : Measurable (Function.uncurry K)
  finite : ∃ D : ℝ, ∀ x y, ‖K x y‖ ≤ D
  rows : ∀ᵐ x ∂μ, ∫ y, |K x y| ∂μ ≤ C
  columns : ∀ᵐ y ∂μ, ∫ x, |K x y| ∂μ ≤ C

def mixed (K : X → X → ℝ) (u v : Lp ℝ 2 μ) :=
  ∫ z : X × X, K z.1 z.2 * (u z.1 * v z.2) ∂μ.prod μ

end

/-! ## Schur bounds and row integrals -/

section
variable {X Z : Type} [MeasurableSpace X] [MeasurableSpace Z]
  {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure Z} [IsFiniteMeasure ν]
variable {K : X → X → ℝ} {C : ℝ} (h : Schur μ K C)

include h
theorem Schur.test (u v : Lp ℝ 2 μ) :
    Integrable (fun z : X × X => K z.1 z.2 * (u z.1 * v z.2)) (μ.prod μ) := by
  obtain ⟨D,b⟩ := h.finite
  have a := (Lp.memLp u).integrable (by simp)
  have l := (Lp.memLp v).integrable (by simp)
  exact (a.mul_prod l).bdd_mul h.meas.aestronglyMeasurable
    (c := D) (ae_of_all _ fun z => b z.1 z.2)

include h
theorem Schur.left (u : Lp ℝ 2 μ) :
    Integrable (fun z : X × X => |K z.1 z.2| * u z.1 ^ 2) (μ.prod μ) ∧
    (∫ z : X × X, |K z.1 z.2| * u z.1 ^ 2 ∂μ.prod μ) ≤ C * ‖u‖ ^ 2 := by
  obtain ⟨D,b⟩ := h.finite
  have f := (Lp.memLp u).integrable_sq
  have a : Integrable (fun z : X × X => |K z.1 z.2| * u z.1 ^ 2) (μ.prod μ) := by
    apply (f.comp_fst μ).bdd_mul (c := D) h.meas.norm.aestronglyMeasurable
    filter_upwards with z
    rw [norm_norm]
    exact b _ _
  refine ⟨a,?_⟩
  rw [integral_prod _ a,← norm_square,← integral_const_mul]
  apply integral_mono_ae a.integral_prod_left (f.const_mul C)
  filter_upwards [h.rows] with x hx
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)

include h
theorem Schur.right (u : Lp ℝ 2 μ) :
    Integrable (fun z : X × X => |K z.1 z.2| * u z.2 ^ 2) (μ.prod μ) ∧
    (∫ z : X × X, |K z.1 z.2| * u z.2 ^ 2 ∂μ.prod μ) ≤ C * ‖u‖ ^ 2 := by
  obtain ⟨D,b⟩ := h.finite
  have f := (Lp.memLp u).integrable_sq
  have a : Integrable (fun z : X × X => |K z.1 z.2| * u z.2 ^ 2) (μ.prod μ) := by
    apply (f.comp_snd μ).bdd_mul (c := D) h.meas.norm.aestronglyMeasurable
    filter_upwards with z
    rw [norm_norm]
    exact b _ _
  refine ⟨a,?_⟩
  rw [integral_prod_symm _ a,← norm_square,← integral_const_mul]
  apply integral_mono_ae a.integral_prod_right (f.const_mul C)
  filter_upwards [h.columns] with x hx
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)

include h
theorem Schur.bound (u v : Lp ℝ 2 μ) : |mixed K u v| ≤ C * ‖u‖ * ‖v‖ := by
  obtain ⟨a,b⟩ := h.left u
  obtain ⟨j,l⟩ := h.right v
  have d : Measurable (fun z : X × X => u z.1) := (Lp.stronglyMeasurable u).measurable.comp (measurable_fst (β := X))
  have e : Measurable (fun z : X × X => v z.2) := (Lp.stronglyMeasurable v).measurable.comp (measurable_snd (α := X))
  refine (weighted_product d e h.meas a j).trans ?_
  refine (mul_le_mul (Real.sqrt_le_sqrt b) (Real.sqrt_le_sqrt l)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_
  rw [Real.sqrt_mul h.pos,Real.sqrt_mul h.pos,Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (norm_nonneg _),mul_mul_mul_comm,← sq,Real.sq_sqrt h.pos,mul_assoc]

include h
theorem Schur.difference (u v w : Lp ℝ 2 μ) :
    mixed K u (v-w) = mixed K u v - mixed K u w := by
  unfold mixed
  rw [← integral_sub (h.test u v) (h.test u w)]
  refine integral_congr_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (Lp.coeFn_sub v w)] with z hz
  simp only [Pi.sub_apply] at hz
  rw [hz,mul_sub,mul_sub]

include h
theorem Schur.row (x : X) : Integrable (K x) μ := by
  obtain ⟨D,b⟩ := h.finite
  have m : Measurable (K x) := h.meas.comp (measurable_prodMk_left (x := x))
  exact (integrable_const D).mono' m.aestronglyMeasurable (ae_of_all _ fun y => b x y)

include h
theorem Schur.row_bound (x : X) {g : X → ℝ} {B : ℝ} (b : ∀ y, |g y| ≤ B) :
    |∫ y, K x y * g y ∂μ| ≤ (∫ y, |K x y| ∂μ) * B := by
  rw [← Real.norm_eq_abs,← integral_mul_const]
  apply norm_integral_le_of_norm_le ((h.row x).abs.mul_const B)
  filter_upwards with y
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left (b y) (abs_nonneg _)

include h
theorem Schur.split_bound (x : X) {g : X → ℝ} {B δ : ℝ} (b : ∀ y, |g y - g x| ≤ B)
    {U : Set X} (m : MeasurableSet U) (near : ∀ y ∈ U, |g y - g x| ≤ δ) (p : 0 ≤ δ) :
    |∫ y, K x y * (g y - g x) ∂μ| ≤
      (∫ y, |K x y| ∂μ) * δ + (∫ y in Uᶜ, |K x y| ∂μ) * B := by
  have c := (h.row x).abs
  have r := c.indicator m.compl
  rw [← integral_indicator m.compl,← integral_mul_const,← integral_mul_const,
    ← integral_add (c.mul_const δ) (r.mul_const B),← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le ((c.mul_const δ).add (r.mul_const B))
  filter_upwards with y
  rw [Real.norm_eq_abs,abs_mul,Pi.add_apply]
  by_cases z : y ∈ U
  · simp only [Set.indicator_of_notMem (show y ∉ Uᶜ from not_not.mpr z),zero_mul,add_zero]
    exact mul_le_mul_of_nonneg_left (near y z) (abs_nonneg _)
  rw [Set.indicator_of_mem (show y ∈ Uᶜ from z)]
  exact le_add_of_nonneg_of_le (mul_nonneg (abs_nonneg _) p)
    (mul_le_mul_of_nonneg_left (b y) (abs_nonneg _))

end

/-! ## Concentration against continuous test functions -/

section
variable {X Z : Type} [MeasurableSpace X] [MeasurableSpace Z]
  {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure Z} [IsFiniteMeasure ν]
variable [TopologicalSpace X] [OpensMeasurableSpace X] [CompactSpace X]
  {K : ℝ → X → X → ℝ} {C : ℝ}

structure Concentrates (μ : Measure X) (K : ℝ → X → X → ℝ) (C : ℝ) : Prop where
  schur : ∀ t ∈ Ioc (0:ℝ) 1, Schur μ (K t) C
  rows : ∀ᵐ x ∂μ, ∀ t ∈ Ioc (0:ℝ) 1, ∫ y, |K t x y| ∂μ ≤ C
  mass : ∀ᵐ x ∂μ, Tendsto (fun t => ∫ y, K t x y ∂μ) (𝓝[>] 0) (𝓝 1)
  tails : ∀ᵐ x ∂μ, ∀ U ∈ 𝓝 x, MeasurableSet U →
    Tendsto (fun t => ∫ y in Uᶜ, |K t x y| ∂μ) (𝓝[>] 0) (𝓝 0)

theorem small_window : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioc (0:ℝ) 1 :=
  Ioc_mem_nhdsGT zero_lt_one

omit [IsFiniteMeasure μ] [OpensMeasurableSpace X] [CompactSpace X] in
theorem Concentrates.positive (h : Concentrates μ K C) : 0 ≤ C :=
  (h.schur 1 ⟨zero_lt_one,le_rfl⟩).pos

theorem Concentrates.difference (h : Concentrates μ K C) (g : ContinuousMap X ℝ) :
    ∀ᵐ x ∂μ, Tendsto (fun t => ∫ y, K t x y * (g y - g x) ∂μ) (𝓝[>] 0) (𝓝 0) := by
  filter_upwards [h.rows,h.tails] with x row tails
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ := ε / 2 / (C+1)
  have q : 0 < C+1 := by linarith [h.positive]
  have p : 0 < δ := by unfold δ; positivity
  have m : C * δ < ε / 2 := by
    have j : (C+1) * δ = ε/2 := mul_div_cancel₀ _ q.ne'
    nlinarith
  let U := g ⁻¹' Metric.ball (g x) δ
  have a : IsOpen U := Metric.isOpen_ball.preimage g.continuous
  have b : U ∈ 𝓝 x := a.mem_nhds (Metric.mem_ball_self p)
  have w := (tails U b a.measurableSet).mul_const (2*‖g‖)
  have z : (0:ℝ) * (2*‖g‖) < ε/2 := by simpa using half_pos hε
  filter_upwards [small_window,w.eventually (eventually_lt_nhds z)] with t ht hw
  rw [Real.dist_eq,sub_zero]
  have hi (y : X) : |g y - g x| ≤ 2 * ‖g‖ := by
    rw [← Real.norm_eq_abs,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (g.norm_coe_le_norm y) (g.norm_coe_le_norm x))
  have hu (y : X) (hy : y ∈ U) : |g y - g x| ≤ δ := by
    rw [← Real.dist_eq]
    exact (Metric.mem_ball.mp hy).le
  refine ((h.schur t ht).split_bound x hi a.measurableSet hu p.le).trans_lt ?_
  have l := (mul_le_mul_of_nonneg_right (row t ht) p.le).trans_lt m
  exact (add_lt_add l hw).trans_eq (add_halves ε)

theorem Concentrates.continuous_test (h : Concentrates μ K C) (g : ContinuousMap X ℝ) :
    ∀ᵐ x ∂μ, Tendsto (fun t => ∫ y, K t x y * g y ∂μ) (𝓝[>] 0) (𝓝 (g x)) := by
  filter_upwards [h.difference g,h.mass] with x a b
  have v := a.add (b.mul_const (g x))
  rw [one_mul,zero_add] at v
  apply v.congr'
  filter_upwards [small_window] with t ht
  have r := (h.schur t ht).row x
  have j : Integrable (fun y => K t x y * g y) μ := by
    apply r.mul_bdd (c := ‖g‖) g.continuous.aestronglyMeasurable
    exact ae_of_all _ fun y => g.norm_coe_le_norm y
  simp only [mul_sub,integral_sub j (r.mul_const (g x)),integral_mul_const,sub_add_cancel]

end

/-! ## Integration of continuous tests -/

section
variable {X Z : Type} [MeasurableSpace X] [MeasurableSpace Z]
  {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure Z} [IsFiniteMeasure ν]
variable [TopologicalSpace X] [BorelSpace X] [CompactSpace X]
  {K : ℝ → X → X → ℝ} {C : ℝ}

theorem Schur.row_integral {P : X → X → ℝ} (h : Schur μ P C)
    (u : Lp ℝ 2 μ) (g : ContinuousMap X ℝ) :
    Integrable (fun x => u x * ∫ y, P x y * g y ∂μ) μ ∧
    mixed P u (ContinuousMap.toLp 2 μ ℝ g) = ∫ x, u x * ∫ y, P x y * g y ∂μ ∂μ := by
  let w := ContinuousMap.toLp 2 μ ℝ g
  have a := h.test u w
  have p (x : X) : (∫ y, P x y * (u x * w y) ∂μ) =
      u x * ∫ y, P x y * g y ∂μ := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    have h' : w =ᵐ[μ] g := ContinuousMap.coeFn_toLp μ g
    filter_upwards [h'] with y hy
    rw [hy]
    ring
  exact ⟨a.integral_prod_left.congr (ae_of_all _ p),
    (integral_prod _ a).trans (integral_congr_ae (ae_of_all _ p))⟩

theorem Concentrates.mixed_continuous (h : Concentrates μ K C)
    (u : Lp ℝ 2 μ) (g : ContinuousMap X ℝ) :
    Tendsto (fun t => mixed (K t) u (ContinuousMap.toLp 2 μ ℝ g)) (𝓝[>] 0)
      (𝓝 ⟪u,ContinuousMap.toLp 2 μ ℝ g⟫) := by
  have a := (Lp.memLp u).integrable (by simp)
  have e : ⟪u,ContinuousMap.toLp 2 μ ℝ g⟫ = ∫ x, u x * g x ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ g] with x hx
    rw [Real.inner_apply,hx]
  rw [e]
  have p : Tendsto (fun t => ∫ x, u x * ∫ y, K t x y * g y ∂μ ∂μ)
      (𝓝[>] 0) (𝓝 (∫ x, u x * g x ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun x => ‖u x‖ * (C * ‖g‖))
    · filter_upwards [small_window] with t ht
      exact ((h.schur t ht).row_integral u g).1.aestronglyMeasurable
    · filter_upwards [small_window] with t ht
      filter_upwards [(h.schur t ht).rows] with x hx
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      rw [Real.norm_eq_abs]
      exact ((h.schur t ht).row_bound x (g := g) (B := ‖g‖)
        (fun y => (Real.norm_eq_abs _).symm.trans_le (g.norm_coe_le_norm y))).trans
        (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
    · exact a.norm.mul_const _
    · filter_upwards [h.continuous_test g] with x hx
      exact hx.const_mul _
  apply p.congr'
  filter_upwards [small_window] with t ht
  exact ((h.schur t ht).row_integral u g).2.symm

end

/-! ## Extension by density -/

section
variable {X Z : Type} [MeasurableSpace X] [MeasurableSpace Z]
  {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure Z} [IsFiniteMeasure ν]
variable [TopologicalSpace X] [BorelSpace X] [CompactSpace X]
  {K : ℝ → X → X → ℝ} {C : ℝ}
variable [T2Space X] [μ.WeaklyRegular]

theorem Concentrates.limit (h : Concentrates μ K C) (u v : Lp ℝ 2 μ) :
    Tendsto (fun t => mixed (K t) u v) (𝓝[>] 0) (𝓝 ⟪u,v⟫) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have q := h.positive
  let M := C * ‖u‖ + ‖u‖ + 1
  have m : 0 < M := by unfold M; positivity
  obtain ⟨g,hg⟩ := (ContinuousMap.toLp_denseRange ℝ μ (p := 2) ℝ (by simp)).exists_dist_lt
    v (show 0 < ε / 2 / M by positivity)
  let w := ContinuousMap.toLp 2 μ ℝ g
  have l : M * ‖v - w‖ < ε/2 := by
    rw [dist_eq_norm] at hg
    rw [mul_comm]
    exact (lt_div_iff₀ m).mp hg
  have d := Metric.tendsto_nhds.mp (h.mixed_continuous u g) (ε/2) (half_pos hε)
  filter_upwards [small_window,d] with t ht hw
  have j := h.schur t ht
  have y := j.bound u (v-w)
  rw [j.difference] at y
  have z := abs_real_inner_le_norm u (v-w)
  rw [inner_sub_right,abs_sub_comm] at z
  rw [Real.dist_eq] at hw ⊢
  refine (abs_sub_le _ (mixed (K t) u w) _).trans_lt ?_
  have eq := abs_sub_le (mixed (K t) u w) ⟪u,w⟫ ⟪u,v⟫
  change |mixed (K t) u w - ⟪u,w⟫| < ε/2 at hw
  unfold M at l
  linarith [norm_nonneg (v-w)]

theorem Concentrates.initial (h : Concentrates μ K C)
    {ι : Type*} (b : HilbertBasis ι ℝ (Lp ℝ 2 μ)) (i : ι) :
    Tendsto (fun t => entry (K t) (b i)) (𝓝[>] 0) (𝓝 1) := by
  have p := h.limit (b i) (b i)
  rw [real_inner_self_eq_norm_sq,b.orthonormal.norm_eq_one,one_pow] at p
  exact p

end

/-! ## Column tests -/

section
variable {X Z : Type} [MeasurableSpace X] [MeasurableSpace Z]
  {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure Z} [IsFiniteMeasure ν]

def WeakColumn (K T : X → X → ℝ) (w : Lp ℝ 2 μ) (c : ℝ) :=
  ∀ᵐ y ∂μ, ∫ x, T x y * w x ∂μ = c * ∫ x, K x y * w x ∂μ

theorem WeakColumn.test {K V R : ℝ → X → X → ℝ} (h : Controlled K) (v : Controlled V)
    (r : Controlled R) {t : ℝ} (p : 0 < t) {T : X → X → ℝ}
    (q : ∀ x y, V t x y = R t x y - T x y)
    {w : Lp ℝ 2 μ} {c : ℝ} (weak : WeakColumn (K t) T w c) :
    entry T w = c * entry (K t) w := by
  have a : Integrable (fun z : X × X => T z.1 z.2 * (w z.1 * w z.2)) (μ.prod μ) := by
    apply ((r.test p w).sub (v.test p w)).congr
    filter_upwards with z
    rw [Pi.sub_apply,q]
    ring
  unfold entry
  rw [integral_prod_symm _ a,integral_prod_symm _ (h.test p w),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [weak] with y hy
  simp only [← mul_assoc,integral_mul_const,hy]

end

/-! ## Combining the three inputs -/

section
variable {X Z : Type} [MeasurableSpace X] [MeasurableSpace Z]
  {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure Z} [IsFiniteMeasure ν]
variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [MeasurableSpace J] [MeasurableSingletonClass J] [Fintype J] {d : ℕ}
variable {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {N m : ℕ}
  (A : KernelAtlas J E X d) (D : J → PairOp E F G)
  (H : ∀ j, LocalHeat (D j) N m) (L : J → F →L[ℝ] ℝ)
variable [TopologicalSpace X] [BorelSpace X] [CompactSpace X] [T2Space X] [μ.WeaklyRegular]

theorem KernelAtlas.from_columns {κ : Type} [Countable κ] {k : ℕ} (c : κ → ℝ)
    (b : HilbertBasis (Fin k ⊕ κ) ℝ (Lp ℝ 2 μ))
    (cut : m + d ≤ N) (face : ∀ j i x, A.L i x = 0 → x ∉ (H j).S)
    {C : ℝ} (start : Concentrates μ (A.packets (fun j => (H j).main (L j) d)) C)
    (weak : ∀ t ∈ Ioc (0:ℝ) 1, ∀ i, WeakColumn
      (A.packets (fun j => (H j).main (L j) d) t) (A.applied D H L t) (b i) (spectrum k c i)) :
    ∃ Q : Parametrix μ k c, Q.K = A.packets (fun j => (H j).main (L j) d) ∧
      Q.R = A.packets (fun j => (H j).residual (L j) d) ∧ Q.b = b := by
  refine A.from_transport D H L c b cut face (start.initial b) ?_
  intro t ht i
  exact (weak t ht i).test (A.packets_controlled _) (A.speed_controlled _)
    (A.packets_controlled _) ht.1 (A.equation D H L ht.1)

end

end TraceBalance
end
