module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Comparing traces via an approximate fundamental solution

For two operators with paired nonzero spectra, it suffices to compare
the traces of approximate solutions. The errors need a uniform bound
against finite diagonal tests of norm at most one. The proof uses an
integrating factor chosen at the terminal time of each finite test.
An integral decomposition into products gives such bounds and also
identifies the trace with the integral of the actual diagonal.

All estimates hold for countable spectra, with no input on eigenvalue
growth or exact heat kernels. The hypotheses on the approximate kernels
and their bases occur explicitly in Parametrix.
Chen Yanxi (@yxchen-leo) and OpenAI Codex (gpt-6.3-astra).
-/

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace TraceBalance

/-! ## Finite spectral tests -/

section
variable {ι : Type*}

theorem propagate {t : ℝ} {L : ι → ℝ} (hL : ∀ i, 0 ≤ L i)
    {q r : ℝ → ι → ℝ} (z : ∀ i, q 0 i = 0) (p : 0 < t)
    (c : ∀ i, ContinuousOn (fun u => q u i) (Icc 0 t))
    (d : ∀ u ∈ Ioo 0 t, ∀ i,
      HasDerivAt (fun v => q v i) (r u i - L i * q u i) u)
    {C : ℝ} (h : ∀ u ∈ Ioo 0 t, ∀ s : Finset ι, ∀ w : ι → ℝ,
      (∀ i, |w i| ≤ 1) → |∑ i ∈ s, w i * r u i| ≤ C)
    (s : Finset ι) : |∑ i ∈ s, q t i| ≤ C * t := by
  let w := fun u i => Real.exp (L i * (u - t))
  let x := fun u => ∑ i ∈ s, w u i * q u i
  let y := fun u => ∑ i ∈ s, w u i * r u i
  have B : ContinuousOn x (Icc 0 t) := by
    apply continuousOn_finsetSum
    intro i _
    exact ((continuous_const.mul (continuous_id.sub continuous_const)).rexp.continuousOn).mul (c i)
  have D (u : ℝ) (hu : u ∈ Ioo 0 t) : HasDerivAt x (y u) u := by
    apply HasDerivAt.fun_sum
    intro i _
    have k : HasDerivAt (fun v => w v i) (w u i * L i) u := by
      simpa only [w,mul_one] using (((hasDerivAt_id' u).sub_const t).const_mul (L i)).exp
    convert! k.fun_mul (d u hu i) using 1
    ring
  obtain ⟨u,hu,e⟩ := exists_hasDerivAt_eq_slope x y p B D
  have A : |y u| ≤ C := h u hu s (w u) (fun i => by
    rw [show w u i = _ from rfl,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
    exact mul_nonpos_of_nonneg_of_nonpos (hL i) (sub_nonpos.mpr hu.2.le))
  rw [e] at A
  simpa [x,z,w,abs_div,abs_of_pos p,div_le_iff₀ p] using A

end

/-! ## Rank-one decomposition -/

section
variable {ι X E : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem test_rank_one (b : HilbertBasis ι ℝ E) (x y : E)
    (s : Finset ι) (w : ι → ℝ) (hw : ∀ i, |w i| ≤ 1) :
    |∑ i ∈ s, w i * (⟪x,b i⟫ * ⟪b i,y⟫)| ≤ ‖x‖ * ‖y‖ := by
  have B (z : E) : Real.sqrt (∑ i ∈ s, ‖⟪b i,z⟫‖ ^ 2) ≤ ‖z‖ :=
    (Real.sqrt_le_sqrt (b.orthonormal.sum_inner_products_le z)).trans_eq (Real.sqrt_sq (norm_nonneg _))
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_
    ((Real.sum_mul_le_sqrt_mul_sqrt s (fun i => ‖⟪b i,x⟫‖) (fun i => ‖⟪b i,y⟫‖)).trans
      (mul_le_mul (B x) (B y) (Real.sqrt_nonneg _) (norm_nonneg _))))
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul,abs_mul,real_inner_comm (b i) x,Real.norm_eq_abs,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (by positivity) (hw i)

/-- A mixture of real rank-one operators, with no assumption on its
spectral decomposition. -/
structure IntegralFamily (μ : Measure X) (E : Type*) [NormedAddCommGroup E] where
  u : X → E
  v : X → E
  left : AEStronglyMeasurable u μ
  right : AEStronglyMeasurable v μ
  bound : Integrable (fun x => ‖u x‖ * ‖v x‖) μ

end

/-! ## Integral trace identity -/

section
variable {ι X E : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (K : IntegralFamily μ E) (b : HilbertBasis ι ℝ E)

def IntegralFamily.cost := ∫ x, ‖K.u x‖ * ‖K.v x‖ ∂μ

def IntegralFamily.value := ∫ x, ⟪K.u x,K.v x⟫ ∂μ

def IntegralFamily.element (i : ι) := ∫ x, ⟪K.u x,b i⟫ * ⟪b i,K.v x⟫ ∂μ

theorem IntegralFamily.weighted (i : ι) :
    Integrable (fun x => ⟪K.u x,b i⟫ * ⟪b i,K.v x⟫) μ := by
  refine K.bound.mono' ((K.left.inner aestronglyMeasurable_const).mul
    (aestronglyMeasurable_const.inner K.right)) ?_
  filter_upwards with x
  simpa [Real.norm_eq_abs] using test_rank_one b (K.u x) (K.v x) {i} (fun _ => 1) (by simp)

theorem IntegralFamily.estimate (s : Finset ι) (w : ι → ℝ) (hw : ∀ i, |w i| ≤ 1) :
    |∑ i ∈ s, w i * K.element b i| ≤ K.cost := by
  have h (i : ι) : Integrable (fun x => w i * (⟪K.u x,b i⟫ * ⟪b i,K.v x⟫)) μ :=
    (K.weighted b i).const_mul _
  unfold element cost
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum s (fun i _ => h i),← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le K.bound
  filter_upwards with x
  rw [Real.norm_eq_abs]
  exact test_rank_one b _ _ s w hw

theorem IntegralFamily.parseval [Countable ι] :
    HasSum (K.element b) K.value := by
  let F := fun s : Finset ι => fun x => ∑ i ∈ s, ⟪K.u x,b i⟫ * ⟪b i,K.v x⟫
  have h (s : Finset ι) : Integrable (F s) μ :=
    integrable_finsetSum s (fun i _ => K.weighted b i)
  have B (s : Finset ι) (x : X) : ‖F s x‖ ≤ ‖K.u x‖ * ‖K.v x‖ := by
    rw [Real.norm_eq_abs]
    simpa only [one_mul] using test_rank_one b (K.u x) (K.v x) s (fun _ => 1) (by simp)
  have a : Tendsto (fun s => ∫ x, F s x ∂μ) atTop (𝓝 K.value) :=
    tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall fun s =>
      (h s).aestronglyMeasurable) (Eventually.of_forall fun s => ae_of_all _ (B s))
      K.bound (ae_of_all _ fun x => b.hasSum_inner_mul_inner (K.u x) (K.v x))
  exact a.congr' (Eventually.of_forall fun s => integral_finsetSum s (fun i _ => K.weighted b i))

end

/-! ## Factorizations and approximate solutions -/

section
variable {ι : Type*}

/-- An integral representation of diagonal entries, allowing any
auxiliary measure space and any real orthonormal basis. -/
def Factors (q : ι → ℝ) (v c : ℝ) : Prop :=
  ∃ (X : Type) (_ : MeasurableSpace X) (μ : Measure X)
    (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
    (K : IntegralFamily μ E) (b : HilbertBasis ι ℝ E),
    (∀ i, q i = K.element b i) ∧ v = K.value ∧ K.cost ≤ c

theorem Factors.sum [Countable ι] {q : ι → ℝ} {v c : ℝ} (h : Factors q v c) :
    HasSum q v := by
  obtain ⟨X,m,μ,E,n,t,K,b,e,rfl,_⟩ := h
  exact (K.parseval b).congr_fun e

theorem Factors.test {q : ι → ℝ} {v c : ℝ} (h : Factors q v c)
    (s : Finset ι) (w : ι → ℝ) (hw : ∀ i, |w i| ≤ 1) :
    |∑ i ∈ s, w i * q i| ≤ c := by
  obtain ⟨X,m,μ,E,n,t,K,b,e,_,p⟩ := h
  simp_rw [e]
  exact (K.estimate b s w hw).trans p

/-- Finite harmonic block and common nonzero spectrum. -/
def spectrum (k : ℕ) (L : ι → ℝ) : Fin k ⊕ ι → ℝ := Sum.elim (fun _ => 0) L

/-- An approximate fundamental solution. Its residual admits a uniformly
bounded integral decomposition. The kernel itself may have arbitrarily
large cost as time tends to zero. -/
structure Approx (k : ℕ) (L : ι → ℝ) where
  C : ℝ
  q : ℝ → Fin k ⊕ ι → ℝ
  r : ℝ → Fin k ⊕ ι → ℝ
  tr : ℝ → ℝ
  start : ∀ i, q 0 i = 1
  cont : ∀ i, ContinuousOn (fun u => q u i) (Icc 0 1)
  ode : ∀ t ∈ Ioo 0 1, ∀ i,
    HasDerivAt (fun u => q u i) (r t i - spectrum k L i * q t i) t
  diagonal : ∀ t ∈ Ioc 0 1, ∃ b, Factors (q t) (tr t) b
  residual : ∀ t ∈ Ioo 0 1, ∃ v, Factors (r t) v C

end

/-! ## Cancellation in the limit -/

section
variable {ι : Type*}
variable {L : ι → ℝ} {k l : ℕ}

theorem Approx.error (A : Approx k L) (hL : ∀ i, 0 ≤ L i)
    {t : ℝ} (ht : t ∈ Ioc 0 1) (s : Finset (Fin k ⊕ ι)) :
    |∑ i ∈ s, (A.q t i - Real.exp (-spectrum k L i * t))| ≤ A.C * t := by
  let D := spectrum k L
  let f := fun u i => A.q u i - Real.exp (-D i * u)
  have z (i) : f 0 i = 0 := by simp [f,A.start]
  have P : ∀ i, 0 ≤ D i := by
    rintro (i|i)
    · exact le_rfl
    exact hL i
  have c (i) : ContinuousOn (fun u => f u i) (Icc 0 t) :=
    ((A.cont i).mono (Icc_subset_Icc_right ht.2)).sub
      ((continuous_const.mul continuous_id).rexp.continuousOn)
  have d (u : ℝ) (hu : u ∈ Ioo 0 t) (i) :
      HasDerivAt (fun v => f v i) (A.r u i - D i * f u i) u := by
    have m := (((hasDerivAt_id' u).const_mul (-D i))).exp
    have o := A.ode u ⟨hu.1,hu.2.trans_le ht.2⟩ i
    convert! o.sub m using 1
    unfold f D
    ring
  refine propagate P z ht.1 c d ?_ s
  intro u hu
  obtain ⟨v,h⟩ := A.residual u ⟨hu.1,hu.2.trans_le ht.2⟩
  exact h.test

def trunc (A : Approx k L) (t : ℝ) (s : Finset ι) :=
  ∑ i ∈ ((Finset.univ : Finset (Fin k)).disjSum s), A.q t i

theorem trunc_tendsto [Countable ι] (A : Approx k L) {t : ℝ} (ht : t ∈ Ioc 0 1) :
    Tendsto (trunc A t) atTop (𝓝 (A.tr t)) := by
  obtain ⟨_,h⟩ := A.diagonal t ht
  have U : Tendsto (fun s => (Finset.univ : Finset (Fin k)).disjSum s)
      (atTop : Filter (Finset ι)) atTop := by
    apply tendsto_atTop.2
    intro r
    filter_upwards [eventually_ge_atTop r.toRight] with s hs
    exact Finset.subset_disjSum.mpr ⟨Finset.subset_univ _,hs⟩
  exact (show Tendsto (fun s => ∑ i ∈ s, A.q t i) atTop (𝓝 (A.tr t)) from h.sum).comp U

theorem trunc_error (A : Approx k L) (hL : ∀ i, 0 ≤ L i)
    {t : ℝ} (ht : t ∈ Ioc 0 1) (s : Finset ι) :
    |trunc A t s - (k + ∑ i ∈ s, Real.exp (-L i * t))| ≤ A.C * t := by
  have e := A.error hL ht (Finset.univ.disjSum s)
  rw [Finset.sum_sub_distrib] at e
  have P : (∑ i ∈ ((Finset.univ : Finset (Fin k)).disjSum s), Real.exp (-spectrum k L i * t))
      = k + ∑ i ∈ s, Real.exp (-L i * t) := by
    rw [Finset.sum_disjSum]
    simp [spectrum]
  rw [P] at e
  exact e

theorem compare [Countable ι] (A : Approx k L) (B : Approx l L)
    (hL : ∀ i, 0 ≤ L i) {t : ℝ} (ht : t ∈ Ioc 0 1) :
    |(A.tr t - B.tr t) - ((k : ℝ) - l)| ≤ (A.C+B.C) * t := by
  have e (s : Finset ι) :
      |(trunc A t s - trunc B t s) - ((k : ℝ) - l)| ≤ (A.C+B.C) * t := by
    let a := ∑ i ∈ s, Real.exp (-L i * t)
    rw [show (trunc A t s - trunc B t s) - ((k : ℝ) - l) =
      (trunc A t s - (k+a)) - (trunc B t s - (l+a)) by ring,add_mul]
    exact (abs_sub _ _).trans (add_le_add (trunc_error A hL ht s) (trunc_error B hL ht s))
  exact le_of_tendsto (((trunc_tendsto A ht).sub (trunc_tendsto B ht)).sub
    tendsto_const_nhds).abs (Eventually.of_forall e)

theorem identify [Countable ι] (A : Approx k L) (B : Approx l L)
    (hL : ∀ i, 0 ≤ L i) (b D : ℝ)
    (hb : ∀ t ∈ Ioc (0:ℝ) 1, |(A.tr t - B.tr t)-b| ≤ D*t) :
    (k : ℝ) - l = b := by
  have e : ∀ᶠ t in 𝓝[>] (0:ℝ), |((k : ℝ)-l)-b| ≤ (A.C+B.C+D)*t := by
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
    rw [add_mul]
    have r := compare A B hL ht
    rw [abs_sub_comm] at r
    exact (abs_sub_le _ (A.tr t-B.tr t) _).trans (add_le_add r (hb t ht))
  have p : Tendsto (fun t : ℝ => (A.C+B.C+D)*t) (𝓝[>] 0) (𝓝 0) := by
    have k : ContinuousAt (fun t : ℝ => (A.C+B.C+D)*t) 0 := continuousAt_const.mul continuousAt_id
    simpa using (k.continuousWithinAt (s := Ioi 0)).tendsto
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (ge_of_tendsto p e))

end

/-! ## Kernels on a finite measure space -/

section
variable {ι X Z : Type} [MeasurableSpace X] [MeasurableSpace Z]
  {μ : Measure X} {ν : Measure Z} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- A bounded resolution of a kernel by products. It determines the actual
diagonal, not only the equivalence class on the product measure space. -/
structure Resolution (μ : Measure X) (ν : Measure Z) (K : X → X → ℝ) where
  u : Z → X → ℝ
  v : Z → X → ℝ
  mu : Measurable (Function.uncurry u)
  mv : Measurable (Function.uncurry v)
  U : Z → Lp ℝ 2 μ
  V : Z → Lp ℝ 2 μ
  left : AEStronglyMeasurable U ν
  right : AEStronglyMeasurable V ν
  lu : ∀ z, U z =ᵐ[μ] u z
  rv : ∀ z, V z =ᵐ[μ] v z
  a : ℝ
  b : ℝ
  pa : 0 ≤ a
  pb : 0 ≤ b
  bu : ∀ z x, |u z x| ≤ a
  bv : ∀ z x, |v z x| ≤ b
  eq : ∀ x y, K x y = ∫ z, u z x * v z y ∂ν

def entry (K : X → X → ℝ) (w : Lp ℝ 2 μ) : ℝ :=
  ∫ p : X × X, K p.1 p.2 * (w p.1 * w p.2) ∂μ.prod μ

end

/-! ## The diagonal is determined pointwise -/

section
variable {ι X Z : Type} [MeasurableSpace X] [MeasurableSpace Z]
  {μ : Measure X} {ν : Measure Z} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
variable {K : X → X → ℝ} (P : Resolution μ ν K)

def scale (μ : Measure X) [IsFiniteMeasure μ] : ℝ :=
  (measureUnivNNReal μ : ℝ) ^ ((2 : ENNReal).toReal⁻¹)

omit [IsFiniteMeasure ν] in
theorem Resolution.domination (z : Z) :
    ‖P.U z‖ * ‖P.V z‖ ≤ (scale μ * P.a) * (scale μ * P.b) := by
  have x : ‖P.U z‖ ≤ scale μ * P.a := by
    apply Lp.norm_le_of_ae_bound P.pa
    filter_upwards [P.lu z] with y hy
    rw [Real.norm_eq_abs,hy]
    exact P.bu z y
  have y : ‖P.V z‖ ≤ scale μ * P.b := by
    apply Lp.norm_le_of_ae_bound P.pb
    filter_upwards [P.rv z] with x hx
    rw [Real.norm_eq_abs,hx]
    exact P.bv z x
  exact mul_le_mul x y (norm_nonneg _) ((norm_nonneg _).trans x)

def Resolution.family : IntegralFamily ν (Lp ℝ 2 μ) := by
  refine ⟨P.U,P.V,P.left,P.right,?_⟩
  refine (integrable_const ((scale μ * P.a) * (scale μ * P.b))).mono'
    (P.left.norm.mul P.right.norm) (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact P.domination z

theorem Resolution.cost :
    P.family.cost ≤ ν.real univ * ((scale μ * P.a) * (scale μ * P.b)) := by
  unfold IntegralFamily.cost
  refine (integral_mono P.family.bound (integrable_const _) (fun z => P.domination z)).trans_eq ?_
  rw [integral_const,smul_eq_mul]

theorem Resolution.diagonal : P.family.value = ∫ x, K x x ∂μ := by
  have h : Integrable (Function.uncurry (fun z x => P.u z x * P.v z x)) (ν.prod μ) := by
    apply (integrable_const (P.a * P.b)).mono' (P.mu.mul P.mv).aestronglyMeasurable
    filter_upwards with p
    rw [Real.norm_eq_abs,Pi.mul_apply,abs_mul]
    exact mul_le_mul (P.bu p.1 p.2) (P.bv p.1 p.2) (abs_nonneg _) P.pa
  simp_rw [P.eq]
  rw [← integral_integral_swap h]
  apply integral_congr_ae
  filter_upwards with z
  change ⟪P.U z,P.V z⟫ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [P.lu z,P.rv z] with x a b
  rw [Real.inner_apply,a,b]

theorem Resolution.exchange (w : Lp ℝ 2 μ) :
    entry K w = ∫ z, ⟪P.U z,w⟫ * ⟪w,P.V z⟫ ∂ν := by
  let H := fun z (p : X × X) => (P.u z p.1 * P.v z p.2) * (w p.1 * w p.2)
  have B : Integrable (Function.uncurry H) (ν.prod (μ.prod μ)) := by
    have c : Integrable (fun x => w x) μ := (Lp.memLp w).integrable (by simp)
    have a : Measurable (fun p : Z × X × X => P.u p.1 p.2.1) :=
      P.mu.comp (measurable_fst.prodMk measurable_snd.fst)
    have b : Measurable (fun p : Z × X × X => P.v p.1 p.2.2) :=
      P.mv.comp (measurable_fst.prodMk measurable_snd.snd)
    apply ((c.mul_prod c).comp_snd ν).bdd_mul (c := P.a * P.b) (a.mul b).aestronglyMeasurable
    filter_upwards with p
    rw [Real.norm_eq_abs,Pi.mul_apply,abs_mul]
    exact mul_le_mul (P.bu _ _) (P.bv _ _) (abs_nonneg _) P.pa
  have J : entry K w = ∫ p, ∫ z, H z p ∂ν ∂μ.prod μ := by
    unfold entry
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [P.eq,H,integral_mul_const]
  rw [J,← integral_integral_swap B]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have E : ∫ p, H z p ∂μ.prod μ =
      (∫ x, P.u z x * w x ∂μ) * ∫ y, w y * P.v z y ∂μ := by
    rw [← integral_prod_mul]
    apply integral_congr_ae
    filter_upwards with p
    unfold H
    ring
  simp only [E,L2.inner_def]
  congr 1
  · apply integral_congr_ae
    filter_upwards [P.lu z] with x a
    rw [Real.inner_apply,a]
  apply integral_congr_ae
  filter_upwards [P.rv z] with x a
  rw [Real.inner_apply,a]

include P in
theorem Resolution.factors (b : HilbertBasis ι ℝ (Lp ℝ 2 μ)) {c : ℝ}
    (h : ν.real univ * ((scale μ * P.a) * (scale μ * P.b)) ≤ c) :
    Factors (fun i => entry K (b i)) (∫ x, K x x ∂μ) c := by
  exact ⟨Z,_,ν,Lp ℝ 2 μ,_,_,P.family,b,fun i => P.exchange (b i),P.diagonal.symm,P.cost.trans h⟩

/-- The space variable may include a fiber index. The summation over
the fiber is then part of the measure. -/
def Resolved (μ : Measure X) [IsFiniteMeasure μ] (K : X → X → ℝ) (c : ℝ) : Prop :=
  ∃ (Z : Type) (_ : MeasurableSpace Z) (ν : Measure Z) (_ : IsFiniteMeasure ν)
    (P : Resolution μ ν K), ν.real univ * ((scale μ * P.a) * (scale μ * P.b)) ≤ c

theorem Resolved.factors {c : ℝ} (h : Resolved μ K c) (b : HilbertBasis ι ℝ (Lp ℝ 2 μ)) :
    Factors (fun i => entry K (b i)) (∫ x, K x x ∂μ) c := by
  obtain ⟨Z,m,ν,fin,P,H⟩ := h
  exact P.factors b H

end

/-! ## From kernels to spectra -/

section
variable {ι X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {L : ι → ℝ} {k : ℕ}

/-- Weak fundamental-solution data in a diagonalizing basis. -/
structure Parametrix (μ : Measure X) [IsFiniteMeasure μ] (k : ℕ) (L : ι → ℝ) where
  K : ℝ → X → X → ℝ
  R : ℝ → X → X → ℝ
  b : HilbertBasis (Fin k ⊕ ι) ℝ (Lp ℝ 2 μ)
  C : ℝ
  init : ∀ i, Tendsto (fun t => entry (K t) (b i)) (𝓝[>] 0) (𝓝 1)
  ode : ∀ t ∈ Ioc 0 1, ∀ i, HasDerivAt (fun u => entry (K u) (b i))
    (entry (R t) (b i) - spectrum k L i * entry (K t) (b i)) t
  diagonal : ∀ t ∈ Ioc 0 1, ∃ c, Resolved μ (K t) c
  residual : ∀ t ∈ Ioo 0 1, Resolved μ (R t) C

def Parametrix.q (P : Parametrix μ k L) (t : ℝ) (i : Fin k ⊕ ι) : ℝ :=
  if t = 0 then 1 else entry (P.K t) (P.b i)

theorem Parametrix.actual (P : Parametrix μ k L) {t : ℝ} (p : 0 < t) (i : Fin k ⊕ ι) :
    P.q t i = entry (P.K t) (P.b i) := by
  simp [q,p.ne']

theorem Parametrix.evolve (P : Parametrix μ k L) {t : ℝ} (ht : t ∈ Ioc 0 1) (i : Fin k ⊕ ι) :
    HasDerivAt (fun u => P.q u i) (entry (P.R t) (P.b i) - spectrum k L i * P.q t i) t := by
  rw [P.actual ht.1]
  apply (P.ode _ ht i).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht.1] with s hs
  exact P.actual hs i

theorem Parametrix.cont (P : Parametrix μ k L) (i : Fin k ⊕ ι) :
    ContinuousOn (fun t => P.q t i) (Icc 0 1) := by
  intro t ht
  rcases ht.1.eq_or_lt with e|p
  · subst t
    have c : ContinuousWithinAt (fun t => P.q t i) (Ioi 0) 0 := by
      unfold ContinuousWithinAt
      simp only [show P.q 0 i = 1 by simp [q]]
      apply (P.init i).congr'
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact (P.actual hu i).symm
    apply (continuousWithinAt_insert_self.mpr c).mono
    intro v h
    exact h.1.eq_or_lt.imp Eq.symm id
  exact (P.evolve ⟨p,ht.2⟩ i).continuousAt.continuousWithinAt

def Parametrix.toApprox (P : Parametrix μ k L) : Approx k L := by
  refine ⟨P.C,P.q,fun t i => entry (P.R t) (P.b i),fun t => ∫ x, P.K t x x ∂μ,
    fun _ => by simp [q],P.cont,fun _ ht i => P.evolve ⟨ht.1,ht.2.le⟩ i,?_,?_⟩
  · intro t ht
    obtain ⟨c,h⟩ := P.diagonal t ht
    rw [show P.q t = fun i => entry (P.K t) (P.b i) from funext (P.actual ht.1)]
    exact ⟨c,h.factors P.b⟩
  intro t ht
  exact ⟨_,(P.residual t ht).factors P.b⟩

end

/-! ## Integrability on the diagonal -/

section
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

theorem Resolved.integrable {K : X → X → ℝ} {c : ℝ} (h : Resolved μ K c) :
    Integrable (fun x => K x x) μ := by
  obtain ⟨Z,m,ν,fin,P,H⟩ := h
  have a : Integrable (Function.uncurry (fun z x => P.u z x * P.v z x)) (ν.prod μ) := by
    apply (integrable_const (P.a * P.b)).mono' (P.mu.mul P.mv).aestronglyMeasurable
    filter_upwards with p
    rw [Real.norm_eq_abs,Pi.mul_apply,abs_mul]
    exact mul_le_mul (P.bu p.1 p.2) (P.bv p.1 p.2) (abs_nonneg _) P.pa
  simp_rw [P.eq]
  exact a.integral_prod_right

end

/-! ## Final comparison -/

section
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
variable {ι : Type} {L : ι → ℝ} {k l n : ℕ}

abbrev copies (μ : Measure X) (n : ℕ) : Measure (X × Fin n) := μ.prod Measure.count

def fiber (A : Parametrix (copies μ n) k L) (t : ℝ) (x : X) : ℝ :=
  ∑ i, A.K t (x,i) (x,i)

theorem fiber_trace (A : Parametrix (copies μ n) k L) {t : ℝ} (ht : t ∈ Ioc 0 1) :
    Integrable (fiber A t) μ ∧ A.toApprox.tr t = ∫ x, fiber A t x ∂μ := by
  obtain ⟨_,h⟩ := A.diagonal t ht
  have k := h.integrable
  have a (x : X) : (∫ i, A.K t (x,i) (x,i) ∂Measure.count) = fiber A t x := integral_count _
  constructor
  · exact k.integral_prod_left.congr (ae_of_all _ a)
  exact (integral_prod _ k).trans (integral_congr_ae (ae_of_all _ a))

theorem diagonal_formula [Countable ι] (A : Parametrix (copies μ n) k L)
    (B : Parametrix (copies μ n) l L) (hL : ∀ i, 0 ≤ L i)
    (g D : X → ℝ) (ig : Integrable g μ) (iD : Integrable D μ)
    (h : ∀ t ∈ Ioc (0:ℝ) 1, ∀ᵐ x ∂μ, |(fiber A t x - fiber B t x) - g x| ≤ D x * t) :
    (k : ℝ) - l = ∫ x, g x ∂μ := by
  apply identify A.toApprox B.toApprox hL _ (∫ x, D x ∂μ)
  intro t ht
  obtain ⟨a,p⟩ := fiber_trace A ht
  obtain ⟨b,q⟩ := fiber_trace B ht
  rw [p,q,← integral_sub a b,
    ← integral_sub (show Integrable (fun x => fiber A t x - fiber B t x) μ from a.sub b) ig,← integral_mul_const,← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (iD.mul_const _)
  filter_upwards [h t ht] with x hx
  rw [Real.norm_eq_abs]
  exact hx

end

end TraceBalance
end
