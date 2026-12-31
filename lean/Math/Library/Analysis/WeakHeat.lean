module

public import Math.Library.Analysis.HeatExpansion
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Tactic.FunProp

@[expose] public section

/-!
# From local heat equations to tested spectral equations

On a compact time interval away from zero, uniform bounds on finitely
many continuous, compactly supported local expressions allow time
differentiation under the integral for arbitrary L² tests on a finite
measure space. The test functions themselves need no pointwise bound.

KernelAtlas.from_transport constructs a Parametrix from local operator
data. Initial convergence and the weak eigenfunction identity for the
spatial operator remain explicit hypotheses.

Chen Yanxi (@yxchen-leo) and OpenAI Codex (gpt-6.3-astra).
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
noncomputable section
namespace TraceBalance

/-! ## Differentiation under the integral -/

section
variable {X Z : Type} [MeasurableSpace X] [MeasurableSpace Z]
  {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure Z} [IsFiniteMeasure ν]

def window (t : ℝ) := Icc (t/2) (t+1)

theorem window_mem {t : ℝ} (p : 0 < t) : window t ∈ 𝓝 t :=
  Icc_mem_nhds (by linarith) (by linarith)

theorem window_pos {s t : ℝ} (p : 0 < t) (h : s ∈ window t) : 0 < s :=
  lt_of_lt_of_le (half_pos p) h.1

def Controlled (K : ℝ → X → X → ℝ) : Prop :=
  ∀ t, 0 < t → Measurable (Function.uncurry (K t)) ∧
    ∃ C : ℝ, ∀ s ∈ window t, ∀ x y, ‖K s x y‖ ≤ C

theorem Controlled.test {K : ℝ → X → X → ℝ} (h : Controlled K) {t : ℝ} (p : 0 < t)
    (w : Lp ℝ 2 μ) : Integrable (fun z : X × X => K t z.1 z.2 * (w z.1 * w z.2)) (μ.prod μ) := by
  obtain ⟨m,C,b⟩ := h t p
  have a : Integrable (fun x => w x) μ := (Lp.memLp w).integrable (by simp)
  apply (a.mul_prod a).bdd_mul (c := C) m.aestronglyMeasurable
  exact ae_of_all _ fun z => b t (mem_of_mem_nhds (window_mem p)) _ _

theorem Controlled.derivative {K V : ℝ → X → X → ℝ} (h : Controlled K) (v : Controlled V)
    (d : ∀ t, 0 < t → ∀ x y, HasDerivAt (fun s => K s x y) (V t x y) t)
    {t : ℝ} (p : 0 < t) (w : Lp ℝ 2 μ) :
    HasDerivAt (fun s => entry (K s) w) (entry (V t) w) t := by
  obtain ⟨_,C,c⟩ := v t p
  let G : X × X → ℝ := fun z => w z.1 * w z.2
  let H := fun s (z : X × X) => K s z.1 z.2 * G z
  let U := fun s (z : X × X) => V s z.1 z.2 * G z
  have a : Integrable (fun x => w x) μ := (Lp.memLp w).integrable (by simp)
  have g : Integrable G (μ.prod μ) := a.mul_prod a
  have m : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (H s) (μ.prod μ) := by
    filter_upwards [window_mem p] with s hs
    exact (h.test (window_pos p hs) w).aestronglyMeasurable
  have b : ∀ᵐ z ∂μ.prod μ, ∀ s ∈ window t, ‖U s z‖ ≤ C * ‖G z‖ := by
    filter_upwards with z
    intro s hs
    rw [show U s z = V s z.1 z.2 * G z from rfl,norm_mul]
    exact mul_le_mul_of_nonneg_right (c s hs _ _) (norm_nonneg _)
  have e : ∀ᵐ z ∂μ.prod μ, ∀ s ∈ window t, HasDerivAt (fun u => H u z) (U s z) s :=
    ae_of_all _ fun z s hs => (d s (window_pos p hs) z.1 z.2).mul_const (G z)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := H) (F' := U) (bound := fun z => C * ‖G z‖) (window_mem p) m
    (h.test p w) (v.test p w).aestronglyMeasurable b (g.norm.const_mul C) e).2

theorem Controlled.evolve {K V R : ℝ → X → X → ℝ} (h : Controlled K) (v : Controlled V)
    (r : Controlled R) (d : ∀ t, 0 < t → ∀ x y, HasDerivAt (fun s => K s x y) (V t x y) t)
    {t : ℝ} (p : 0 < t) {T : X → X → ℝ} (q : ∀ x y, V t x y = R t x y - T x y)
    (w : Lp ℝ 2 μ) (rate : ℝ) (weak : entry T w = rate * entry (K t) w) :
    HasDerivAt (fun s => entry (K s) w) (entry (R t) w - rate * entry (K t) w) t := by
  apply (h.derivative v d p w).congr_deriv
  rw [← weak,eq_sub_iff_add_eq,add_comm,← eq_sub_iff_add_eq]
  unfold entry
  rw [← integral_sub (r.test p w) (v.test p w)]
  apply integral_congr_ae
  filter_upwards with z
  rw [q]
  ring

end

/-! ## Bounds on positive time intervals -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {d : ℕ}

def Slab (k : ℝ → E → ℝ) : Prop :=
  (∀ p : ℝ × E, 0 < p.1 → ContinuousAt (Function.uncurry k) p) ∧
  ∃ S : Set E, IsCompact S ∧ ∀ x ∉ S, ∀ t, k t x = 0

omit [NormedSpace ℝ E] in
theorem Slab.continuous {k : ℝ → E → ℝ} (h : Slab k) {t : ℝ} (ht : 0 < t) :
    Continuous (k t) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact (h.1 (t,x) ht).comp (f := fun y => (t,y)) (continuousAt_const.prodMk_nhds continuousAt_id)

omit [NormedSpace ℝ E] in
theorem Slab.bounded {k : ℝ → E → ℝ} (h : Slab k) {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, ∀ s ∈ window t, ∀ x, ‖k s x‖ ≤ C := by
  obtain ⟨c,S,g,z⟩ := h
  have a : ContinuousOn (Function.uncurry k) (window t ×ˢ S) :=
    fun p hp => (c p (window_pos ht hp.1)).continuousWithinAt
  have r : IsCompact (window t) := isCompact_Icc
  obtain ⟨C,hC⟩ := (r.prod g).exists_bound_of_continuousOn a
  refine ⟨max 0 C,fun s hs x => ?_⟩
  by_cases hx : x ∈ S
  · exact (hC (s,x) ⟨hs,hx⟩).trans (le_max_right _ _)
  · rw [z x hx s,norm_zero]
    exact le_max_left _ _

omit [NormedSpace ℝ E] in
theorem Slab.sum {J : Type} [Fintype J] {k : J → ℝ → E → ℝ} (h : ∀ j, Slab (k j)) :
    Slab (fun t x => ∑ j, k j t x) := by
  choose S c b using fun j => (h j).2
  refine ⟨?_,⋃ j, S j,isCompact_iUnion c,?_⟩
  · intro p hp
    exact tendsto_finsetSum (f := fun j => Function.uncurry (k j))
      (a := fun j => k j p.1 p.2) Finset.univ fun j _ => (h j).1 p hp
  · intro x hx t
    exact Finset.sum_eq_zero fun j _ => b j x (fun v => hx (mem_iUnion.mpr ⟨j,v⟩)) t

end

/-! ## Time derivative of a term -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {d : ℕ}

def Pulse.rate (P : Pulse E d) (t : ℝ) (x : E) :=
  (weight P.r P.s t * bell P.σ t x *
    (((P.r : ℝ)-P.s) * t⁻¹ + t⁻¹ ^ 2 * P.σ x)) • P.a x

theorem Pulse.time (P : Pulse E d) {t : ℝ} (ht : 0 < t) (x : E) :
    HasDerivAt (fun u => P.term u x) (P.rate t x) t :=
  layer_time ht P.r P.s P.σ P.a x

theorem Pulse.positive (P : Pulse E d) : Slab P.term := by
  refine ⟨?_,tsupport P.a,P.compact,?_⟩
  · intro p hp
    have h := hp.ne'
    have r := P.phase.continuous
    have a := P.amplitude.continuous
    unfold Function.uncurry term bell
    fun_prop (disch := assumption)
  · intro x hx t
    simp [term,(notMem_tsupport_iff_eventuallyEq.mp hx).eq_of_nhds]

theorem Pulse.rate_positive (P : Pulse E d) : Slab P.rate := by
  refine ⟨?_,tsupport P.a,P.compact,?_⟩
  · intro p hp
    have h := hp.ne'
    have r := P.phase.continuous
    have a := P.amplitude.continuous
    unfold Function.uncurry rate weight bell
    fun_prop (disch := assumption)
  · intro x hx t
    simp [rate,(notMem_tsupport_iff_eventuallyEq.mp hx).eq_of_nhds]

end

/-! ## Kernel families -/

section
variable {X Z : Type} [MeasurableSpace X] [MeasurableSpace Z]
  {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure Z} [IsFiniteMeasure ν]
variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [MeasurableSpace J] [MeasurableSingletonClass J] [Fintype J] {d : ℕ}
variable {I H : Type} [Fintype I] [Fintype H]

omit [MeasurableSingletonClass J] [Fintype J] in
theorem KernelAtlas.measurable (A : KernelAtlas J E X d) (j : J) :
    Measurable (fun z : X × X => A.y j z.2 + ∑ i, A.p i j z.1 • A.v i) := by
  have h : Measurable (fun z : X × X => A.y j z.2) :=
    A.my.comp (measurable_const.prodMk measurable_snd)
  apply h.add
  refine Finset.measurable_fun_sum _ fun i _ => ?_
  have b : Measurable (fun z : X × X => A.p i j z.1) :=
    (A.mp i).comp (measurable_const.prodMk measurable_fst)
  exact b.smul measurable_const

omit [MeasurableSingletonClass J] in
theorem KernelAtlas.controlled (A : KernelAtlas J E X d)
    {k : J → ℝ → E → ℝ} (h : ∀ j, Slab (k j)) :
    Controlled (fun t => A.kernel (fun j => k j t)) := by
  intro t ht
  choose C b using fun j => (h j).bounded ht
  refine ⟨?_,∑ j, C j,fun s hs x y => ?_⟩
  · unfold Function.uncurry kernel
    exact Finset.measurable_fun_sum _ fun j _ =>
      ((h j).continuous ht).measurable.comp (A.measurable j)
  · unfold kernel
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => b j s hs _)

def KernelAtlas.speed (A : KernelAtlas J E X d) (P : J → I → Pulse E d) (t : ℝ) :=
  A.kernel (fun j x => ∑ i, (P j i).rate t x)

omit [MeasurableSingletonClass J] in
theorem KernelAtlas.packets_controlled (A : KernelAtlas J E X d) (P : J → I → Pulse E d) :
    Controlled (A.packets P) :=
  A.controlled (k := fun j => Packet (P j)) fun j =>
    Slab.sum (k := fun i => (P j i).term) fun i => (P j i).positive

omit [MeasurableSingletonClass J] in
theorem KernelAtlas.speed_controlled (A : KernelAtlas J E X d) (P : J → I → Pulse E d) :
    Controlled (A.speed P) :=
  A.controlled (k := fun j t x => ∑ i, (P j i).rate t x) fun j =>
    Slab.sum (k := fun i => (P j i).rate) fun i => (P j i).rate_positive

omit [MeasurableSingletonClass J] [BorelSpace E] [SecondCountableTopology E] in
theorem KernelAtlas.time (A : KernelAtlas J E X d) (P : J → I → Pulse E d)
    (t : ℝ) (ht : 0 < t) (x y : X) :
    HasDerivAt (fun u => A.packets P u x y) (A.speed P t x y) t := by
  let q := fun j => A.y j y + ∑ i, A.p i j x • A.v i
  unfold packets Packet speed kernel
  apply HasDerivAt.fun_sum (A := fun j u => ∑ i, (P j i).term u (q j))
  intro j _
  exact HasDerivAt.fun_sum (A := fun i u => (P j i).term u (q j)) fun i _ => (P j i).time ht (q j)

end

/-! ## Spatial operator and spectral tests -/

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

def KernelAtlas.applied (t : ℝ) :=
  A.kernel (fun j x => L j ((D j).lap (series N m (H j).σ (H j).a t) x))

omit [MeasurableSingletonClass J] [BorelSpace E] [SecondCountableTopology E] in
theorem KernelAtlas.equation {t : ℝ} (ht : 0 < t) (x y : X) :
    A.speed (fun j => (H j).main (L j) d) t x y =
      A.packets (fun j => (H j).residual (L j) d) t x y - A.applied D H L t x y := by
  let q := fun j => A.y j y + ∑ i, A.p i j x • A.v i
  have e := A.time (fun j => (H j).main (L j) d) t ht x y
  apply e.unique
  unfold packets applied kernel
  rw [← Finset.sum_sub_distrib]
  exact HasDerivAt.fun_sum (A := fun j u => Packet ((H j).main (L j) d) u (q j))
    fun j _ => (H j).evolution (L j) d ht (q j)

omit [MeasurableSingletonClass J] in
theorem KernelAtlas.weak_equation {t : ℝ} (ht : 0 < t) (w : Lp ℝ 2 μ) (c : ℝ)
    (weak : entry (A.applied D H L t) w =
      c * entry (A.packets (fun j => (H j).main (L j) d) t) w) :
    HasDerivAt (fun u => entry (A.packets (fun j => (H j).main (L j) d) u) w)
      (entry (A.packets (fun j => (H j).residual (L j) d) t) w -
        c * entry (A.packets (fun j => (H j).main (L j) d) t) w) t :=
  (A.packets_controlled _).evolve (A.speed_controlled _) (A.packets_controlled _)
    (A.time _) ht (A.equation D H L ht) w c weak

theorem KernelAtlas.from_transport {κ : Type} [Countable κ] {k : ℕ} (c : κ → ℝ)
    (b : HilbertBasis (Fin k ⊕ κ) ℝ (Lp ℝ 2 μ))
    (cut : m + d ≤ N) (face : ∀ j i x, A.L i x = 0 → x ∉ (H j).S)
    (init : ∀ i, Tendsto
      (fun t => entry (A.packets (fun j => (H j).main (L j) d) t) (b i)) (𝓝[>] 0) (𝓝 1))
    (weak : ∀ t ∈ Ioc (0:ℝ) 1, ∀ i, entry (A.applied D H L t) (b i) =
      spectrum k c i * entry (A.packets (fun j => (H j).main (L j) d) t) (b i)) :
    ∃ Q : Parametrix μ k c, Q.K = A.packets (fun j => (H j).main (L j) d) ∧
      Q.R = A.packets (fun j => (H j).residual (L j) d) ∧ Q.b = b := by
  apply A.construct c b _ _ (fun j => (H j).residual_small (L j) cut) init
    (fun t ht i => A.weak_equation D H L ht.1 _ _ (weak t ht i))
  · exact fun i j x hx => ((H j).localize (L j) d x (face j i x hx)).1
  · exact fun i j x hx => ((H j).localize (L j) d x (face j i x hx)).2

end

end TraceBalance
end
