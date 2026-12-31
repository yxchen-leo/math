module

public import Math.Library.Analysis.TraceBalance
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Basic

@[expose] public section

/-!
# Kernel resolutions from bounded derivatives in charts

Use a countable Hilbert basis to derive measurability of the L²-valued
sections from joint measurability. Iterating one-dimensional integrals
creates a probability space of rank-one factors. Every new variable
introduces a cutoff of size at most one. The argument applies with any
finite number of input coordinates and uses only the highest derivative
bound for the uniform cost.

KernelAtlas.parametrix supplies the two resolution fields of Parametrix.
Its initial limits, tested equation, chart data and residual derivative
estimate remain hypotheses.

Chen Yanxi (@yxchen-leo) and OpenAI Codex (gpt-6.3-astra).
-/

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace TraceBalance

/-! ## Bounded measurable factors -/

section
variable {X Z : Type} [MeasurableSpace X] [MeasurableSpace Z]
  {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure Z} [IsFiniteMeasure ν]

omit [IsFiniteMeasure μ] in
theorem measurable_by_basis {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℝ (Lp ℝ 2 μ)) {U : Z → Lp ℝ 2 μ}
    (h : ∀ i, StronglyMeasurable (fun z => ⟪b i, U z⟫)) : StronglyMeasurable U := by
  have e : U = fun z => ∑' i, (⟪b i, U z⟫ : ℝ) • b i := by
    funext z
    simpa only [HilbertBasis.repr_apply_apply] using (b.hasSum_repr (U z)).tsum_eq.symm
  rw [e]
  exact StronglyMeasurable.tsum fun i => (h i).smul stronglyMeasurable_const

omit [IsFiniteMeasure μ] in
theorem measurable_of_sections {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℝ (Lp ℝ 2 μ)) [SFinite μ]
    {u : Z → X → ℝ} (hu : Measurable (Function.uncurry u))
    {U : Z → Lp ℝ 2 μ} (hU : ∀ z, U z =ᵐ[μ] u z) : StronglyMeasurable U := by
  apply measurable_by_basis b
  intro i
  have e : (fun z => ⟪b i, U z⟫) = fun z => ∫ x, ⟪b i x, u z x⟫ ∂μ := by
    funext z
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hU z] with x hx
    rw [hx]
  rw [e]
  apply StronglyMeasurable.integral_prod_right
  exact ((Lp.stronglyMeasurable (b i)).comp_measurable measurable_snd).inner
    hu.stronglyMeasurable

theorem section_lp {u : Z → X → ℝ} (hu : Measurable (Function.uncurry u))
    {a : ℝ} (hau : ∀ z x, |u z x| ≤ a) (z : Z) : MemLp (u z) 2 μ := by
  have h : Measurable (u z) := hu.comp (measurable_prodMk_left (x := z))
  exact MemLp.of_bound h.aestronglyMeasurable a
    (Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (hau z x))

theorem resolved_of_bounded {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℝ (Lp ℝ 2 μ)) {u v : Z → X → ℝ}
    (hu : Measurable (Function.uncurry u)) (hv : Measurable (Function.uncurry v))
    {A B : ℝ} (pa : 0 ≤ A) (pb : 0 ≤ B) (bu : ∀ z x, |u z x| ≤ A) (bv : ∀ z y, |v z y| ≤ B) :
    Resolved μ (fun x y => ∫ z, u z x * v z y ∂ν)
      (ν.real univ * ((scale μ * A) * (scale μ * B))) := by
  let U := fun z => (section_lp (μ := μ) hu bu z).toLp (u z)
  let V := fun z => (section_lp (μ := μ) hv bv z).toLp (v z)
  have l : ∀ z, U z =ᵐ[μ] u z := fun z => (section_lp hu bu z).coeFn_toLp
  have r : ∀ z, V z =ᵐ[μ] v z := fun z => (section_lp hv bv z).coeFn_toLp
  refine ⟨Z,inferInstance,ν,inferInstance,⟨u,v,hu,hv,U,V,?_,?_,l,r,A,B,pa,pb,bu,bv,fun _ _ => rfl⟩,le_rfl⟩
  · exact (measurable_of_sections b hu l).aestronglyMeasurable
  · exact (measurable_of_sections b hv r).aestronglyMeasurable

end

/-! ## An integral with an upper limit depending on the first point -/

section
variable {X Z : Type} [MeasurableSpace X] [MeasurableSpace Z]
  {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure Z} [IsFiniteMeasure ν]

def Box (K : Z → X → X → ℝ) (B : ℝ) : Prop :=
  0 ≤ B ∧ ∃ (W : Type) (_ : MeasurableSpace W) (ρ : Measure W) (_ : IsProbabilityMeasure ρ)
      (u v : Z × W → X → ℝ),
    Measurable (Function.uncurry u) ∧ Measurable (Function.uncurry v) ∧
    (∀ z w x, |u (z,w) x| ≤ 1) ∧ (∀ z w y, |v (z,w) y| ≤ B) ∧
    ∀ z x y, K z x y = ∫ w, u (z,w) x * v (z,w) y ∂ρ

theorem Box.start {v : Z → X → ℝ} (m : Measurable (Function.uncurry v))
    {B : ℝ} (p : 0 ≤ B) (b : ∀ z y, |v z y| ≤ B) :
    Box (fun z _ y => v z y) B := by
  refine ⟨p,Unit,inferInstance,Measure.dirac (),inferInstance,fun _ _ => 1,
    fun z => v z.1,measurable_const,?_,fun _ _ _ => (abs_one (α := ℝ)).le,
    fun z _ => b z,?_⟩
  · exact m.comp ((measurable_fst.fst).prodMk measurable_snd)
  · intro z x y
    simp

theorem probability_unit : IsProbabilityMeasure (volume.restrict (Ioc (0:ℝ) 1)) := by
  constructor
  rw [Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero,ENNReal.ofReal_one]

theorem box_integral {f g : ℝ → ℝ} {r : ℝ} (hr : r ∈ Icc 0 1)
    (a : f 0 = 0) (c : ContinuousOn g (Icc 0 1))
    (d : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (g t) t) :
    f r = ∫ t in Ioc (0:ℝ) 1, if t ≤ r then g t else 0 := by
  have h : uIcc 0 r ⊆ Icc 0 1 := by
    rw [uIcc_of_le hr.1]
    exact Icc_subset_Icc le_rfl hr.2
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := f) (f' := g) (fun t ht => d t (h ht)) (c.mono h).intervalIntegrable
  change f r = ∫ t in Ioc (0:ℝ) 1, (Iic r).indicator g t
  rw [setIntegral_indicator measurableSet_Iic,Ioc_inter_Iic,inf_eq_right.mpr hr.2,
    ← intervalIntegral.integral_of_le hr.1,e,a,sub_zero]

theorem mixed_integrable {B : ℝ} (u v : Z → X → ℝ)
    (hu : Measurable (Function.uncurry u)) (hv : Measurable (Function.uncurry v))
    (bu : ∀ z x, |u z x| ≤ 1) (bv : ∀ z y, |v z y| ≤ B) (x y : X) :
    Integrable (fun z => u z x * v z y) ν := by
  have a : Measurable (fun z => u z x) := hu.comp (measurable_id.prodMk measurable_const)
  have b : Measurable (fun z => v z y) := hv.comp (measurable_id.prodMk measurable_const)
  refine (integrable_const B).mono' (a.mul b).aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_eq_abs,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (bu z x)).trans (bv z y)

theorem Box.step {r : Z → X → ℝ} (mr : Measurable (Function.uncurry r))
    (hr : ∀ z x, r z x ∈ Icc (0:ℝ) 1) {f g : Z × ℝ → X → X → ℝ}
    (a : ∀ z x y, f (z,0) x y = 0)
    (c : ∀ z x y, ContinuousOn (fun t => g (z,t) x y) (Icc 0 1))
    (d : ∀ z x y, ∀ t ∈ Icc (0:ℝ) 1,
      HasDerivAt (fun s => f (z,s) x y) (g (z,t) x y) t)
    {B : ℝ} (hg : Box g B) : Box (fun z x y => f (z,r z x) x y) B := by
  obtain ⟨p,W,m,ρ,q,u,v,hu,hv,bu,bv,e⟩ := hg
  let μ₀ : Measure ℝ := volume.restrict (Ioc 0 1)
  have : IsProbabilityMeasure μ₀ := probability_unit
  let U : Z × (ℝ × W) → X → ℝ := fun z x =>
    if z.2.1 ≤ r z.1 x then u ((z.1,z.2.1),z.2.2) x else 0
  let V : Z × (ℝ × W) → X → ℝ := fun z => v ((z.1,z.2.1),z.2.2)
  have M : Measurable (fun z : (Z × (ℝ × W)) × X =>
      (((z.1.1,z.1.2.1),z.1.2.2),z.2)) :=
    ((measurable_fst.fst.prodMk measurable_fst.snd.fst).prodMk
      measurable_fst.snd.snd).prodMk measurable_snd
  have l : Measurable (Function.uncurry U) :=
    Measurable.ite (measurableSet_le measurable_fst.snd.fst
      (mr.comp (measurable_fst.fst.prodMk measurable_snd))) (hu.comp M) measurable_const
  have j : Measurable (Function.uncurry V) := hv.comp M
  have L : ∀ z t x, |U (z,t) x| ≤ 1 := by
    intro z t x
    change |if t.1 ≤ r z x then u ((z,t.1), t.2) x else 0| ≤ 1
    split
    · exact bu _ _ _
    · simp
  have J : ∀ z t y, |V (z,t) y| ≤ B := fun _ _ _ => bv _ _ _
  refine ⟨p,ℝ × W,inferInstance,μ₀.prod ρ,inferInstance,U,V,l,j,L,J,?_⟩
  intro z x y
  have I : Integrable (fun t => U (z,t) x * V (z,t) y) (μ₀.prod ρ) :=
    mixed_integrable (fun t => U (z,t)) (fun t => V (z,t))
      (l.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))
      (j.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)) (L z) (J z) x y
  change f (z,r z x) x y = _
  rw [integral_prod _ I, box_integral (hr z x) (a z x y) (c z x y) (d z x y)]
  apply integral_congr_ae
  filter_upwards with s
  by_cases h : s ≤ r z x
  · simp only [h,ite_true,U,V,e]
  · simp [U,h]

end

/-! ## Integration over families of charts -/

section
variable {X Z : Type} [MeasurableSpace X] [MeasurableSpace Z]
  {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure Z} [IsFiniteMeasure ν]

theorem Box.integrate {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℝ (Lp ℝ 2 μ)) {K : Z → X → X → ℝ} {B : ℝ}
    (h : Box K B) : Resolved μ (fun x y => ∫ z, K z x y ∂ν)
      (ν.real univ * ((scale μ * 1) * (scale μ * B))) := by
  obtain ⟨p,W,m,ρ,q,u,v,hu,hv,bu,bv,e⟩ := h
  have a : ∀ t x, |u t x| ≤ 1 := fun t => bu t.1 t.2
  have d : ∀ t x, |v t x| ≤ B := fun t => bv t.1 t.2
  have L : (ν.prod ρ).real univ = ν.real univ := by
    unfold Measure.real
    rw [← univ_prod_univ,Measure.prod_prod,measure_univ (μ := ρ),mul_one]
  have r := resolved_of_bounded (ν := ν.prod ρ) b hu hv zero_le_one p a d
  have j : (fun x y => ∫ z, K z x y ∂ν) = fun x y => ∫ t, u t x * v t y ∂(ν.prod ρ) := by
    funext x y
    rw [integral_prod _ (mixed_integrable u v hu hv a d x y)]
    simp only [e]
  rw [j,← L]
  exact r

theorem Box.sum [Fintype Z] [MeasurableSingletonClass Z] {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℝ (Lp ℝ 2 μ)) {K : Z → X → X → ℝ} {B : ℝ}
    (h : Box K B) : Resolved μ (fun x y => ∑ z, K z x y)
      ((Fintype.card Z : ℝ) * (scale μ * (scale μ * B))) := by
  have r := h.integrate (ν := Measure.count) b
  simpa only [integral_count,Measure.real,Measure.count_univ,ENat.card_eq_coe_fintype_card,
    ENat.toENNReal_coe,ENNReal.toReal_natCast,mul_one] using r

end

/-! ## Differentiating along one coordinate -/

section
variable {X Z : Type} [MeasurableSpace X] [MeasurableSpace Z]
  {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure Z} [IsFiniteMeasure ν]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem directional_regular {n : ℕ} {f : E → ℝ} (h : ContDiff ℝ (n+1 : ℕ) f)
    (v : E) : ContDiff ℝ n (fun x => fderiv ℝ f x v) := by
  exact (h.fderiv_right (m := n) (by simp)).clm_apply contDiff_const

theorem directional_bound {n : ℕ} {f : E → ℝ} (h : ContDiff ℝ (n+1 : ℕ) f)
    {v : E} (p : ‖v‖ ≤ 1) (x : E) :
    ‖iteratedFDeriv ℝ n (fun y => fderiv ℝ f y v) x‖ ≤ ‖iteratedFDeriv ℝ (n+1) f x‖ := by
  let L := ContinuousLinearMap.apply ℝ ℝ v
  have b : ‖L‖ ≤ 1 := by
    apply L.opNorm_le_bound zero_le_one
    intro g
    rw [one_mul]
    exact (g.le_opNorm v).trans (mul_le_of_le_one_right (norm_nonneg _) p)
  have a := h.fderiv_right (m := n) (by simp)
  change ‖iteratedFDeriv ℝ n (L ∘ fderiv ℝ f) x‖ ≤ _
  rw [L.iteratedFDeriv_comp_left (a.contDiffAt) le_rfl,← norm_iteratedFDeriv_fderiv]
  exact (L.norm_compContinuousMultilinearMap_le _).trans (mul_le_of_le_one_left (norm_nonneg _) b)

theorem line_derivative {n : ℕ} {f : E → ℝ} (h : ContDiff ℝ (n+1 : ℕ) f)
    (x v : E) (s : ℝ) :
    HasDerivAt (fun t : ℝ => f (x + t • v)) (fderiv ℝ f (x + s • v) v) s := by
  have j : HasDerivAt (fun t : ℝ => x + t • v) v s := by
    simpa using ((hasDerivAt_id' s).smul_const v).const_add x
  exact ((h.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt s j

theorem zero_direction {n : ℕ} {f : E → ℝ} (h : ContDiff ℝ (n+1 : ℕ) f)
    {L : E →ₗ[ℝ] ℝ} (z : ∀ x, L x = 0 → f x = 0) {v x : E}
    (hv : L v = 0) (hx : L x = 0) : fderiv ℝ f x v = 0 := by
  have d := line_derivative h x v 0
  have e : (fun t : ℝ => f (x + t • v)) = fun _ => 0 := by
    funext t
    apply z
    simp [hx,hv]
  simp only [zero_smul,add_zero,e] at d
  exact d.unique (hasDerivAt_const _ _)

end

/-! ## A finite number of coordinates -/

section
variable {X Z : Type} [MeasurableSpace X] [MeasurableSpace Z]
  {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure Z} [IsFiniteMeasure ν]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {ι J : Type} [MeasurableSpace J] [MeasurableSingletonClass J] [Countable J]

omit [SecondCountableTopology E] in
theorem Box.base {j : Z → J} (mj : Measurable j)
    {Y : Z → X → E} (my : Measurable (Function.uncurry Y))
    {f : J → E → ℝ} (hf : ∀ a, Continuous (f a))
    {B : ℝ} (pb : 0 ≤ B) (b : ∀ a x, ‖iteratedFDeriv ℝ 0 (f a) x‖ ≤ B) :
    Box (fun z _ y => f (j z) (Y z y)) B := by
  apply Box.start _ pb
  · intro z y
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using b (j z) (Y z y)
  · have m : Measurable (Function.uncurry f) :=
      measurable_from_prod_countable_right fun a => (hf a).measurable
    exact m.comp ((mj.comp measurable_fst).prodMk my)

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [MeasurableSpace J]
    [MeasurableSingletonClass J] [Countable J] in
theorem Box.adjoin [DecidableEq ι] {s : Finset ι} {i : ι} (hi : i ∉ s)
    (j : Z → J) (Y : Z → X → E) (v : ι → E) (p : ι → Z → X → ℝ)
    (mp : Measurable (Function.uncurry (p i))) (rp : ∀ z x, p i z x ∈ Icc 0 1)
    {f : J → E → ℝ} (hf : ∀ a, ContDiff ℝ (s.card+1 : ℕ) (f a))
    (zero : ∀ z x y, f (j z) (Y z y + ∑ k ∈ s, p k z x • v k) = 0)
    {B : ℝ} (h : Box (fun z : Z × ℝ => fun x y => fderiv ℝ (f (j z.1))
      (Y z.1 y + z.2 • v i + ∑ k ∈ s, p k z.1 x • v k) (v i)) B) :
    Box (fun z x y => f (j z) (Y z y + ∑ k ∈ insert i s, p k z x • v k)) B := by
  simp only [Finset.sum_insert hi,← add_assoc]
  refine Box.step (f := fun z : Z × ℝ => fun x y =>
    f (j z.1) (Y z.1 y + z.2 • v i + ∑ k ∈ s, p k z.1 x • v k)) mp rp ?_ ?_ ?_ h
  · intro z x y
    simpa only [zero_smul,add_zero] using zero z x y
  · intro z x y
    apply Continuous.continuousOn
    exact (directional_regular (hf (j z)) (v i)).continuous.comp
      (by fun_prop)
  · intro z x y t _
    simpa only [add_right_comm (Y z y) (∑ k ∈ s, p k z x • v k)] using
      line_derivative (hf (j z)) (Y z y + ∑ k ∈ s, p k z x • v k) (v i) t

theorem Box.coordinates (s : Finset ι) (v : ι → E) (L : ι → E →ₗ[ℝ] ℝ)
    (hn : ∀ i ∈ s, ‖v i‖ ≤ 1)
    (hl : ∀ i ∈ s, ∀ k ∈ s, i ≠ k → L i (v k) = 0)
    {j : Z → J} (mj : Measurable j)
    {Y : Z → X → E} (my : Measurable (Function.uncurry Y))
    (e : ∀ i ∈ s, ∀ z y, L i (Y z y) = 0)
    (p : ι → Z → X → ℝ) (mp : ∀ i ∈ s, Measurable (Function.uncurry (p i)))
    (rp : ∀ i ∈ s, ∀ z x, p i z x ∈ Icc 0 1)
    {f : J → E → ℝ} (hf : ∀ a, ContDiff ℝ s.card (f a))
    (hz : ∀ i ∈ s, ∀ a x, L i x = 0 → f a x = 0)
    {B : ℝ} (pb : 0 ≤ B) (b : ∀ a x, ‖iteratedFDeriv ℝ s.card (f a) x‖ ≤ B) :
    Box (fun z x y => f (j z) (Y z y + ∑ i ∈ s, p i z x • v i)) B := by
  classical
  induction s using Finset.induction_on generalizing Z f
  · simp only [Finset.card_empty] at b
    simpa only [Finset.sum_empty,add_zero] using Box.base mj my (fun a => (hf a).continuous) pb b
  rename_i i s hi ih _
  have m : i ∈ insert i s := Finset.mem_insert_self _ _
  have sub : s ⊆ insert i s := Finset.subset_insert _ _
  rw [Finset.card_insert_of_notMem hi] at hf b
  refine Box.adjoin hi j Y v p (mp i m) (rp i m) hf ?_ ?_
  · intro z x y
    apply hz i m
    rw [map_add,e i m z y,zero_add,map_sum]
    refine Finset.sum_eq_zero fun k hk => ?_
    have ik : i ≠ k := by
      rintro rfl
      exact hi hk
    rw [map_smul,hl i m k (sub hk) ik,smul_zero]
  let T : Z × ℝ → X → E := fun z y => Y z.1 y + z.2 • v i
  have mt : Measurable (Function.uncurry T) := by
    change Measurable (fun a : (Z × ℝ) × X => Y a.1.1 a.2 + a.1.2 • v i)
    exact (my.comp (measurable_fst.fst.prodMk measurable_snd)).add
      (measurable_fst.snd.smul measurable_const)
  have hT : ∀ k ∈ s, ∀ z y, L k (T z y) = 0 := by
    intro k hk z y
    have ki : k ≠ i := by
      rintro rfl
      exact hi hk
    simp [T,e k (sub hk),hl k (sub hk) i m ki]
  refine ih (fun k hk => hn k (sub hk)) (fun k hk l ht => hl k (sub hk) l (sub ht))
    (mj.comp measurable_fst) mt hT (fun k z => p k z.1) ?_ (fun k hk z => rp k (sub hk) z.1)
    (f := fun a x => fderiv ℝ (f a) x (v i)) ?_ ?_ ?_
  · intro k hk
    exact (mp k (sub hk)).comp (measurable_fst.fst.prodMk measurable_snd)
  · exact fun a => directional_regular (hf a) _
  · intro k hk a x hx
    have ki : k ≠ i := by
      rintro rfl
      exact hi hk
    exact zero_direction (hf a) (hz k (sub hk) a) (hl k (sub hk) i m ki) hx
  · exact fun a x => (directional_bound (hf a) (hn i m) x).trans (b a x)

end

/-! ## Compact kernels and uniformly controlled residuals -/

section
variable {X Z : Type} [MeasurableSpace X] [MeasurableSpace Z]
  {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure Z} [IsFiniteMeasure ν]
variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [MeasurableSpace J] [MeasurableSingletonClass J] [Fintype J] {d : ℕ}

structure KernelAtlas (J E X : Type) [MeasurableSpace J] [MeasurableSpace E]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace X] (d : ℕ) where
  v : Fin d → E
  L : Fin d → E →ₗ[ℝ] ℝ
  unit : ∀ i, ‖v i‖ ≤ 1
  tangent : ∀ i k, i ≠ k → L i (v k) = 0
  y : J → X → E
  my : Measurable (Function.uncurry y)
  zero : ∀ i a q, L i (y a q) = 0
  p : Fin d → J → X → ℝ
  mp : ∀ i, Measurable (Function.uncurry (p i))
  bounds : ∀ i a x, p i a x ∈ Icc 0 1

def KernelAtlas.kernel (A : KernelAtlas J E X d) (f : J → E → ℝ) (x y : X) :=
  ∑ a, f a (A.y a y + ∑ i, A.p i a x • A.v i)

def KernelAtlas.Regular (A : KernelAtlas J E X d) (f : J → E → ℝ) : Prop :=
  (∀ a, ContDiff ℝ d (f a)) ∧ (∀ i a t, A.L i t = 0 → f a t = 0)

theorem KernelAtlas.resolve {A : KernelAtlas J E X d}
    {κ : Type*} [Countable κ] (b : HilbertBasis κ ℝ (Lp ℝ 2 μ))
    {f : J → E → ℝ} (h : A.Regular f) {B : ℝ} (p : 0 ≤ B)
    (bound : ∀ a x, ‖iteratedFDeriv ℝ d (f a) x‖ ≤ B) :
    Resolved μ (A.kernel f) ((Fintype.card J : ℝ) * (scale μ * (scale μ * B))) := by
  have t := Box.coordinates Finset.univ A.v A.L (fun i _ => A.unit i)
    (fun i _ k _ => A.tangent i k) (measurable_id (α := J)) A.my (fun i _ => A.zero i)
    A.p (fun i _ => A.mp i) (fun i _ => A.bounds i)
    (f := f) (by simpa using h.1) (fun i _ => h.2 i) p (by rw [Finset.card_univ,Fintype.card_fin]; exact bound)
  exact t.sum b

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace J] [MeasurableSingletonClass J] in
theorem compact_bound {f : J → E → ℝ} (h : ∀ a, ContDiff ℝ d (f a))
    (c : ∀ a, HasCompactSupport (f a)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ a x, ‖iteratedFDeriv ℝ d (f a) x‖ ≤ B := by
  have r (a : J) : ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ d (f a) x‖ ≤ C := by
    have l := ((c a).iteratedFDeriv (𝕜 := ℝ) d).isCompact_range
      ((h a).continuous_iteratedFDeriv le_rfl)
    obtain ⟨C,hC⟩ := l.exists_bound_of_continuousOn continuousOn_id
    exact ⟨C,fun x => hC _ (mem_range_self x)⟩
  choose C hC using r
  obtain ⟨B,b⟩ := Finite.exists_le C
  exact ⟨max 0 B,le_max_left _ _,fun a x => (hC a x).trans ((b a).trans (le_max_right _ _))⟩

theorem KernelAtlas.compact {A : KernelAtlas J E X d}
    {κ : Type*} [Countable κ] (b : HilbertBasis κ ℝ (Lp ℝ 2 μ))
    {f : J → E → ℝ} (h : A.Regular f) (c : ∀ a, HasCompactSupport (f a)) :
    ∃ C, Resolved μ (A.kernel f) C := by
  obtain ⟨B,p,u⟩ := compact_bound h.1 c
  exact ⟨_, A.resolve b h p u⟩

def KernelAtlas.parametrix (A : KernelAtlas J E X d)
    {κ : Type} [Countable κ] {k : ℕ} (L : κ → ℝ)
    (b : HilbertBasis (Fin k ⊕ κ) ℝ (Lp ℝ 2 μ))
    (f r : ℝ → J → E → ℝ) {B : ℝ} (p : 0 ≤ B)
    (h : ∀ t ∈ Ioc (0:ℝ) 1, A.Regular (f t) ∧ ∀ a, HasCompactSupport (f t a))
    (g : ∀ t ∈ Ioo (0:ℝ) 1, A.Regular (r t) ∧
        ∀ a x, ‖iteratedFDeriv ℝ d (r t a) x‖ ≤ B)
    (init : ∀ i, Tendsto (fun t => entry (A.kernel (f t)) (b i)) (𝓝[>] 0) (𝓝 1))
    (ode : ∀ t ∈ Ioc (0:ℝ) 1, ∀ i, HasDerivAt (fun u => entry (A.kernel (f u)) (b i))
      (entry (A.kernel (r t)) (b i) - spectrum k L i * entry (A.kernel (f t)) (b i)) t) :
    Parametrix μ k L where
  K t := A.kernel (f t)
  R t := A.kernel (r t)
  b := b
  C := (Fintype.card J : ℝ) * (scale μ * (scale μ * B))
  init := init
  ode := ode
  diagonal t ht := A.compact b (h t ht).1 (h t ht).2
  residual t ht := A.resolve b (g t ht).1 p (g t ht).2

end

end TraceBalance
end
