module

public import Math.Library.Analysis.InitialHeat
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Initial heat mass from normal coordinates

In dimension 2m the dilation by the square root of time cancels t⁻ᵐ.
After normalization by πᵐ, dominated convergence recovers the initial
value. For kernels on a finite collection of copies we use measurable
sheets with a bounded weighted amplitude. Only the rows need continuity
at their centres. Sheets leading to a different fibre can be discarded
in the limit when their coefficient of order zero vanishes.

The chart measures, phase and centre values are geometric hypotheses.
No asymptotic integral estimates are assumed.

Chen Yanxi (@yxchen-leo) and OpenAI Codex (gpt-6.3-astra).
-/

open Set Filter Topology MeasureTheory
noncomputable section
namespace TraceBalance

/-! ## Euclidean dilations in even dimension -/

section
variable {m : ℕ}

abbrev TangentSpaceR (m : ℕ) := EuclideanSpace ℝ (Fin (2*m))

def gauss (t : ℝ) (v : TangentSpaceR m) := (Real.pi*t)⁻¹^m * Real.exp (-t⁻¹ * ‖v‖^2)

theorem gauss_pos {t : ℝ} (ht : 0 < t) (v : TangentSpaceR m) : 0 < gauss t v := by
  unfold gauss
  positivity

theorem gauss_continuous (t : ℝ) : Continuous (gauss (m := m) t) := by
  unfold gauss
  fun_prop

theorem gauss_mass {t : ℝ} (ht : 0 < t) : (∫ v : TangentSpaceR m, gauss t v) = 1 := by
  have b : (↑(Module.finrank ℝ (TangentSpaceR m)) / 2 : ℝ) = m := by
    simp only [TangentSpaceR, finrank_euclideanSpace, Fintype.card_fin, Nat.cast_mul,
      Nat.cast_ofNat]
    ring
  have p : Real.pi * t ≠ 0 := by positivity
  unfold gauss
  rw [integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm (inv_pos.mpr ht),
    b, Real.rpow_natCast, div_inv_eq_mul, ← mul_pow, inv_mul_cancel₀ p, one_pow]

theorem gauss_integrable {t : ℝ} (ht : 0 < t) : Integrable (gauss (m := m) t) := by
  by_contra h
  exact zero_ne_one ((integral_undef h).symm.trans (gauss_mass ht))

theorem gauss_scale {t : ℝ} (ht : 0 < t) (v : TangentSpaceR m) :
    gauss t (Real.sqrt t • v) = (t^m)⁻¹ * gauss 1 v := by
  have hn : -t⁻¹ * ‖Real.sqrt t • v‖^2 = -(‖v‖^2) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, Real.sq_sqrt ht.le, neg_mul, ← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]
  simp only [gauss, hn, inv_one, mul_one, neg_one_mul, mul_inv, mul_pow, inv_pow]
  ring

theorem gauss_change {t : ℝ} (ht : 0 < t) (f : TangentSpaceR m → ℝ) :
    (∫ v, gauss t v * f v) = ∫ v, gauss 1 v * f (Real.sqrt t • v) := by
  have g := Measure.integral_comp_smul_of_nonneg volume (fun v => gauss t v * f v)
    (Real.sqrt t) (hR := Real.sqrt_nonneg _)
  have e : Real.sqrt t ^ (Module.finrank ℝ (TangentSpaceR m)) = t^m := by
    rw [finrank_euclideanSpace, Fintype.card_fin, pow_mul, Real.sq_sqrt ht.le]
  simp only [gauss_scale ht, mul_assoc, integral_const_mul, e, smul_eq_mul] at g
  exact mul_left_cancel₀ (inv_ne_zero (pow_ne_zero _ ht.ne')) g.symm

theorem gauss_zoom (v : TangentSpaceR m) :
    Tendsto (fun t : ℝ => Real.sqrt t • v) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto Real.sqrt (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousWithinAt (s := Ioi (0:ℝ)) (x := 0)).tendsto
  simpa using h.smul (tendsto_const_nhds (x := v))

theorem gauss_weighted {t : ℝ} (ht : 0 < t) {f : TangentSpaceR m → ℝ} (hf : Measurable f)
    {B : ℝ} (h : ∀ v, |f v| ≤ B) : Integrable (fun v => gauss t v * f v) := by
  refine ((gauss_integrable ht).mul_const B).mono'
    (((gauss_continuous t).measurable.mul hf).aestronglyMeasurable) ?_
  filter_upwards with v
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gauss_pos ht v)]
  exact mul_le_mul_of_nonneg_left (h v) (gauss_pos ht v).le

theorem gauss_bound {t : ℝ} (ht : 0 < t) {f : TangentSpaceR m → ℝ} (hf : Measurable f)
    {B : ℝ} (h : ∀ v, |f v| ≤ B) : (∫ v, gauss t v * |f v|) ≤ B := by
  have a : Integrable (fun v => gauss t v * |f v|) :=
    gauss_weighted ht (continuous_abs.measurable.comp hf) (B := B) (fun v => by simpa using h v)
  have e := integral_mono a ((gauss_integrable ht).mul_const B)
    (fun v => mul_le_mul_of_nonneg_left (h v) (gauss_pos ht v).le)
  rwa [integral_mul_const, gauss_mass ht, one_mul] at e

theorem gauss_limit {f : ℝ → TangentSpaceR m → ℝ} {B c : ℝ}
    (hf : ∀ t ∈ Ioc (0:ℝ) 1, Measurable (f t))
    (hb : ∀ t ∈ Ioc (0:ℝ) 1, ∀ v, |f t v| ≤ B)
    (hc : ∀ v, Tendsto (fun t => f t (Real.sqrt t • v)) (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun t => ∫ v, gauss t v * f t v) (𝓝[>] 0) (𝓝 c) := by
  have h : Tendsto (fun t => ∫ v, gauss 1 v * f t (Real.sqrt t • v))
      (𝓝[>] 0) (𝓝 (∫ v : TangentSpaceR m, gauss 1 v * c)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun v => gauss 1 v * B)
    · filter_upwards [small_window] with t ht
      exact ((gauss_continuous 1).measurable.mul
        ((hf t ht).comp ((continuous_const (y := Real.sqrt t) |>.smul (continuous_id (X := TangentSpaceR m))).measurable))).aestronglyMeasurable
    · filter_upwards [small_window] with t ht
      filter_upwards with v
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gauss_pos zero_lt_one v)]
      exact mul_le_mul_of_nonneg_left (hb t ht _) (gauss_pos zero_lt_one v).le
    · exact (gauss_integrable zero_lt_one).mul_const B
    · exact .of_forall fun v => (hc v).const_mul _
  rw [integral_mul_const, gauss_mass zero_lt_one, one_mul] at h
  apply h.congr'
  filter_upwards [small_window] with t ht
  exact (gauss_change ht.1 (f t)).symm

end

/-! ## Finite coefficient expansions -/

section
variable {m : ℕ}

def profile {N : ℕ} (a : Fin (N+1) → TangentSpaceR m → ℝ)
    (t : ℝ) (v : TangentSpaceR m) :=
  ∑ j, t^j.val * a j v

theorem profile_measurable {N : ℕ} {a : Fin (N+1) → TangentSpaceR m → ℝ}
    (ha : ∀ j, Measurable (a j)) (t : ℝ) : Measurable (profile a t) := by
  exact Finset.measurable_sum _ fun j _ => measurable_const.mul (ha j)

theorem profile_bound {N : ℕ} {a : Fin (N+1) → TangentSpaceR m → ℝ}
    {B : ℝ} (ha : ∀ j v, |a j v| ≤ B) {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1)
    (v : TangentSpaceR m) : |profile a t v| ≤ (N+1 : ℝ) * B := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have b (j : Fin (N+1)) : |t^j.val * a j v| ≤ B := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg ht.1.le _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ ht.1.le ht.2)).trans (ha j v)
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => b j)

theorem profile_limit {N : ℕ} {a : Fin (N+1) → TangentSpaceR m → ℝ}
    (ha : ∀ j, ContinuousAt (a j) 0) (v : TangentSpaceR m) :
    Tendsto (fun t => profile a t (Real.sqrt t • v)) (𝓝[>] 0) (𝓝 (a 0 0)) := by
  have c : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have g : Tendsto (fun t => profile a t (Real.sqrt t • v)) (𝓝[>] 0)
      (𝓝 (∑ j : Fin (N+1), (0:ℝ)^j.val * a j 0)) :=
    tendsto_finsetSum _ (fun j _ => (c.pow j.val).mul ((ha j).tendsto.comp (gauss_zoom v)))
  rwa [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _) (fun j _ hj => by
    rw [zero_pow (show j.val ≠ 0 from fun h => hj (Fin.ext h)), zero_mul]),
    Fin.val_zero, pow_zero, one_mul] at g

end

/-! ## Local coordinates and a finite collection of sheets -/

section
variable {m : ℕ}
variable {X : Type} [MeasurableSpace X] {μ : Measure X}
  {N l : ℕ} {B : ℝ} {K : ℝ → X → ℝ}

structure NormalVolume (μ : Measure X) (K : ℝ → X → ℝ) (m N l : ℕ) (B : ℝ) where
  U : Set X
  param : Fin l → TangentSpaceR m → X
  meas : ∀ i, Measurable (param i)
  ρ : Fin l → TangentSpaceR m → ℝ
  positive : ∀ i v, 0 ≤ ρ i v
  charts : ∀ g : X → ℝ, Measurable g → (∀ x ∉ U, g x = 0) →
    (∃ C : ℝ, ∀ x, ‖g x‖ ≤ C) →
    (∫ x, g x ∂μ) = ∑ i, ∫ v, ρ i v * g (param i v)
  localize : ∀ t ∈ Ioc (0:ℝ) 1, ∀ x ∉ U, K t x = 0
  a : Fin l → Fin (N+1) → TangentSpaceR m → ℝ
  ma : ∀ i j, Measurable (a i j)
  bound : ∀ i j v, |a i j v| ≤ B
  model : ∀ t ∈ Ioc (0:ℝ) 1, ∀ i v,
    ρ i v * K t (param i v) = gauss t v * profile (a i) t v

def NormalVolume.Start [TopologicalSpace X] (V : NormalVolume μ K m N l B)
    (x : X) : Prop :=
  (∀ i j, ContinuousAt (V.a i j) 0) ∧ (∑ i, V.a i 0 0) = 1 ∧
  ∀ i, V.a i 0 0 = 0 ∨ (ContinuousAt (V.param i) 0 ∧ V.param i 0 = x)

theorem NormalVolume.mass [TopologicalSpace X] (V : NormalVolume μ K m N l B)
    {x : X} (h : V.Start x) (hK : ∀ t ∈ Ioc (0:ℝ) 1,
      Measurable (K t) ∧ ∃ C : ℝ, ∀ y, ‖K t y‖ ≤ C) :
    Tendsto (fun t => ∫ y, K t y ∂μ) (𝓝[>] 0) (𝓝 1) := by
  have a : Tendsto (fun t => ∑ i, ∫ v, gauss t v * profile (V.a i) t v) (𝓝[>] 0)
      (𝓝 (∑ i, V.a i 0 0)) := by
    refine tendsto_finsetSum _ (fun i _ => gauss_limit (B := (N+1 : ℝ)*B)
      (fun t _ => profile_measurable (V.ma i) t)
      (fun _ ht => profile_bound (V.bound i) ht) (profile_limit (h.1 i)))
  rw [h.2.1] at a
  apply a.congr'
  filter_upwards [small_window] with t ht
  rw [V.charts _ (hK t ht).1 (V.localize t ht) (hK t ht).2]
  simp_rw [V.model _ ht]

theorem NormalVolume.absolute (V : NormalVolume μ K m N l B)
    {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) (hK : Measurable (K t) ∧ ∃ C : ℝ, ∀ y, ‖K t y‖ ≤ C)
    {g : X → ℝ} (mg : Measurable g) (bg : ∀ y, |g y| ≤ 1) :
    (∫ y, |K t y| * g y ∂μ) =
      ∑ i, ∫ v, gauss t v * (|profile (V.a i) t v| * g (V.param i v)) := by
  obtain ⟨hm,C,hc⟩ := hK
  have h : ∀ y, ‖|K t y| * g y‖ ≤ C := by
    intro y
    rw [Real.norm_eq_abs, abs_mul, abs_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (bg y)).trans (by simpa using hc y)
  rw [V.charts (fun y => |K t y| * g y) ((continuous_abs.measurable.comp hm).mul mg)
    (fun y hy => by rw [V.localize _ ht _ hy, abs_zero, zero_mul]) ⟨C,h⟩]
  refine Finset.sum_congr rfl fun i _ => integral_congr_ae (.of_forall fun v => ?_)
  have e := congrArg abs (V.model _ ht i v)
  rw [abs_mul, abs_of_nonneg (V.positive i v), abs_mul, abs_of_pos (gauss_pos ht.1 v)] at e
  simp only [← mul_assoc, e]

theorem NormalVolume.estimate (V : NormalVolume μ K m N l B)
    {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) (hK : Measurable (K t) ∧ ∃ C : ℝ, ∀ y, ‖K t y‖ ≤ C) :
    (∫ y, |K t y| ∂μ) ≤ l * ((N+1 : ℝ) * B) := by
  have h := V.absolute ht hK (g := fun _ => 1) measurable_const (by simp)
  simp only [mul_one] at h
  rw [h]
  have e := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    gauss_bound ht.1 (profile_measurable (V.ma i) t) (profile_bound (V.bound i) ht))
  simpa using e

theorem NormalVolume.zoom_out [TopologicalSpace X] (V : NormalVolume μ K m N l B)
    {x : X} (h : V.Start x) {g : X → ℝ} (bg : ∀ y, |g y| ≤ 1)
    (z : ∀ᶠ y in 𝓝 x, g y = 0) (i : Fin l) (v : TangentSpaceR m) :
    Tendsto (fun t => |profile (V.a i) t (Real.sqrt t • v)| * g (V.param i (Real.sqrt t • v)))
      (𝓝[>] 0) (𝓝 0) := by
  rcases h.2.2 i with hi|⟨hp,he⟩
  · have e := profile_limit (h.1 i) v
    rw [hi] at e
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    refine squeeze_zero' (.of_forall fun t => abs_nonneg _) ?_
      ((tendsto_zero_iff_abs_tendsto_zero _).mp e)
    filter_upwards with t
    simp only [Function.comp_apply, abs_mul, abs_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (bg _)
  · have d := hp.tendsto.comp (gauss_zoom v)
    rw [he] at d
    apply tendsto_const_nhds.congr'
    filter_upwards [d.eventually z] with t ht
    exact (mul_eq_zero_of_right _ ht).symm

theorem NormalVolume.outside [TopologicalSpace X] (V : NormalVolume μ K m N l B)
    {x : X} (h : V.Start x) (hK : ∀ t ∈ Ioc (0:ℝ) 1,
      Measurable (K t) ∧ ∃ C : ℝ, ∀ y, ‖K t y‖ ≤ C)
    {g : X → ℝ} (mg : Measurable g) (bg : ∀ y, |g y| ≤ 1)
    (z : ∀ᶠ y in 𝓝 x, g y = 0) :
    Tendsto (fun t => ∫ y, |K t y| * g y ∂μ) (𝓝[>] 0) (𝓝 0) := by
  have lim (i : Fin l) : Tendsto (fun t => ∫ v, gauss t v *
      (|profile (V.a i) t v| * g (V.param i v))) (𝓝[>] 0) (𝓝 0) := by
    apply gauss_limit (B := (N+1 : ℝ)*B)
      (fun t _ => (continuous_abs.measurable.comp (profile_measurable (V.ma i) t)).mul
        (mg.comp (V.meas i))) _ (V.zoom_out h bg z i)
    intro t ht v
    simp only [Pi.mul_apply, Function.comp_apply, abs_mul, abs_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (bg _)).trans (profile_bound (V.bound i) ht v)
  have q := tendsto_finsetSum Finset.univ fun i _ => lim i
  rw [Finset.sum_const_zero] at q
  apply q.congr'
  filter_upwards [small_window] with t ht
  exact (V.absolute ht (hK _ ht) mg bg).symm

theorem NormalVolume.tails [TopologicalSpace X] (V : NormalVolume μ K m N l B)
    {x : X} (h : V.Start x) (hK : ∀ t ∈ Ioc (0:ℝ) 1,
      Measurable (K t) ∧ ∃ C : ℝ, ∀ y, ‖K t y‖ ≤ C)
    (U : Set X) (hu : U ∈ 𝓝 x) (mu : MeasurableSet U) :
    Tendsto (fun t => ∫ y in Uᶜ, |K t y| ∂μ) (𝓝[>] 0) (𝓝 0) := by
  let g := Uᶜ.indicator (fun _ : X => (1:ℝ))
  have mg : Measurable g := measurable_const.indicator mu.compl
  have bg (y) : |g y| ≤ 1 := by
    by_cases hy : y ∈ U <;> simp [g, hy]
  have z : ∀ᶠ y in 𝓝 x, g y = 0 := by
    filter_upwards [hu] with y hy
    simp [g, hy]
  apply (V.outside h hK mg bg z).congr'
  filter_upwards with t
  rw [← integral_indicator mu.compl]
  refine integral_congr_ae (.of_forall fun y => ?_)
  by_cases hy : y ∈ U <;> simp [g, hy]

end

/-! ## Uniform bounds in the two variables -/

section
variable {m : ℕ}
variable {X : Type} [MeasurableSpace X] [TopologicalSpace X] {μ : Measure X}
  {N l : ℕ} {B : ℝ} {K : ℝ → X → X → ℝ}

omit [TopologicalSpace X] in
theorem Controlled.rowAt (h : Controlled K) (x : X) (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) :
    Measurable (K t x) ∧ ∃ C : ℝ, ∀ y, ‖K t x y‖ ≤ C := by
  obtain ⟨m,C,b⟩ := h t ht.1
  exact ⟨m.comp (measurable_const.prodMk measurable_id), C,
    b t (mem_of_mem_nhds (window_mem ht.1)) x⟩

omit [TopologicalSpace X] in
theorem Controlled.colAt (h : Controlled K) (y : X) (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) :
    Measurable (fun x => K t x y) ∧ ∃ C : ℝ, ∀ x, ‖K t x y‖ ≤ C := by
  obtain ⟨m,C,b⟩ := h t ht.1
  exact ⟨m.comp (measurable_id.prodMk measurable_const), C,
    fun x => b t (mem_of_mem_nhds (window_mem ht.1)) x y⟩

structure VolumeData (μ : Measure X) (K : ℝ → X → X → ℝ) (m N l : ℕ) (B : ℝ) : Prop where
  pos : 0 ≤ B
  rows : ∀ᵐ x ∂μ, ∃ V : NormalVolume μ (fun t => K t x) m N l B, V.Start x
  columns : ∀ᵐ y ∂μ, Nonempty (NormalVolume μ (fun t x => K t x y) m N l B)

theorem VolumeData.concentrates (V : VolumeData μ K m N l B) (h : Controlled K) :
    Concentrates μ K (l * ((N+1 : ℝ)*B)) := by
  have r : ∀ᵐ x ∂μ, ∀ t ∈ Ioc (0:ℝ) 1, (∫ y, |K t x y| ∂μ) ≤ l * ((N+1 : ℝ)*B) := by
    filter_upwards [V.rows] with x hx
    obtain ⟨A,_⟩ := hx
    exact fun t ht => A.estimate ht (h.rowAt x t ht)
  refine ⟨fun t ht => ?_,r,?_,?_⟩
  · obtain ⟨mK,C,b⟩ := h t ht.1
    have bp := V.pos
    refine ⟨by positivity,mK,⟨C,b t (mem_of_mem_nhds (window_mem ht.1))⟩,
      r.mono (fun _ g => g t ht),?_⟩
    filter_upwards [V.columns] with y hy
    exact hy.some.estimate ht (h.colAt y t ht)
  · filter_upwards [V.rows] with x hx
    obtain ⟨A,p⟩ := hx
    exact A.mass p (h.rowAt x)
  · filter_upwards [V.rows] with x hx
    obtain ⟨A,p⟩ := hx
    exact A.tails p (h.rowAt x)

end

/-! ## The measure identity and the square of the radius -/

section
variable {m : ℕ}
variable {X : Type} [MeasurableSpace X] {μ : Measure X}
  {N l : ℕ} {B : ℝ} {K : ℝ → X → ℝ}

structure Sheets (μ : Measure X) (m l : ℕ) where
  U : Set X
  param : Fin l → TangentSpaceR m → X
  meas : ∀ i, Measurable (param i)
  ρ : Fin l → TangentSpaceR m → ℝ
  density : ∀ i, Measurable (ρ i)
  positive : ∀ i v, 0 ≤ ρ i v
  eqn : μ.restrict U = Measure.sum (fun i =>
    Measure.map (param i) (volume.withDensity (fun v => ENNReal.ofReal (ρ i v))))

theorem Sheets.charts [IsFiniteMeasure μ] (S : Sheets μ m l) (g : X → ℝ) (h : Measurable g)
    (hg : ∀ x ∉ S.U, g x = 0) (b : ∃ C : ℝ, ∀ x, ‖g x‖ ≤ C) :
    (∫ x, g x ∂μ) = ∑ i, ∫ v, S.ρ i v * g (S.param i v) := by
  obtain ⟨C,hC⟩ := b
  have a : Integrable g (μ.restrict S.U) :=
    Integrable.of_bound h.aestronglyMeasurable C (.of_forall hC)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hg, S.eqn]
  rw [S.eqn] at a
  rw [integral_sum_measure a, tsum_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_map (S.meas i).aemeasurable h.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (S.density i).ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top) _]
  simp only [ENNReal.toReal_ofReal (S.positive i _), smul_eq_mul]

def shortTime (m : ℕ) (σ : X → ℝ) (f : Fin (N+1) → X → ℝ) (t : ℝ) (x : X) :=
  t⁻¹^m * Real.exp (-t⁻¹ * σ x) * (∑ j, t^j.val * f j x)

def Sheets.weighted (S : Sheets μ m l) (f : Fin (N+1) → X → ℝ) (i : Fin l)
    (j : Fin (N+1)) (v : TangentSpaceR m) := Real.pi ^ m * S.ρ i v * f j (S.param i v)

theorem Sheets.factor (S : Sheets μ m l) (σ : X → ℝ)
    (f : Fin (N+1) → X → ℝ) (i : Fin l) (v : TangentSpaceR m)
    (q : S.ρ i v ≠ 0 → (∃ j, f j (S.param i v) ≠ 0) → σ (S.param i v) = ‖v‖ ^ 2)
    (t : ℝ) :
    S.ρ i v * shortTime m σ f t (S.param i v) =
      gauss t v * profile (S.weighted f i) t v := by
  by_cases h : S.ρ i v = 0
  · simp [h, profile, weighted]
  by_cases g : ∃ j, f j (S.param i v) ≠ 0
  · have e : Real.pi⁻¹^m * Real.pi^m = 1 :=
      by rw [← mul_pow, inv_mul_cancel₀ Real.pi_ne_zero, one_pow]
    simp only [shortTime, gauss, profile, weighted, q h g, Finset.mul_sum, mul_inv, mul_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    linear_combination
      -(t⁻¹^m * Real.exp (-t⁻¹ * ‖v‖ ^ 2) * t^j.val * S.ρ i v * f j (S.param i v)) * e
  · push Not at g
    simp [profile, shortTime, weighted, g]

structure RadiusLaw (μ : Measure X) (m l : ℕ) (σ : X → ℝ)
    (f : Fin (N+1) → X → ℝ) (B : ℝ) where
  S : Sheets μ m l
  support : ∀ j x, x ∉ S.U → f j x = 0
  squared : ∀ i v, S.ρ i v ≠ 0 → (∃ j, f j (S.param i v) ≠ 0) → σ (S.param i v) = ‖v‖^2
  measurable : ∀ i j, Measurable (S.weighted f i j)
  bound : ∀ i j v, |S.weighted f i j v| ≤ B

def RadiusLaw.localVolume [IsFiniteMeasure μ] {σ : X → ℝ}
    {f : Fin (N+1) → X → ℝ} (r : RadiusLaw μ m l σ f B) :
    NormalVolume μ (shortTime m σ f) m N l B where
  U := r.S.U
  param := r.S.param
  meas := r.S.meas
  ρ := r.S.ρ
  positive := r.S.positive
  charts := r.S.charts
  localize := by
    intro t _ y hy
    simp [shortTime, fun j => r.support j y hy]
  a := r.S.weighted f
  ma := r.measurable
  bound := r.bound
  model := fun t _ i v => r.S.factor σ f i v (r.squared i v) t

def RadiusLaw.Centred [TopologicalSpace X] {σ : X → ℝ}
    {f : Fin (N+1) → X → ℝ} (r : RadiusLaw μ m l σ f B) (x : X) : Prop :=
  (∀ i j, ContinuousAt (r.S.weighted f i j) 0) ∧
    (∑ i, r.S.weighted f i 0 0) = 1 ∧
    ∀ i, r.S.weighted f i 0 0 = 0 ∨
      (ContinuousAt (r.S.param i) 0 ∧ r.S.param i 0 = x)

end

/-! ## Data for a kernel -/

section
variable {m : ℕ}
variable {X : Type} [MeasurableSpace X] [TopologicalSpace X]
  {μ : Measure X} {N l : ℕ} {B : ℝ} {K : ℝ → X → X → ℝ}

structure NormalMeasure (μ : Measure X) (K : ℝ → X → X → ℝ) (m N l : ℕ) (B : ℝ) where
  positive : 0 ≤ B
  σ : X → X → ℝ
  a : Fin (N+1) → X → X → ℝ
  formula : ∀ t x y, K t x y = shortTime m (σ x) (fun j => a j x) t y
  row : ∀ᵐ x ∂μ, ∃ r : RadiusLaw μ m l (σ x) (fun j => a j x) B, r.Centred x
  col : ∀ᵐ y ∂μ, Nonempty (RadiusLaw μ m l (fun x => σ x y) (fun j x => a j x y) B)

theorem NormalMeasure.volumeData [IsFiniteMeasure μ] (H : NormalMeasure μ K m N l B) :
    VolumeData μ K m N l B := by
  refine ⟨H.positive,?_,?_⟩
  · filter_upwards [H.row] with x hx
    obtain ⟨r,p⟩ := hx
    have h : (fun t => K t x) = shortTime m (H.σ x) (fun j => H.a j x) :=
      funext fun t => funext (H.formula t x)
    rw [h]
    exact ⟨r.localVolume,p⟩
  · filter_upwards [H.col] with y hy
    have h : (fun t x => K t x y) = shortTime m (fun x => H.σ x y) (fun j x => H.a j x y) :=
      funext fun t => funext fun x => H.formula t x y
    rw [h]
    exact ⟨hy.some.localVolume⟩

theorem NormalMeasure.concentrates [IsFiniteMeasure μ] (H : NormalMeasure μ K m N l B)
    (h : Controlled K) : Concentrates μ K (l * ((N+1 : ℝ)*B)) :=
  H.volumeData.concentrates h

end

end TraceBalance
end
