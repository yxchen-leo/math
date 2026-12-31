module

public import Math.Library.Analysis.HeatExpansion
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.Module

@[expose] public section

/-!
# Solving smooth transport equations on radial charts

The radial field may keep extra parameters fixed. We solve the Euler
equation at each positive integer order by integration. At order zero,
a second averaging formula solves the equation after subtraction of the
value at the centre. This gives the scalar exponential factor for a
lower order term vanishing at the centre. All smoothness and derivative
claims include the centre. The argument takes values in a real Banach
space.

Chen Yanxi (@yxchen-leo) and OpenAI Codex (gpt-6.3-astra).
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff
noncomputable section
namespace TraceBalance

/-! ## Smooth integration in a parameter -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

def fibreD (f : E × ℝ → F) (p : E × ℝ) :=
  (fderiv ℝ f p).comp (ContinuousLinearMap.inl ℝ E ℝ)

theorem fibreD_smooth {f : E × ℝ → F} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fibreD f) :=
  (contDiff_infty_iff_fderiv.mp hf).2.clm_comp contDiff_const

theorem fibreD_deriv {f : E × ℝ → F} (hf : ContDiff ℝ ∞ f) (x : E) (t : ℝ) :
    HasFDerivAt (fun y => f (y,t)) (fibreD f (x,t)) x :=
  ((contDiff_infty_iff_fderiv.mp hf).1 _).hasFDerivAt.comp x
    (hasFDerivAt_prodMk_left x t)

end

/-! ## Integration on a closed interval -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [ProperSpace E] [CompleteSpace F]

omit [CompleteSpace F] in
theorem integrate_deriv {f : E × ℝ → F} (hf : ContDiff ℝ ∞ f) (x : E) (a b : ℝ) :
    HasFDerivAt (fun y => ∫ t in a..b, f (y,t))
      (∫ t in a..b, fibreD f (x,t)) x := by
  obtain ⟨C, hC⟩ := ((isCompact_closedBall x 1).prod (isCompact_uIcc (a := a) (b := b))).exists_bound_of_continuousOn
    (fibreD_smooth hf).continuous.continuousOn
  have h (y : E) : Continuous (fun t => f (y,t)) :=
    hf.continuous.comp (continuous_const.prodMk continuous_id)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le'' (F := fun y t => f (y,t))
    (F' := fun y t => fibreD f (y,t)) (bound := fun _ => C)
    (Metric.closedBall_mem_nhds x zero_lt_one)
    (.of_forall fun y => (h y).aestronglyMeasurable) ((h x).intervalIntegrable _ _) ?_ ?_
    (intervalIntegrable_const) (.of_forall fun t y _ => fibreD_deriv hf y t)
  · exact ((fibreD_smooth hf).continuous.comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    exact fun y hy => hC (y,t) ⟨hy, uIoc_subset_uIcc ht⟩

theorem integrate_smooth {f : E × ℝ → F} (hf : ContDiff ℝ ∞ f) (a b : ℝ) :
    ContDiff ℝ ∞ (fun y => ∫ t in a..b, f (y,t)) := by
  apply contDiff_infty.mpr
  intro k
  induction k generalizing F with
  | zero =>
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr
      (fun x => (integrate_deriv hf x a b).continuousAt))
  | succ k ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (integrate_deriv hf x a b).differentiableAt, by simp, ?_⟩
    have h : fderiv ℝ (fun y => ∫ t in a..b, f (y,t)) = fun y => ∫ t in a..b, fibreD f (y,t) :=
      funext fun y => (integrate_deriv hf y a b).fderiv
    rw [h]
    exact ih (fibreD_smooth hf)

end

/-! ## The radial action -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

structure Radial (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  v : E → E
  smooth : ContDiff ℝ ∞ v
  scale : ∀ x (t : ℝ), v (x + (t - 1) • v x) = t • v x

def Radial.ofProjection (P : E →L[ℝ] E) (h : ∀ x, P (P x) = P x) (c : E) :
    Radial E where
  v x := P (x - c)
  smooth := P.contDiff.comp (contDiff_id.sub contDiff_const)
  scale x t := by
    rw [add_sub_right_comm, map_add, map_smul, h]
    module

def Radial.ray (R : Radial E) (x : E) (t : ℝ) := x + (t - 1) • R.v x

theorem Radial.one (R : Radial E) (x : E) : R.ray x 1 = x := by
  simp [ray]

theorem Radial.action (R : Radial E) (x : E) (s t : ℝ) :
    R.ray (R.ray x t) s = R.ray x (s * t) := by
  simp only [ray, R.scale]
  module

theorem Radial.regular (R : Radial E) :
    ContDiff ℝ ∞ (fun p : E × ℝ => R.ray p.1 p.2) :=
  contDiff_fst.add ((contDiff_snd.sub contDiff_const).smul (R.smooth.comp contDiff_fst))

theorem Radial.deriv (R : Radial E) (x : E) (t : ℝ) :
    HasDerivAt (R.ray x) (R.v x) t := by
  unfold ray
  simpa only [one_smul] using ((((hasDerivAt_id' t).sub_const 1).smul_const (R.v x)).const_add x)

end

/-! ## Inverse of the Euler operator at positive orders -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

def Radial.solve (R : Radial E) (j : ℕ) (f : E → F) (x : E) :=
  ∫ t in (0 : ℝ)..1, t^j • f (R.ray x t)

theorem Radial.solve_smooth [ProperSpace E] [CompleteSpace F] (R : Radial E)
    (j : ℕ) {f : E → F} (h : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (R.solve j f) :=
  integrate_smooth (f := fun p : E × ℝ => p.2^j • f (R.ray p.1 p.2))
    ((contDiff_snd.pow j).smul (h.comp R.regular)) 0 1

theorem Radial.scaled (R : Radial E) (j : ℕ) (f : E → F) (x : E) (s : ℝ) :
    s^(j+1) • R.solve j f (R.ray x s) = ∫ t in (0 : ℝ)..s, t^j • f (R.ray x t) := by
  have h := intervalIntegral.smul_integral_comp_mul_right (a := 0) (b := 1)
    (fun t => t^j • f (R.ray x t)) s
  simp only [zero_mul, one_mul, mul_pow, mul_comm (_^j) (s^j), mul_smul,
    intervalIntegral.integral_smul] at h
  rw [← h, solve, pow_succ', mul_smul]
  simp_rw [R.action]

theorem Radial.integrated [CompleteSpace F] (R : Radial E) (j : ℕ) {f : E → F}
    (h : Continuous f) (x : E) :
    HasDerivAt (fun s : ℝ => s^(j+1) • R.solve j f (R.ray x s)) (f x) 1 := by
  have hv : Continuous (fun t : ℝ => t^j • f (R.ray x t)) :=
    (continuous_id.pow j).smul (h.comp (continuous_iff_continuousAt.mpr
      fun t => (R.deriv x t).continuousAt))
  have g := intervalIntegral.integral_hasDerivAt_right (hv.intervalIntegrable 0 1)
    hv.stronglyMeasurable.stronglyMeasurableAtFilter hv.continuousAt
  simp_rw [R.scaled]
  simpa only [R.one, one_pow, one_smul] using g

def Radial.euler (R : Radial E) (k : ℕ) (u : E → F) (x : E) :=
  fderiv ℝ u x (R.v x) + (k : ℝ) • u x

theorem Radial.right_inverse [ProperSpace E] [CompleteSpace F] (R : Radial E) (j : ℕ)
    {f : E → F} (h : ContDiff ℝ ∞ f) :
    R.euler (j+1) (R.solve j f) = f := by
  funext x
  have d := ((contDiff_infty_iff_fderiv.mp (R.solve_smooth j h)).1
    (R.ray x 1)).hasFDerivAt.comp_hasDerivAt 1 (R.deriv x 1)
  have e := (hasDerivAt_pow (j+1) (1 : ℝ)).smul d
  have h₁ := e.unique (R.integrated j h.continuous x)
  simpa only [Function.comp_apply, one_pow, one_smul, R.one, mul_one, euler] using h₁

theorem Radial.euler_smooth (R : Radial E) (k : ℕ) {u : E → F} (h : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (R.euler k u) :=
  ((contDiff_infty_iff_fderiv.mp h).2.clm_apply R.smooth).add (contDiff_const.smul h)

theorem Radial.weighted_deriv (R : Radial E) (j : ℕ) {u : E → F}
    (h : ContDiff ℝ ∞ u) (x : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => s^(j+1) • u (R.ray x s))
      (t^j • R.euler (j+1) u (R.ray x t)) t := by
  have d := ((contDiff_infty_iff_fderiv.mp h).1
    (R.ray x t)).hasFDerivAt.comp_hasDerivAt t (R.deriv x t)
  have e := (hasDerivAt_pow (j+1) t).smul d
  have v : R.v (R.ray x t) = t • R.v x := R.scale x t
  simp only [Function.comp_apply, Nat.add_sub_cancel, pow_succ] at e
  rw [euler, v, map_smul, smul_add, smul_smul, smul_smul, mul_comm (t^j) (↑(j+1 : ℕ) : ℝ)]
  exact e

theorem Radial.left_inverse [CompleteSpace F] (R : Radial E) (j : ℕ)
    {u : E → F} (h : ContDiff ℝ ∞ u) :
    R.solve j (R.euler (j+1) u) = u := by
  funext x
  have hv : Continuous (fun t : ℝ => t^j • R.euler (j+1) u (R.ray x t)) :=
    (continuous_id.pow j).smul ((R.euler_smooth (j+1) h).continuous.comp
      (continuous_iff_continuousAt.mpr fun t => (R.deriv x t).continuousAt))
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => R.weighted_deriv j h x t) (hv.intervalIntegrable 0 1)
  simpa only [R.one, one_pow, zero_pow (Nat.succ_ne_zero j), one_smul, zero_smul,
    sub_zero, solve] using e

end

/-! ## The order-zero primitive -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem Radial.along (R : Radial E) {f : E → F} (h : ContDiff ℝ ∞ f)
    (x : E) : HasDerivAt (fun t => f (R.ray x t)) (fderiv ℝ f x (R.v x)) 1 := by
  have d := ((contDiff_infty_iff_fderiv.mp h).1
    (R.ray x 1)).hasFDerivAt.comp_hasDerivAt 1 (R.deriv x 1)
  rw [R.one] at d
  exact d

theorem Radial.averagedD [CompleteSpace F] (R : Radial E) {f : E → F}
    (h : ContDiff ℝ ∞ f) (x : E) :
    R.solve 0 (fderiv ℝ f) x (R.v x) = f x - f (R.ray x 0) := by
  have h₁ := (contDiff_infty_iff_fderiv.mp h)
  have c : Continuous (fun t => fderiv ℝ f (R.ray x t)) := h₁.2.continuous.comp
    (continuous_iff_continuousAt.mpr fun t => (R.deriv x t).continuousAt)
  have h₂ : Continuous (fun t => fderiv ℝ f (R.ray x t) (R.v x)) :=
    c.clm_apply continuous_const
  have k := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => (h₁.1 _).hasFDerivAt.comp_hasDerivAt t (R.deriv x t))
    (h₂.intervalIntegrable 0 1)
  simp only [solve, pow_zero, one_smul]
  rw [ContinuousLinearMap.intervalIntegral_apply (c.intervalIntegrable _ _)]
  simpa only [Function.comp_apply, R.one] using k

def Radial.primitive (R : Radial E) (f : E → F) (x : E) :=
  R.solve 0 (R.solve 0 (fderiv ℝ f)) x (R.v x)

theorem Radial.primitive_smooth [ProperSpace E] [CompleteSpace F] (R : Radial E)
    {f : E → F} (h : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (R.primitive f) :=
  (R.solve_smooth 0 (R.solve_smooth 0 (contDiff_infty_iff_fderiv.mp h).2)).clm_apply R.smooth

theorem Radial.primitive_diag (R : Radial E) (f : E → F) (x : E) (hv : R.v x = 0) :
    R.primitive f x = 0 := by
  simp [primitive, hv]

theorem Radial.primitive_deriv [ProperSpace E] [CompleteSpace F] (R : Radial E)
    {f : E → F} (h : ContDiff ℝ ∞ f) (x : E) :
    fderiv ℝ (R.primitive f) x (R.v x) = f x - f (R.ray x 0) := by
  let H := R.solve 0 (fderiv ℝ f)
  let W := R.solve 0 H
  have a : ContDiff ℝ ∞ H := R.solve_smooth 0 (contDiff_infty_iff_fderiv.mp h).2
  have b : ContDiff ℝ ∞ W := R.solve_smooth 0 a
  have c : HasDerivAt (fun t => R.v (R.ray x t)) (R.v x) 1 := by
    simp only [ray, R.scale]
    simpa only [one_smul] using (hasDerivAt_id' (1 : ℝ)).smul_const (R.v x)
  have g := (R.along (R.primitive_smooth h) x).unique ((R.along b x).clm_apply c)
  rw [R.one] at g
  have e := congrArg (fun L : E →L[ℝ] F => L (R.v x)) (congrFun (R.right_inverse 0 a) x)
  rw [← R.averagedD h x, g]
  simpa [W, H, euler] using e

end

/-! ## Conjugation by a scalar and extension from the centre -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

def Radial.dress (R : Radial E) (d : E → ℝ) (f : E → F) (x : E) :=
  Real.exp (-R.primitive d x) • f x

def Radial.strip (R : Radial E) (d : E → ℝ) (f : E → F) (x : E) :=
  Real.exp (R.primitive d x) • f x

theorem Radial.cancel (R : Radial E) (d : E → ℝ) (f : E → F) (x : E) :
    R.dress d (R.strip d f) x = f x := by
  rw [dress, strip, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]

theorem Radial.strip_smooth [ProperSpace E] (R : Radial E) {d : E → ℝ}
    (hd : ContDiff ℝ ∞ d) {f : E → F} (h : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (R.strip d f) :=
  (R.primitive_smooth hd).exp.smul h

theorem Radial.dress_smooth [ProperSpace E] (R : Radial E) {d : E → ℝ}
    (hd : ContDiff ℝ ∞ d) {f : E → F} (h : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (R.dress d f) :=
  (R.primitive_smooth hd).neg.exp.smul h

theorem Radial.euler_dress [ProperSpace E] (R : Radial E) {d : E → ℝ}
    (hd : ContDiff ℝ ∞ d) {f : E → F} (h : ContDiff ℝ ∞ f)
    (k : ℕ) (x : E) (hc : d (R.ray x 0) = 0) :
    R.euler k (R.dress d f) x + d x • R.dress d f x = R.dress d (R.euler k f) x := by
  have a := (R.along (R.primitive_smooth hd) x).neg.exp
  simp only [R.primitive_deriv hd, hc, sub_zero, Pi.neg_apply, R.one] at a
  have b := (R.along (R.dress_smooth hd h) x).unique (a.smul (R.along h x))
  simp only [R.one] at b
  rw [euler, b, dress, dress, euler]
  module

theorem Radial.dress_center (R : Radial E) (d : E → ℝ) (f : E → F)
    (x : E) (hv : R.v x = 0) : R.dress d f x = f x := by
  rw [dress, R.primitive_diag _ _ hv, neg_zero, Real.exp_zero, one_smul]

def Radial.extend (R : Radial E) (b : E → F) (x : E) := b (R.ray x 0)

theorem Radial.extend_smooth (R : Radial E) {b : E → F} (h : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (R.extend b) :=
  h.comp (R.regular.comp (contDiff_id.prodMk contDiff_const))

theorem Radial.euler_extend (R : Radial E) {b : E → F} (h : ContDiff ℝ ∞ b) (x : E) :
    R.euler 0 (R.extend b) x = 0 := by
  have k := R.along (R.extend_smooth h) x
  have a : (fun t => R.extend b (R.ray x t)) = fun _ : ℝ => R.extend b x := by
    funext t
    rw [extend, R.action, zero_mul]
    rfl
  rw [a] at k
  simpa [euler] using k.unique (hasDerivAt_const (1 : ℝ) (R.extend b x))

def Radial.inverse (R : Radial E) (d : E → ℝ) (j : ℕ) (f : E → F) :=
  R.dress d (R.solve j (R.strip d f))

theorem Radial.inverse_smooth [ProperSpace E] [CompleteSpace F] (R : Radial E) {d : E → ℝ}
    (hd : ContDiff ℝ ∞ d) (j : ℕ) {f : E → F} (h : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (R.inverse d j f) :=
  R.dress_smooth hd (R.solve_smooth j (R.strip_smooth hd h))

theorem Radial.inverse_eq [ProperSpace E] [CompleteSpace F] (R : Radial E) {d : E → ℝ}
    (hd : ContDiff ℝ ∞ d) (j : ℕ) {f : E → F} (h : ContDiff ℝ ∞ f)
    (x : E) (hc : d (R.ray x 0) = 0) :
    R.euler (j+1) (R.inverse d j f) x + d x • R.inverse d j f x = f x := by
  have u := R.strip_smooth hd h
  rw [inverse, R.euler_dress hd (R.solve_smooth j u) _ x hc, R.right_inverse j u, R.cancel]

end

end TraceBalance
end
