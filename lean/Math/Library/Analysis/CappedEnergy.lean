module

public import Math.Library.Analysis.CappedSpinor
public import Math.Library.Analysis.DirectGreen
public import Math.Library.Analysis.FrameDivergence
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# The critical-exponent argument on a single Hilbert domain

Use a bounded solution operator for the curvature variable on L².
The capped quadratic field is even in the spinor. Its composition
with the connection action gives an odd compact perturbation. The
integrated identity bounds the L² norm and the covariant derivative.
A scalar Sobolev inequality for the squared norm gives the critical
L⁴ bound needed to control the full domain norm. The index is thus
nonpositive, contrary to the comparison under definiteness.
The paired comparison allows moving normal coordinates. The geometric
hypotheses remain explicit.

Chen Yanxi (@yxchen-leo) and OpenAI Codex (gpt-6.3-astra).
-/

open Set Filter Topology Module MeasureTheory PinModel
open scoped ENNReal
noncomputable section
namespace RelativeSphere.Energy.Capped

/-! ## Four-dimensional Hölder exponents and the invariant derivative -/

section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
attribute [local instance] four_ge ge43 h442 h42 h43

abbrev Fourth (μ : Measure Ω) := Lp Spinor 4 μ

abbrev Pot (μ : Measure Ω) := Lp Triple 2 μ

abbrev Der (μ : Measure Ω) := Lp Jet 2 μ

def density (v : Fourth μ) := dotL.holderL μ 4 4 2 v v

def slope (v : Fourth μ) (p : Der μ) := profileL.holderL μ 4 2 q43 v p

def cov (v a : Fourth μ) (p : Der μ) := p + gaugeL.holderL μ 4 4 2 a v

def symbol (p : Der μ) := diracL.compLpL 2 μ p

theorem density_ae (v : Fourth μ) : ∀ᵐ x ∂μ, density v x = size (v x) := by
  filter_upwards [hold_ae 2 dotL v v] with x e
  exact e.trans (dot_self _)

theorem cov_ae (v a : Fourth μ) (p : Der μ) :
    ∀ᵐ x ∂μ, cov v a p x = p x + gauge (a x) (v x) := by
  filter_upwards [Lp.coeFn_add p (gaugeL.holderL μ 4 4 2 a v),
    hold_ae 2 gaugeL a v] with x e h
  rw [cov,e,Pi.add_apply,h]
  rfl

theorem symbol_ae (p : Der μ) : ∀ᵐ x ∂μ, symbol p x = dirac (p x) := by
  exact diracL.coeFn_compLpL p

theorem cov_symbol (v a : Fourth μ) (p : Der μ) :
    symbol (cov v a p) = symbol p + cliffordL.holderL μ 4 4 2 a v := by
  apply Lp.ext
  filter_upwards [symbol_ae (cov v a p),cov_ae v a p, symbol_ae p,
    Lp.coeFn_add (symbol p) (cliffordL.holderL μ 4 4 2 a v),
    hold_ae 2 cliffordL a v] with x b h z e f
  rw [b,h,e,Pi.add_apply,z,f]
  change diracL (_+_) = _
  rw [map_add]
  exact congrArg (dirac (p x) + ·) (gauge_symbol _ _)

theorem cov_slope (v a : Fourth μ) (p : Der μ) : slope v (cov v a p) = slope v p := by
  apply Lp.ext
  filter_upwards [cov_ae v a p,hold_ae q43 profileL v (cov v a p),
    hold_ae q43 profileL v p] with x h b e
  rw [slope,slope,b,e,h]
  exact invariant _ _ _

end

/-! ## Controlling the critical norm -/

section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
attribute [local instance] four_ge ge43 h442 h42 h43

theorem density_lower (v : Fourth μ) : ‖v‖^2 ≤ ‖density v‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← pow_mul,show 2*2 = 4 by decide,pow4,pow2]
  refine integral_mono_ae (int4 v) (int2 _) ?_
  filter_upwards [density_ae v] with x h
  rw [h,Real.norm_of_nonneg (size_nonneg _),show (4:ℕ) = 2*2 by decide,pow_mul]
  exact pow_le_pow_left₀ (sq_nonneg _) (bounds_spin _).1 2

def mass (b : Square μ) := dotL.holderL μ 2 2 1 b b

def Scalar (C : ℝ) (b : Square μ) (v : Fourth μ) (p : Der μ) : Prop :=
  ‖density v‖ ≤ C * (‖mass b‖ + ‖slope v p‖)

theorem scalar_bound {C M : ℝ} (c : 0 ≤ C) {b : Square μ} {v a : Fourth μ} {p : Der μ}
    (h : Scalar C b v p) (q : ‖b‖ ^ 2 + ‖cov v a p‖ ^ 2 ≤ M) :
    ‖v‖ ^ 2 ≤ (2*C*‖dotL.holderL μ 2 2 1‖ + (C*‖profileL.holderL μ 4 2 q43‖)^2) * M := by
  have r := (dotL.holderL μ 2 2 1).le_opNorm₂ b b
  have u := (profileL.holderL μ 4 2 q43).le_opNorm₂ v (cov v a p)
  change ‖mass b‖ ≤ _ at r
  change ‖slope v (cov v a p)‖ ≤ _ at u
  rw [cov_slope] at u
  have d := (density_lower v).trans (h.trans
    (mul_le_mul_of_nonneg_left (add_le_add r u) c))
  let A := C * ‖profileL.holderL μ 4 2 q43‖
  have y : ‖v‖ ^ 2 ≤ 2*C*‖dotL.holderL μ 2 2 1‖ * ‖b‖^2 + A^2 * ‖cov v a p‖^2 := by
    unfold A
    nlinarith only [d,sq_nonneg (‖v‖ - C*‖profileL.holderL μ 4 2 q43‖*‖cov v a p‖)]
  rw [add_mul]
  exact y.trans (add_le_add (mul_le_mul_of_nonneg_left
    (le_trans (le_add_of_nonneg_right (sq_nonneg _)) q) (by positivity))
      (mul_le_mul_of_nonneg_left (le_trans (le_add_of_nonneg_left (sq_nonneg _)) q) (sq_nonneg _)))

end

/-! ## Extending the defect as an integrable field -/

section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
attribute [local instance] four_ge ge43 h442 h42 h43

def potential4 (s : Lp ℝ 2 μ) (k : Pot μ) (v : Fourth μ) : Lp Spinor q43 μ :=
  (scaleL.flip).holderL μ 4 2 q43 v s + liftL.holderL μ 4 2 q43 v k

def source (s : Lp ℝ 2 μ) (k : Pot μ) (v : Fourth μ) (p : Der μ) : Lp ℝ 1 μ :=
  (4:ℝ) • dotL.holderL μ 2 2 1 (symbol p) (symbol p) -
    (4:ℝ) • gradL.holderL μ 2 2 1 p p -
      dotL.holderL μ 4 q43 1 v (potential4 s k v)

theorem potential4_ae (s : Lp ℝ 2 μ) (k : Pot μ) (v : Fourth μ) :
    ∀ᵐ x ∂μ, potential4 s k v x = s x • v x + PinModel.lift (v x) (k x) := by
  filter_upwards [hold_ae q43 scaleL.flip v s, hold_ae q43 liftL v k,
    Lp.coeFn_add (scaleL.flip.holderL μ 4 2 q43 v s)
      (liftL.holderL μ 4 2 q43 v k)] with x a b e
  rw [potential4,e,Pi.add_apply,a,b]
  rfl

theorem source_ae (s : Lp ℝ 2 μ) (k : Pot μ) (v : Fourth μ) (p : Der μ) :
    ∀ᵐ x ∂μ, source s k v p x = defects (s x) (k x) (v x) (v x) (p x) (p x) := by
  let A := dotL.holderL μ 2 2 1 (symbol p) (symbol p)
  let B := gradL.holderL μ 2 2 1 p p
  let C := dotL.holderL μ 4 q43 1 v (potential4 s k v)
  filter_upwards [Lp.coeFn_sub ((4:ℝ) • A - (4:ℝ) • B) C,
    Lp.coeFn_sub ((4:ℝ) • A) ((4:ℝ) • B),
    Lp.coeFn_smul (4:ℝ) A,Lp.coeFn_smul (4:ℝ) B,
    hold_ae 1 dotL (symbol p) (symbol p),hold_ae 1 gradL p p,
    hold_ae 1 dotL v (potential4 s k v),symbol_ae p,potential4_ae s k v] with x j u a b c d e f g
  change ((4:ℝ) • A - (4:ℝ) • B - C) x = _
  rw [j,Pi.sub_apply,u,Pi.sub_apply,a,b,Pi.smul_apply,Pi.smul_apply]
  unfold A B C
  rw [c,d,e,f,g,smul_eq_mul,smul_eq_mul,defects]
  change _ - _ - dot (v x) (_ + _) = _
  rw [dot_add,dot_smul,dot_symm (v x) (PinModel.lift _ _)]
  rfl

def Integrated (s : Lp ℝ 2 μ) (k : Pot μ) (v a : Fourth μ) (p : Der μ) :=
  ∫ x, source s k v (cov v a p) x ∂μ

theorem controlled [IsFiniteMeasure μ] {s : Lp ℝ 2 μ} {k : Pot μ}
    {v a : Fourth μ} {b : Square μ} {p : Der μ} {r : ℝ}
    (hr : 0 ≤ r) (low : ∀ᵐ x ∂μ, 1 - r ≤ s x) (e : ∀ᵐ x ∂μ, b x = v x)
    (m : k = field polarized r b) (zero : symbol (cov v a p) = 0)
    (g : Integrated s k v a p = 0) :
    ‖b‖ ^ 2 + ‖cov v a p‖ ^ 2 ≤ μ.real univ * (2 * r) := by
  subst k
  let t := cov v a p
  let z := source s (field polarized r b) v t
  have u : Integrable (fun x => z x) μ := (Lp.memLp z).integrable le_rfl
  have d : (∫ x, 2 * r - z x ∂μ) = μ.real univ * (2 * r) := by
    rw [integral_sub (integrable_const _) u,integral_const,smul_eq_mul,
      show (∫ x, z x ∂μ) = 0 from g,sub_zero]
  have w : ∀ᵐ x ∂μ, dirac (t x) = 0 := by
    have h := symbol_ae t
    rw [show symbol t = 0 from zero] at h
    filter_upwards [h,Lp.coeFn_zero Spinor 2 μ] with x a' b'
    exact a'.symm.trans b'
  rw [pow2,pow2,← d,← integral_add (int2 b) (int2 t)]
  refine integral_mono_ae ((int2 b).add (int2 t)) ((integrable_const _).sub u) ?_
  filter_upwards [source_ae s (field polarized r b) v t,e,field_ae polarized r b,
    w,low] with x f h j b' l
  change ‖b x‖^2 + ‖t x‖^2 ≤ 2 * r - z x
  unfold z
  rw [f,j,h]
  exact energy _ _ hr l b'

end

/-! ## The odd map and the a priori estimate -/

section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
attribute [local instance] four_ge ge43 h442 h42 h43
variable {V P : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  (b : V →L[ℝ] Square μ) (v : V →L[ℝ] Fourth μ) (p : V →L[ℝ] Der μ)
  (A : Pot μ →L[ℝ] Fourth μ) (e : Square μ ≃L[ℝ] P)

theorem integral_cont (s : Lp ℝ 2 μ) :
    Continuous (fun z : V × Pot μ => Integrated s z.2 (v z.1) (A z.2) (p z.1)) := by
  apply continuous_integral.comp
  unfold source potential4 symbol cov
  fun_prop

theorem scalar_closed (C : ℝ) : IsClosed {x | Scalar C (b x) (v x) (p x)} := by
  unfold Scalar density mass slope
  apply isClosed_le
  · fun_prop
  · fun_prop

theorem propagate {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {s : Set X} {t : Set Y} {f : X × Y → ℝ}
    (c : Continuous f) (a : Dense s) (b : Dense t) (d : ∀ x ∈ s, ∀ y ∈ t, f (x,y) = 0)
    (x : X) (y : Y) : f (x,y) = 0 := by
  have e : s ×ˢ t ⊆ {z | f z = 0} := fun z hz => d z.1 hz.1 z.2 hz.2
  exact closure_minimal e (isClosed_eq c continuous_const) ((a.prod b) (x,y))

theorem extend {s : Lp ℝ 2 μ} {S : Set V} {K : Set (Pot μ)} (h : Dense S)
    (k : Dense K) (d : ∀ x ∈ S, ∀ y ∈ K, Integrated s y (v x) (A y) (p x) = 0)
    (x : V) (y : Pot μ) : Integrated s y (v x) (A y) (p x) = 0 := by
  exact propagate (integral_cont v p A s) h k d x y

def evaluate := e.toContinuousLinearMap.comp b

def linear := e.toContinuousLinearMap.comp ((diracL.compLpL 2 μ).comp p)

def perturb (r : ℝ) (u : Square μ) :=
  e.toContinuousLinearMap.comp (multiplication cliffordL v 2 (A (field polarized r u)))

omit [CompleteSpace P] in
theorem continuous_perturb (r : ℝ) : Continuous (perturb v A e r) := by
  have d := field_cont (μ := μ) polarized r
  unfold perturb
  fun_prop

omit [CompleteSpace P] in
theorem even_perturb (r : ℝ) (u : Square μ) :
    perturb v A e r (-u) = perturb v A e r u := by
  rw [perturb,perturb,field_even]

omit [CompleteSpace P] in
theorem compact_perturb (k : IsCompactOperator b) (m : ∀ x, ∀ᵐ w ∂μ, b x w = v x w)
    (r : ℝ) (u : Square μ) : IsCompactOperator (perturb v A e r u) := by
  exact (compact_multiplication cliffordL (by norm_num : (4:ℝ≥0∞) ≠ ∞)
    k m (A (field polarized r u))).clm_comp e.toContinuousLinearMap

omit [CompleteSpace P] in
theorem coupled_zero {r : ℝ} {x : V}
    (z : linear p e x + perturb v A e r (b x) x = 0) :
    symbol (cov (v x) (A (field polarized r (b x))) (p x)) = 0 := by
  rw [cov_symbol]
  apply e.injective
  rw [map_add,map_zero]
  exact z

omit [CompleteSpace P] in
theorem evaluate_compact (k : IsCompactOperator (evaluate b e)) :
    IsCompactOperator b := by
  have u := k.clm_comp e.symm.toContinuousLinearMap
  have h : (e.symm.toContinuousLinearMap ∘ (evaluate b e)) = b := by
    funext x
    exact e.symm_apply_apply _
  rwa [h] at u

omit [CompleteSpace P] in
theorem perturb_bound [IsFiniteMeasure μ] (r : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (u : Square μ) (x : V), ‖perturb v A e r u x‖ ≤ L * ‖v x‖ := by
  obtain ⟨C,c,h⟩ := field_bound (μ := μ) polarized r
  let M := cliffordL.holderL μ 4 4 2
  let E := e.toContinuousLinearMap
  refine ⟨‖E‖ * (‖M‖ * (‖A‖ * C)),by positivity,?_⟩
  intro u x
  have w := (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (h u) (norm_nonneg A))
  have a := (M.le_opNorm₂ (A (field polarized r u)) (v x)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w (norm_nonneg M)) (norm_nonneg _))
  rw [mul_assoc ‖E‖]
  exact (E.le_opNorm _).trans (mul_le_mul_of_nonneg_left a (norm_nonneg E))

omit [CompleteSpace P] in
theorem bounded_of_estimate [IsFiniteMeasure μ] (r : ℝ) (g : (linear p e).IsFredholm)
    (inj : Function.Injective (evaluate b e)) {M N : ℝ}
    (h : ∀ x, linear p e x + perturb v A e r (b x) x = 0 →
      ‖b x‖ ^ 2 ≤ M ∧ ‖v x‖ ^ 2 ≤ N) :
    ∃ C : ℝ, ∀ x, linear p e x + perturb v A e r (b x) x = 0 → ‖x‖ ≤ C := by
  obtain ⟨D,d,a⟩ := Fredholm.linear_estimate (i := b) g fun x _ w =>
    inj (congrArg e (w.trans (map_zero b).symm))
  obtain ⟨L,l,f⟩ := perturb_bound v A e r
  refine ⟨D * max (L * Real.sqrt N) (Real.sqrt M),?_⟩
  intro x z
  obtain ⟨m,n⟩ := h x z
  refine (a x).trans (mul_le_mul_of_nonneg_left (max_le_max ?_
    (Real.le_sqrt_of_sq_le m)) d.le)
  rw [eq_neg_of_add_eq_zero_left z,norm_neg]
  exact (f _ _).trans (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le n) l)

end

/-! ## The nonpositive index and sufficient local conditions -/

section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
attribute [local instance] four_ge ge43 h442 h42 h43
variable {V P : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  (b : V →L[ℝ] Square μ) (v : V →L[ℝ] Fourth μ) (p : V →L[ℝ] Der μ)
  (A : Pot μ →L[ℝ] Fourth μ) (e : Square μ ≃L[ℝ] P)

structure SmoothData (b : V →L[ℝ] Square μ) (v : V →L[ℝ] Fourth μ) (p : V →L[ℝ] Der μ)
    (A : Pot μ →L[ℝ] Fourth μ) (s : Lp ℝ 2 μ) (S : Set V) (K : Set (Pot μ)) : Prop where
  agree : ∀ x, ∀ᵐ w ∂μ, b x w = v x w
  dense : Dense S
  dense' : Dense K
  lower : ∃ r : ℝ, 0 ≤ r ∧ ∀ᵐ w ∂μ, 1-r ≤ s w
  sobolev : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ S, Scalar C (b x) (v x) (p x)
  identity : ∀ x ∈ S, ∀ y ∈ K, Integrated s y (v x) (A y) (p x) = 0

theorem SmoothData.nonpositive [IsFiniteMeasure μ] {s : Lp ℝ 2 μ}
    {S : Set V} {K : Set (Pot μ)} (h : SmoothData b v p A s S K)
    (g : (linear p e).IsFredholm) (inj : Function.Injective (evaluate b e))
    (k : IsCompactOperator (evaluate b e)) :
    finrank ℝ (linear p e).ker ≤ finrank ℝ (P ⧸ (linear p e).range) := by
  obtain ⟨r,hr,low⟩ := h.lower
  obtain ⟨C,c,w⟩ := h.sobolev
  have m := evaluate_compact b e k
  apply index g m (continuous_perturb v A e r) (even_perturb v A e r)
    (compact_perturb b v A e m h.agree r)
  let M := μ.real univ * (2*r)
  let N := (2*C*‖dotL.holderL μ 2 2 1‖ + (C*‖profileL.holderL μ 4 2 q43‖)^2) * M
  apply bounded_of_estimate b v p A e r g inj (M := M) (N := N)
  intro x z
  let y := field polarized r (b x)
  have a := extend v p A h.dense h.dense' h.identity x y
  have d := controlled hr low (h.agree x) rfl (coupled_zero b v p A e z) a
  have u : Scalar C (b x) (v x) (p x) :=
    closure_minimal (fun t ht => w t ht) (scalar_closed b v p C) (h.dense x)
  exact ⟨(le_add_of_nonneg_right (sq_nonneg _)).trans d, scalar_bound c u d⟩

structure Jets (b : V →L[ℝ] Square μ) (v : V →L[ℝ] Fourth μ) (p : V →L[ℝ] Der μ)
    (A : Pot μ →L[ℝ] Fourth μ) (s : Lp ℝ 2 μ) (S : Set V) (K : Set (Pot μ))
    (C : Charts.Cover μ) (R : Ω → Block) (H : V → Ω → Hess) (d : Pot μ → Ω → DJ) : Prop where
  agree : ∀ x, ∀ᵐ w ∂μ, b x w = v x w
  dense : Dense S
  dense' : Dense K
  lower : ∃ r : ℝ, 0 ≤ r ∧ ∀ᵐ w ∂μ, 1-r ≤ s w
  sobolev : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ S, Scalar C (b x) (v x) (p x)
  trace : ∀ᵐ w ∂μ, s w = 4 * tr3 (R w)
  commute : ∀ x ∈ S, ∀ᵐ w ∂μ, plusPart (H x w) = curvatureJet (R w) (v x w)
  curl : ∀ y ∈ K, ∀ᵐ w ∂μ, y w = encode (plusPart (d y w))
  regular : ∀ x ∈ S, ∀ y ∈ K,
    C.Regular (fun w => flux (v x w) (p x w) (A y w))
      (fun w => fluxJet (v x w) (p x w) (A y w) (H x w) (d y w))

theorem Jets.smooth {s : Lp ℝ 2 μ} {S : Set V} {K : Set (Pot μ)}
    {C : Charts.Cover μ} {R : Ω → Block} {H : V → Ω → Hess} {d : Pot μ → Ω → DJ}
    (h : Jets b v p A s S K C R H d) : SmoothData b v p A s S K := by
  refine ⟨h.agree,h.dense,h.dense',h.lower,h.sobolev,?_⟩
  intro x hx y hy
  have z := C.stokes _ _ (h.regular x hx y hy)
  unfold Integrated
  refine Eq.trans (integral_congr_ae ?_) ((integral_const_mul 4
    (fun w => div4 (fluxJet (v x w) (p x w) (A y w) (H x w) (d y w)))).trans ?_)
  · filter_upwards [source_ae s y (v x) (cov (v x) (A y) (p x)),
      cov_ae (v x) (A y) (p x),h.trace,h.commute x hx,h.curl y hy] with w a m t c q
    rw [a,m,t,q]
    exact local_identity _ _ _ _ _ ((twisted_plus ..).trans (by rw [c]))
  rw [z,mul_zero]

end

/-! ## Contradiction with positivity -/

section
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
attribute [local instance] four_ge ge43 h442 h42 h43
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {b : V →L[ℝ] Square μ} {v : V →L[ℝ] Fourth μ} {p : V →L[ℝ] Der μ}
  {A : Pot μ →L[ℝ] Fourth μ} [IsFiniteMeasure μ]
  {e : Square μ ≃L[ℝ] TraceBalance.HilbertFields μ (Fintype.card ChiralHeat.S)}

theorem exclusion {B : Type*} [AddCommGroup B] [Nontrivial B] {Q : B → B → ℤ}
    {s : Lp ℝ 2 μ} {S : Set V} {K : Set (Pot μ)} {C : Charts.Cover μ}
    {R : Ω → Block} {H : V → Ω → Hess} {d : Pot μ → Ω → DJ}
    (h : Jets b v p A s S K C R H d)
    (q : TraceBalance.DirectHodge Q μ (evaluate b e) (linear p e))
    (u : ∀ x, x ≠ 0 → 0 < Q x x) : False := by
  obtain ⟨g,j,k,t⟩ := q.index u
  have a := Jets.smooth b v p A h
  exact t.not_ge (SmoothData.nonpositive b v p A e a g j k)

end

end RelativeSphere.Energy.Capped
end
