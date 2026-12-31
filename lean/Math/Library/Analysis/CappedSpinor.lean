module

public import Math.Library.Analysis.SpinEnergy
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FunProp

@[expose] public section

/-!
# Capping the curvature term at the critical exponent

For each fixed potential in L^p, multiplication after a continuous
embedding into L^q is compact into L^r if the inclusion into L^r is
compact, p is finite and 1/r = 1/p + 1/q. Uniform compactness over
compact sets of coefficients follows by a finite net. Combine this
with an even bounded Lipschitz modification of the quadratic map.
The Dirac coupling itself is left unchanged, so the pointwise identity
still controls the full covariant derivative.

Chen Yanxi (@yxchen-leo) and OpenAI Codex (gpt-6.3-astra).
-/

open Set Filter Topology Module MeasureTheory PinModel
open scoped ENNReal
noncomputable section
namespace RelativeSphere.Energy.Capped

/-! ## Radial projection to the unit ball -/

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def length (x : E) := max ‖x‖ 1

def clip (x : E) := (length x)⁻¹ • x

omit [NormedSpace ℝ E] in
theorem one (x : E) : 1 ≤ length x := by
  exact le_max_right _ _

omit [NormedSpace ℝ E] in
theorem pos (x : E) : 0 < length x := by
  exact lt_of_lt_of_le zero_lt_one (one x)

theorem bound (x : E) : ‖clip x‖ ≤ 1 := by
  rw [clip,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (pos x).le)]
  exact inv_mul_le_one_of_le₀ (le_max_left _ _) (pos x).le

theorem cancel (x : E) : length x • clip x = x := by
  exact smul_inv_smul₀ (pos x).ne' x

theorem lipschitz : LipschitzWith 2 (clip : E → E) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have e : length x • (clip x - clip y) =
      (x-y) + (length y - length x) • clip y := by
    rw [smul_sub, sub_smul, cancel, cancel]
    abel
  have h := (norm_add_le (x-y) ((length y - length x) • clip y))
  rw [← e,norm_smul,norm_smul,Real.norm_of_nonneg (pos x).le,Real.norm_eq_abs,
    abs_sub_comm] at h
  have b := (abs_max_sub_max_le_abs ‖x‖ ‖y‖ 1).trans (abs_norm_sub_norm_le x y)
  rw [dist_eq_norm,dist_eq_norm,NNReal.coe_ofNat,two_mul]
  exact (le_mul_of_one_le_left (norm_nonneg _) (one x)).trans (h.trans
    (add_le_add le_rfl ((mul_le_of_le_one_right (abs_nonneg _) (bound y)).trans b)))

end

/-! ## An even Lipschitz map -/

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  (B : E →L[ℝ] E →L[ℝ] F)

def quadratic (x : E) := B (clip x) (clip x)

theorem bound_quad (x : E) : ‖quadratic B x‖ ≤ ‖B‖ := by
  exact (B.le_opNorm₂ _ _).trans
    ((mul_le_of_le_one_right (by positivity) (bound x)).trans
      (mul_le_of_le_one_right (norm_nonneg B) (bound x)))

theorem quadratic_zero : quadratic B 0 = 0 := by
  simp [quadratic,clip]

theorem even (x : E) : quadratic B (-x) = quadratic B x := by
  simp [quadratic,clip,length,smul_neg]

theorem diff (u v : E) (a : ‖u‖ ≤ 1) (b : ‖v‖ ≤ 1) :
    ‖B u u - B v v‖ ≤ (2 * ‖B‖) * ‖u-v‖ := by
  have e : B u u - B v v = B u (u-v) + B (u-v) v := by
    rw [map_sub,map_sub,sub_apply]
    abel
  rw [e,mul_assoc,two_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (B.le_opNorm₂ _ _).trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (norm_nonneg B) a) (norm_nonneg _))
  · exact (B.le_opNorm₂ _ _).trans (mul_le_of_le_one_right (by positivity) b)

theorem lip_quad : LipschitzWith (4 * ‖B‖₊) (quadratic B) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have d := lipschitz.dist_le_mul x y
  rw [dist_eq_norm,NNReal.coe_ofNat] at d
  rw [dist_eq_norm,NNReal.coe_mul,NNReal.coe_ofNat,coe_nnnorm]
  refine (diff B (clip x) (clip y) (bound x) (bound y)).trans
    ((mul_le_mul_of_nonneg_left d (by positivity : 0 ≤ 2 * ‖B‖)).trans_eq ?_)
  ring

end

/-! ## The induced map on square-integrable sections -/

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  (B : E →L[ℝ] E →L[ℝ] F)
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

def field (r : ℝ) (f : Lp E 2 μ) : Lp F 2 μ :=
  r • (lip_quad B).compLp (quadratic_zero B) f

theorem field_ae (r : ℝ) (f : Lp E 2 μ) :
    ∀ᵐ x ∂μ, field B r f x = r • quadratic B (f x) := by
  filter_upwards [Lp.coeFn_smul r ((lip_quad B).compLp (quadratic_zero B) f),
    (lip_quad B).coeFn_compLp (quadratic_zero B) f] with x hx e
  exact hx.trans (congrArg (r • ·) e)

theorem field_cont (r : ℝ) : Continuous (field B r : Lp E 2 μ → Lp F 2 μ) := by
  exact (continuous_const (y := r)).smul ((lip_quad B).continuous_compLp (p := 2) (μ := μ) (quadratic_zero B))

theorem field_even (r : ℝ) (f : Lp E 2 μ) : field B r (-f) = field B r f := by
  apply Lp.ext
  filter_upwards [field_ae B r f, field_ae B r (-f), Lp.coeFn_neg f] with x u v p
  change (-f) x = -f x at p
  rw [v,p,even,u]

theorem field_bound [IsFiniteMeasure μ] (r : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Lp E 2 μ, ‖field B r f‖ ≤ C := by
  refine ⟨↑(measureUnivNNReal μ) ^ (2:ℝ≥0∞).toReal⁻¹ * (‖r‖ * ‖B‖),by positivity,fun f => ?_⟩
  apply Lp.norm_le_of_ae_bound (by positivity)
  filter_upwards [field_ae B r f] with x e
  rw [e,norm_smul]
  exact mul_le_mul_of_nonneg_left (bound_quad B _) (norm_nonneg _)

end

/-! ## Compact families of compact operators -/

section
variable {V P : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

def unionBall (A : Set (V →L[ℝ] P)) (R : ℝ) :=
  ⋃ f ∈ A, f '' Metric.closedBall 0 R

theorem compact_action {A : Set (V →L[ℝ] P)} (a : TotallyBounded A)
    (k : ∀ f ∈ A, IsCompactOperator f) {R : ℝ} (p : 0 < R) :
    TotallyBounded (unionBall A R) := by
  refine Metric.totallyBounded_iff.mpr fun ε hε => ?_
  obtain ⟨t,s,f,b⟩ := Metric.finite_approx_of_totallyBounded a (ε/2/R) (by positivity)
  have w : TotallyBounded (unionBall t R) := by
    apply (totallyBounded_biUnion f).mpr
    intro g hg
    obtain ⟨L,l,u⟩ := (k g (s hg)).image_closedBall_subset_compact R
    exact l.totallyBounded.subset u
  obtain ⟨v,m,r⟩ := Metric.totallyBounded_iff.mp w (ε/2) (by positivity)
  refine ⟨v,m,?_⟩
  simp only [unionBall, iUnion_subset_iff]
  intro g hg x hx
  obtain ⟨y,hy,e⟩ := hx
  obtain ⟨F,hF,d⟩ := mem_iUnion₂.mp (b hg)
  obtain ⟨z,hz,q⟩ := mem_iUnion₂.mp (r
    (mem_iUnion₂.mpr ⟨F,hF,Set.mem_image_of_mem F hy⟩))
  refine mem_iUnion₂.mpr ⟨z,hz,?_⟩
  rw [Metric.mem_ball,dist_eq_norm,lt_div_iff₀ p] at d
  rw [Metric.mem_closedBall,dist_zero_right] at hy
  have c : dist (g y) (F y) < ε/2 := by
    rw [dist_eq_norm]
    exact ((g-F).le_opNorm y).trans_lt
      ((mul_le_mul_of_nonneg_left hy (norm_nonneg (g-F))).trans_lt d)
  rw [Metric.mem_ball,← e]
  exact (dist_triangle _ (F y) _).trans_lt
    ((add_lt_add c (Metric.mem_ball.mp q)).trans_eq (add_halves ε))

end

/-! ## A criterion for the Fredholm index -/

section
variable {V P : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {I : V →L[ℝ] Y} {T : V →L[ℝ] P} {A : Y → V →L[ℝ] P}

theorem family [CompleteSpace P] (j : IsCompactOperator I) (h : Continuous A)
    (c : ∀ y, IsCompactOperator (A y)) {R : ℝ} (p : 0 < R) :
    ∃ K, IsCompact K ∧ ∀ v, ‖v‖ ≤ R → A (I v) v ∈ K := by
  obtain ⟨L,l,w⟩ := j.image_closedBall_subset_compact R
  have b : ∀ f ∈ A '' L, IsCompactOperator f := by
    rintro _ ⟨y,_,rfl⟩
    exact c y
  have u := compact_action (l.image h).totallyBounded b p
  refine ⟨_,isCompact_iff_totallyBounded_isComplete.mpr ⟨u.closure,isClosed_closure.isComplete⟩,?_⟩
  intro v hv
  have x : v ∈ Metric.closedBall 0 R := by simpa
  exact subset_closure (mem_iUnion₂.mpr
    ⟨A (I v),mem_image_of_mem A (w ⟨v,x,rfl⟩),mem_image_of_mem _ x⟩)

theorem index [CompleteSpace P] (g : T.IsFredholm) (j : IsCompactOperator I)
    (h : Continuous A) (e : ∀ y, A (-y) = A y) (c : ∀ y, IsCompactOperator (A y))
    (b : ∃ C : ℝ, ∀ v, T v + A (I v) v = 0 → ‖v‖ ≤ C) :
    finrank ℝ T.ker ≤ finrank ℝ (P ⧸ T.range) := by
  let F : V × ℝ → P × ℝ := fun x => (T x.1 + A (I x.1) x.1,x.2)
  apply Fredholm.rank_bound (F := F) (ContinuousLinearEquiv.refl ℝ ℝ) g
  · unfold F
    fun_prop
  · intro x
    change (T (-x.1) + A (I (-x.1)) (-x.1),x.2) = (-(T x.1 + A (I x.1) x.1),x.2)
    simp [e,add_comm]
  · intro w
    simp [F]
  · intro R p
    obtain ⟨K,k,u⟩ := family j h c p
    refine ⟨_,k.prod (isCompact_singleton (x := (0:ℝ))),?_⟩
    intro x hx
    have d := u x.1 ((norm_fst_le x).trans_eq hx)
    simpa [Fredholm.remainder,F] using d
  · obtain ⟨C,d⟩ := b
    refine ⟨max C 0,?_⟩
    rintro ⟨v,w⟩ h
    have z : w = 0 := congrArg Prod.snd h
    rw [Prod.norm_def]
    exact max_le_max (d v (congrArg Prod.fst h)) (by simp [z])

end

/-! ## Compact multiplication from a lower exponent -/

section
variable {E F G V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} {p q r : ℝ≥0∞} [p.HolderTriple q r] [Fact (1 ≤ p)]
  [Fact (1 ≤ q)] [Fact (1 ≤ r)] {I : V →L[ℝ] Lp F r μ} {J : V →L[ℝ] Lp F q μ}
  (B : E →L[ℝ] F →L[ℝ] G)

def multiplication (J : V →L[ℝ] Lp F q μ) (r : ℝ≥0∞) [Fact (1 ≤ r)] [p.HolderTriple q r] :
    Lp E p μ →L[ℝ] V →L[ℝ] Lp G r μ :=
  (J.precomp (Lp G r μ)).comp (B.holderL μ p q r)

theorem multiplication_ae (a : Lp E p μ) (v : V) :
    ∀ᵐ x ∂μ, multiplication B J r a v x = B (a x) (J v x) := by
  exact B.coeFn_holder (r := r) a (J v)

theorem fixed (k : IsCompactOperator I) (e : ∀ v, ∀ᵐ x ∂μ, I v x = J v x)
    (a : Lp E p μ) (u : Lp E ∞ μ) (w : ∀ᵐ x ∂μ, u x = a x) :
    IsCompactOperator (multiplication B J r a) := by
  have m : multiplication B J r a = (B.holderL μ ∞ r r u).comp I := by
    apply ContinuousLinearMap.ext
    intro v
    apply Lp.ext
    filter_upwards [multiplication_ae (r := r) (J := J) B a v,
      B.coeFn_holder (r := r) u (I v),w,e v] with x b c d f
    rw [b,← d,← f]
    exact c.symm
  rw [m]
  exact k.clm_comp (B.holderL μ ∞ r r u)

theorem compact_multiplication [CompleteSpace G] (t : p ≠ ∞)
    (k : IsCompactOperator I) (e : ∀ v, ∀ᵐ x ∂μ, I v x = J v x) (a : Lp E p μ) :
    IsCompactOperator (multiplication B J r a) := by
  refine (Lp.simpleFunc.denseRange (E := E) (μ := μ) t).induction_on
    (p := fun u => IsCompactOperator (multiplication B J r u)) a ?_ ?_
  · exact isClosed_setOfPred_isCompactOperator.preimage (multiplication B J r).continuous
  · intro s
    have m := (Lp.simpleFunc.toSimpleFunc s).memLp_top μ
    exact fixed B k e _ (m.toLp _) (m.coeFn_toLp.trans (Lp.simpleFunc.toSimpleFunc_eq_toFun s))

end

/-! ## A coercive potential -/

section


theorem coupling (v : Spinor) (r : ℝ) :
    dot (PinModel.lift v (r • quadratic polarized v)) v =
      r * ((length v)⁻¹ * (length v)⁻¹) * size v ^ 2 := by
  change dot (liftL v (r • quadratic polarized v)) v = _
  rw [quadratic,clip,map_smul,map_smul]
  simp only [smul_apply,map_smul,polarized_self,dot_smul_left]
  change r * (_ * (_ * dot (PinModel.lift v (hopf v)) v)) = _
  rw [hopf_lift,power,dot_smul_left,dot_self]
  ring

theorem coercive (v : Spinor) {s r : ℝ} (p : 0 ≤ r) (t : 1 - r ≤ s) :
    ‖v‖ ^ 2 - 2 * r ≤ s * size v + dot (PinModel.lift v (r • quadratic polarized v)) v := by
  rw [coupling]
  have h := size_nonneg v
  have e := mul_le_mul_of_nonneg_right t h
  obtain ⟨b,c⟩ := bounds_spin v
  have a : size v ≤ 2 + ((length v)⁻¹ * (length v)⁻¹) * size v ^ 2 := by
    rcases le_total ‖v‖ 1 with u|u
    · have q := pow_le_pow_left₀ (norm_nonneg v) u 2
      have y := mul_nonneg (mul_self_nonneg ((length v)⁻¹)) (sq_nonneg (size v))
      linarith
    · rw [length,max_eq_left u,← mul_inv]
      have z : 0 < ‖v‖ := lt_of_lt_of_le zero_lt_one u
      apply le_add_of_nonneg_of_le (by norm_num)
      rw [le_inv_mul_iff₀ (by positivity),← sq,sq (size v)]
      exact mul_le_mul_of_nonneg_right b h
  linarith only [b,e,mul_le_mul_of_nonneg_left a p]

theorem gradient_lower (p : Jet) : ‖p‖^2 ≤ gradient p p := by
  have h (i) : ‖p i‖^2 ≤ dot (p i) (p i) := by
    rw [dot_self]
    exact (bounds_spin _).1
  have g i : ‖p i‖^2 ≤ gradient p p :=
    (h i).trans (Finset.single_le_sum
      (f := fun i => dot (p i) (p i)) (fun j _ => (sq_nonneg _).trans (h j)) (Finset.mem_univ _))
  have n : 0 ≤ gradient p p := (sq_nonneg _).trans (g 0)
  rw [← Real.le_sqrt (norm_nonneg _) n]
  exact (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i =>
    (Real.le_sqrt (norm_nonneg _) n).mpr (g i)

theorem energy (v : Spinor) (p : Jet) {s r : ℝ} (hr : 0 ≤ r) (h : 1 - r ≤ s)
    (z : dirac p = 0) :
    ‖v‖ ^ 2 + ‖p‖ ^ 2 ≤ 2 * r - defects s (r • quadratic polarized v) v v p p := by
  rw [defects,z,dot_self,dot_self]
  have e : size 0 = 0 := (size_zero _).mpr rfl
  rw [e]
  linarith only [coercive v hr h,gradient_lower p,sq_nonneg ‖p‖]

theorem invariant (v a : Spinor) (p : Jet) :
    profile v (p + gauge a v) = profile v p := by
  funext i
  simp [profile,gauge,dot_add,dot_smul,dot_I]

theorem four_ge : Fact (1 ≤ (4:ℝ≥0∞)) := by
  exact ⟨by norm_num⟩

theorem h442 : ENNReal.HolderTriple 4 4 2 := by
  constructor
  have a : (4:ℝ≥0∞)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (by norm_num)
  have b : (2:ℝ≥0∞)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (by norm_num)
  apply (ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.mpr ⟨a,a⟩) b).mp
  rw [ENNReal.toReal_add a a]
  norm_num [ENNReal.toReal_inv]

abbrev q43 : ℝ≥0∞ := 4/3

theorem ge43 : Fact (1 ≤ q43) := by
  exact ⟨(ENNReal.toReal_le_toReal ENNReal.one_ne_top (by unfold q43; finiteness)).mp
    (by norm_num [q43,ENNReal.toReal_div])⟩

theorem h42 : ENNReal.HolderTriple 4 2 q43 := by
  constructor
  have a : (4:ℝ≥0∞)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (by norm_num)
  have b : (2:ℝ≥0∞)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (by norm_num)
  have c : q43⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (by norm_num [q43])
  apply (ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.mpr ⟨a,b⟩) c).mp
  rw [ENNReal.toReal_add a b]
  norm_num [q43,ENNReal.toReal_inv,ENNReal.toReal_div]

theorem h43 : ENNReal.HolderTriple 4 q43 1 := by
  constructor
  have a : (4:ℝ≥0∞)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (by norm_num)
  have c : q43⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (by norm_num [q43])
  apply (ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.mpr ⟨a,c⟩) (by norm_num)).mp
  rw [ENNReal.toReal_add a c]
  norm_num [q43,ENNReal.toReal_inv,ENNReal.toReal_div]

end

/-! ## Integral formulas -/

section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {E : Type*} [NormedAddCommGroup E]

attribute [local instance] four_ge ge43 h442 h42 h43
theorem int2 (v : Lp E 2 μ) : Integrable (fun x => ‖v x‖ ^ 2) μ := by
  apply MemLp.integrable_norm_pow _ (by decide)
  simpa using (Lp.memLp v)

theorem pow2 (v : Lp E 2 μ) : ‖v‖ ^ 2 = ∫ x, ‖v x‖^2 ∂μ := by
  have hp : (0:ℝ) ≤ ∫ x, ‖v x‖^2 ∂μ := integral_nonneg fun x => by positivity
  have q := MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num) (Lp.memLp v)
  norm_num [Real.rpow_ofNat] at q
  rw [Lp.norm_def,q,ENNReal.toReal_ofReal (by positivity)]
  simpa using Real.rpow_inv_natCast_pow hp (by decide : (2:ℕ) ≠ 0)

theorem int4 (v : Lp E 4 μ) : Integrable (fun x => ‖v x‖ ^ 4) μ := by
  apply MemLp.integrable_norm_pow _ (by decide)
  simpa using (Lp.memLp v)

theorem pow4 (v : Lp E 4 μ) : ‖v‖ ^ 4 = ∫ x, ‖v x‖^4 ∂μ := by
  have hp : (0:ℝ) ≤ ∫ x, ‖v x‖^4 ∂μ := integral_nonneg fun x => by positivity
  have q := MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num) (Lp.memLp v)
  norm_num [Real.rpow_ofNat] at q
  rw [Lp.norm_def,q,ENNReal.toReal_ofReal (by positivity)]
  simpa using Real.rpow_inv_natCast_pow hp (by decide : (4:ℕ) ≠ 0)

end

end RelativeSphere.Energy.Capped
end
