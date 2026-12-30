module

public import Math.Analysis.EverywhereRoughness.Generic

@[expose] public section

/-!
# Prescribed derivative values and simultaneous roughness

This module extends the segment theorem with vector-valued testing,
almost isometric complemented copies of c₀ and exact interpolation.
See preprints/everywhere-roughness for the argument and credits.
-/

open Filter Topology Set MeasureTheory OMA.S_mo_350221
open scoped ZeroAtInfty
noncomputable section
namespace Rough
namespace Interpolate
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## Fields of linear forms -/

abbrev FieldOfForms (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  C(I01, E →L[ℝ] ℝ)

def protects (ℓ : E →L[ℝ] ℝ) (m r : ℝ) (ω : ℝ → ℝ) (A : FieldOfForms E) : Prop :=
  ∀ a : E, ‖a‖ ≤ m → ℓ a = 1 →
    ∀ G : ℝ → ℝ, Differentiable ℝ G → (∀ x : I01, deriv G x = A x a) →
      ∀ p ∈ Ioo (0:ℝ) 1, r < min p (1-p) →
        ∀ Y : ℝ → ℝ, (∀ u : ℝ, u ≠ 0 → |u| ≤ r → |Y u - err G p u| ≤ ω |u|) →
          Hit r r r Y

def rankOne (ℓ : E →L[ℝ] ℝ) (w : Slope) : FieldOfForms E :=
  ⟨fun x => (w x) • ℓ, by fun_prop⟩

def evaluate (A : FieldOfForms E) (a : E) : SegmentSlope :=
  ⟨fun x => A x a, by fun_prop⟩

theorem evaluation_bound {B C : FieldOfForms E} {m d : ℝ} {a : E} (ha : ‖a‖ ≤ m)
    (h : dist B C ≤ d) (x : I01) : |B x a - C x a| ≤ d*m := by
  have h' := (ContinuousMap.dist_apply_le_dist x).trans h
  rw [dist_eq_norm] at h'
  rw [← Real.norm_eq_abs]
  change ‖(B x - C x) a‖ ≤ d * m
  exact ((B x - C x).le_opNorm a).trans (mul_le_mul h' ha (norm_nonneg a) ((norm_nonneg _).trans h'))

theorem rankOne_bound (ℓ : E →L[ℝ] ℝ) {w : Slope} {r : ℝ}
    (hw : ∀ x, |w x| ≤ r) : ‖rankOne ℓ w‖ ≤ r * ‖ℓ‖ := by
  have hr := (abs_nonneg _).trans (hw 0)
  refine ((rankOne ℓ w).norm_le (mul_nonneg hr (norm_nonneg _))).mpr fun x => ?_
  change ‖(w x) • ℓ‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hw x) (norm_nonneg _)

theorem uniform_eval (A : FieldOfForms E) {m c : ℝ} (hm : 0 < m) (hc : 0 < c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a : E, ‖a‖ ≤ m →
      ∀ x y : I01, dist x y ≤ δ → |A x a - A y a| ≤ c := by
  obtain ⟨d,hd,h⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous A.continuous) (c/m) (div_pos hc hm)
  refine ⟨d/2,half_pos hd,fun a ha x y hxy => ?_⟩
  have h' := h (hxy.trans_lt (half_lt_self hd))
  rw [dist_eq_norm] at h'
  rw [← Real.norm_eq_abs]
  change ‖(A x - A y) a‖ ≤ c
  refine ((A x - A y).le_opNorm a).trans ?_
  exact (mul_le_mul_of_nonneg_left ha (norm_nonneg _)).trans ((le_div_iff₀ hm).mp h'.le)

theorem err_uniform {G Q : ℝ → ℝ} (hG : Differentiable ℝ G) (hQ : Differentiable ℝ Q)
    {p u c : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) (hu : u ≠ 0) (h : |u| < min p (1-p))
    (A : I01 → ℝ) (D : ∀ x : I01, |deriv G x - deriv Q x - A x| ≤ c)
    (M : ∀ x y : I01, dist x y ≤ |u| → |A x - A y| ≤ c) :
    |err G p u - err Q p u| ≤ 3*c := by
  obtain ⟨x,hx,hx',e⟩ := sec_mvt (hG.sub hQ) p hu
  have U := abs_lt.mp (h.trans_le (min_le_left _ _))
  have V := abs_lt.mp (h.trans_le (min_le_right _ _))
  have a : x ∈ Icc (0:ℝ) 1 := ⟨(le_min hp.1.le (by linarith)).trans hx,
    hx'.trans (max_le hp.2.le (by linarith))⟩
  let X : I01 := ⟨x,a⟩
  let P : I01 := ⟨p,hp.1.le,hp.2.le⟩
  have B : dist X P ≤ |u| := (segment_point (p := p) ⟨hp.1.le,hp.2.le⟩
    ((h.trans_le (min_le_left _ _)).trans hp.2).le hx hx').2
  rw [deriv_sub (hG x) (hQ x)] at e
  have F : sec G p u - sec Q p u = sec (G-Q) p u := by
    simp only [sec, Pi.sub_apply]
    ring
  rw [err_eq _ _ hu,err_eq _ _ hu,sub_sub_sub_comm,F,e]
  have DX : |deriv G x - deriv Q x - A X| ≤ c := D X
  have DP : |deriv G p - deriv Q p - A P| ≤ c := D P
  exact abs_le.mpr ⟨by linarith only [abs_le.mp DX,abs_le.mp DP,abs_le.mp (M X P B)],
    by linarith only [abs_le.mp DX,abs_le.mp DP,abs_le.mp (M X P B)]⟩

theorem err_rankOne {A B : FieldOfForms E} {ℓ : E →L[ℝ] ℝ} {m c : ℝ} (hm : 0 < m)
    {w : Slope} {Q G : ℝ → ℝ} (hw : ∀ x, w x = deriv Q x)
    (hB : dist B (A + rankOne ℓ w) ≤ c/m)
    {a : E} (ha : ‖a‖ ≤ m) (hℓ : ℓ a = 1)
    (h : ∀ x : I01, deriv G x = B x a) (x : I01) :
    |deriv G x - deriv Q x - A x a| ≤ c := by
  have e := evaluation_bound ha hB x
  change |B x a - (A x a + w x * ℓ a)| ≤ c/m*m at e
  rw [hℓ,mul_one,hw,div_mul_cancel₀ _ hm.ne'] at e
  rw [h,sub_sub,add_comm (deriv Q x)]
  exact e

theorem dense_forms (ℓ : E →L[ℝ] ℝ) {m : ℝ} (hm : 0 < m)
    {ω : ℝ → ℝ} (hω : Tendsto ω (𝓝[>] 0) (𝓝 0)) {b : ℝ}
    (hb : 0 < b) (hb' : b < 1/100) :
    Dense (interior {A : FieldOfForms E | protects ℓ m (10*b) ω A}) := by


  refine (Metric.dense_iff (s := interior {A : FieldOfForms E | protects ℓ m (10*b) ω A})).mpr ?_
  intro A r hr
  let d := r/(‖ℓ‖+1)
  have hd : 0 < d := by unfold d; positivity
  have dr : d * ‖ℓ‖ < r := by
    have e : d * (‖ℓ‖+1) = r := div_mul_cancel₀ _ (by positivity)
    linarith
  obtain ⟨c,hc,H⟩ := smallPacket hb hb' hd
  obtain ⟨s,hs,M⟩ := uniform_eval A hm (show 0 < c/4 by positivity)
  obtain ⟨t,ht,Z⟩ := Metric.mem_nhdsWithin_iff.mp (hω.eventually (gt_mem_nhds (show 0 < c/4 by positivity)))
  let R := min (min s b) (t/2)
  have hR : 0 < R := lt_min (lt_min hs hb) (half_pos ht)
  have Rs : R ≤ s := (min_le_left _ _).trans (min_le_left _ _)
  have Rb : R ≤ b := (min_le_left _ _).trans (min_le_right _ _)
  have r10 : R ≤ 10*b := by linarith
  obtain ⟨Q,hQ,D,V⟩ := H R hR Rb
  obtain ⟨w,hw⟩ := derivative_as_slope hQ D
  refine ⟨A+rankOne ℓ w,?_,?_⟩
  · apply Metric.mem_ball.mpr
    rw [dist_eq_norm (A + rankOne ℓ w) A,add_sub_cancel_left]
    exact (rankOne_bound ℓ (w := w) (fun x => by rw [hw]; exact D x)).trans_lt dr
  rw [mem_interior_iff_mem_nhds]
  refine mem_of_superset (Metric.ball_mem_nhds (A+rankOne ℓ w) (show 0 < c/4/m by positivity)) ?_
  intro B hB a ha hℓ G hG hG' p hp hp' Y hY
  have hy : Hit (10*b) R (10*b) Y := by
    apply V p ⟨hp.1.le,hp.2.le⟩
    intro u hu hR'
    have W : ω |u| < c/4 := by
      apply Z
      refine ⟨?_,abs_pos.mpr hu⟩
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_abs]
      exact hR'.trans_lt ((min_le_right _ _).trans_lt (half_lt_self ht))
    have F := err_uniform hG hQ.diff hp hu ((hR'.trans r10).trans_lt hp') (fun x => A x a)
      (err_rankOne hm hw (Metric.mem_ball.mp hB).le ha hℓ hG')
      (fun x y h => M a ha x y (h.trans (hR'.trans Rs)))
    exact (abs_sub_le (Y u) (err G p u) (err Q p u)).trans
      (by linarith only [F,W,hY u hu (hR'.trans r10)])
  obtain ⟨v,hv,hv',x,hx,rx,F,G⟩ := hy
  exact ⟨v,hv,hv',x,hx,rx.trans r10,F,G⟩

/-! ## Separation by countably many tests -/

theorem hit_rescale {k r t : ℝ} {X : ℝ → ℝ}
    (hk : k ≠ 0) (hrt : r ≤ t) (hkr : |k| * r ≤ t)
    (h : Hit r r r (fun u => k⁻¹ * X u)) : Hit t t t X := by
  obtain ⟨e,he,he',w,hw,hw',W,H⟩ := h
  have pos := abs_pos.mpr hk
  have I (x : ℝ) : |k| * |k⁻¹ * X x| = |X x| := by rw [← abs_mul,mul_inv_cancel_left₀ hk]
  refine ⟨|k| * e,mul_pos pos he,(mul_lt_mul_of_pos_left he' pos).trans_le hkr,
    w,hw,hw'.trans hrt,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left W pos.le).trans_eq (I w)
  intro u hu hu' U v hv hv'
  have U' : e ≤ |k⁻¹ * X u| := (mul_le_mul_iff_right₀ pos).mp (U.trans_eq (I u).symm)
  have D := H u hu hu' U' v ((mul_le_mul_of_nonneg_right hrt (abs_nonneg u)).trans hv) hv'
  rw [← I v, mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (sub_le_sub_left hrt 1) he.le).trans D) pos.le

def tick (n : ℕ) : ℝ := 10*((1/2:ℝ)^n/200)

def universal (A : FieldOfForms E) (ω : ℕ → ℝ → ℝ) : Prop :=
  ∀ a : E, a ≠ 0 → ∀ G : ℝ → ℝ, Differentiable ℝ G →
    (∀ x : I01, deriv G x = A x a) →
    ∀ p ∈ Ioo (0:ℝ) 1, ∀ f : ℝ → ℝ, Differentiable ℝ f →
      LocalRate ω f p → roughness (G+f) p = 1

def tests (L : ℕ → E →L[ℝ] ℝ) (ω : ℕ → ℝ → ℝ)
    (i : ℕ × ℕ × ℕ) : Set (FieldOfForms E) :=
  interior {A | protects (L i.1) (i.2.1+1 : ℝ) (tick i.2.2) (envelope ω i.2.2) A}

theorem tick_limit : Tendsto tick atTop (𝓝 0) := by
  have A : Tendsto (fun n : ℕ => (1/2:ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  unfold tick
  simpa using (A.div_const 200).const_mul 10

theorem tests_dense (L : ℕ → E →L[ℝ] ℝ) {ω : ℕ → ℝ → ℝ}
    (hω : ∀ n, Tendsto (ω n) (𝓝[>] 0) (𝓝 0)) :
    Dense (⋂ i, tests L ω i) := by
  let _ : TopologicalSpace.IsCompletelyPseudoMetrizableSpace (FieldOfForms E) :=
    ⟨inferInstance,rfl,(inferInstance : CompleteSpace (FieldOfForms E))⟩
  refine dense_iInter_of_isOpen (fun _ => isOpen_interior) ?_
  rintro ⟨j,m,n⟩
  refine dense_forms (L j) (m := (m:ℝ)+1) (b := (1/2:ℝ)^n/200) (by positivity)
    (envelope_limit hω n) (by positivity) ?_
  have hu : (1/2:ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

theorem protects_universal {L : ℕ → E →L[ℝ] ℝ} (hL : ∀ a, a ≠ 0 → ∃ i, L i a ≠ 0)
    {ω : ℕ → ℝ → ℝ} {A : FieldOfForms E} (hA : A ∈ ⋂ j, tests L ω j) : universal A ω := by
  intro a ha G hG hD p hp f hf h
  obtain ⟨i,hi⟩ := hL a ha
  let k := L i a
  have hk : k ≠ 0 := hi
  let v := k⁻¹ • a
  have hv : L i v = 1 := by rw [show v = k⁻¹ • a from rfl,map_smul,smul_eq_mul]; exact inv_mul_cancel₀ hk
  obtain ⟨m,hm⟩ := exists_nat_gt ‖v‖
  have scaled : LocalRate ω (fun x => k⁻¹ * f x) p := by
    obtain ⟨j,C,r,hr,H⟩ := h
    refine ⟨j,|k⁻¹| * C,r,hr,fun u hu hu' => ?_⟩
    rw [err_scale hf,abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (H u hu hu') (abs_nonneg _)
  have hpos : 0 < min p (1-p) := lt_min hp.1 (sub_pos.mpr hp.2)
  apply full_of_hit (hG.add hf) hp
  intro d hd
  have lim : Tendsto (fun n => |k| * tick n) atTop (𝓝 0) := by simpa using tick_limit.const_mul |k|
  obtain ⟨n,⟨hn,hn'⟩,hR⟩ := (((tick_limit.eventually (gt_mem_nhds
    (lt_min hpos (half_pos hd)))).and (lim.eventually (gt_mem_nhds (half_pos hd)))).and
    scaled.eventual).exists
  obtain ⟨np,nd⟩ := lt_min_iff.mp hn
  have P : protects (L i) ((m:ℝ)+1) (tick n) (envelope ω n) A := interior_subset (mem_iInter.mp hA (i,m,n))
  refine ⟨d/2,half_pos hd,half_lt_self hd,hit_rescale hk nd.le (le_of_lt hn') ?_⟩
  refine P v (by linarith) hv (fun x => k⁻¹ * G x) (by fun_prop) ?_
    p hp np _ ?_
  · intro x
    rw [deriv_const_mul _ (hG x),hD]
    exact (map_smul (A x) k⁻¹ a).symm
  intro u hu hu'
  rw [err_scale hG,err_add hG hf,mul_add,add_sub_cancel_left,← err_scale hf]
  exact hR u hu hu'

/-- Countably many real functionals separating the origin suffice for a
residual family of simultaneously rough vector evaluations. -/
theorem generic_universal (L : ℕ → E →L[ℝ] ℝ) (hL : ∀ a, a ≠ 0 → ∃ i, L i a ≠ 0)
    (ω : ℕ → ℝ → ℝ) (hω : ∀ n, Tendsto (ω n) (𝓝[>] 0) (𝓝 0)) :
    ∃ U : ℕ × ℕ × ℕ → Set (FieldOfForms E), (∀ i, IsOpen (U i)) ∧
      Dense (⋂ i, U i) ∧ ∀ A ∈ ⋂ i, U i, universal A ω :=
  ⟨tests L ω,fun _ => isOpen_interior,tests_dense L hω,fun _ h => protects_universal hL h⟩

/-! ## Realizing prescribed bounded sampling operators -/

theorem eval_norm (A : FieldOfForms E) (a : E) :
    ‖evaluate A a‖ ≤ ‖A‖ * ‖a‖ := by
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x => ?_
  exact ((A x).le_opNorm a).trans (mul_le_mul_of_nonneg_right (A.norm_coe_le_norm x) (norm_nonneg _))

def evalOp (A : FieldOfForms E) : E →L[ℝ] SegmentSlope := by
  refine LinearMap.mkContinuous { toFun := evaluate A, map_add' := ?_, map_smul' := ?_ }
    ‖A‖ (eval_norm A)
  · exact fun _ _ => ContinuousMap.ext fun x => map_add (A x) _ _
  exact fun _ _ => ContinuousMap.ext fun x => map_smul (A x) _ _

def baseOp (A : FieldOfForms E) : E →L[ℝ] SegmentSlope := by
  refine LinearMap.mkContinuous
    { toFun := fun a => (ContinuousMap.const I01 (A origin a) : SegmentSlope)
      map_add' := ?_
      map_smul' := ?_ } ‖A‖ ?_
  · exact fun _ _ => ContinuousMap.ext fun _ => map_add (A origin) _ _
  · exact fun _ _ => ContinuousMap.ext fun _ => map_smul (A origin) _ _
  intro a
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun _ => ?_
  exact ((A origin).le_opNorm a).trans (mul_le_mul_of_nonneg_right (A.norm_coe_le_norm origin) (norm_nonneg _))

def adjust (A : FieldOfForms E) (S : E →L[ℝ] NullSpace) : E →L[ℝ] SegmentSlope :=
  (evalOp A - baseOp A) + extend.comp (S - sampling.comp (evalOp A))

theorem adjust_eval (A : FieldOfForms E) (S : E →L[ℝ] NullSpace) (a : E) (x : I01) :
    adjust A S a x = A x a - A origin a + interpolate (S a - sample (evaluate A a)) x :=
  rfl

theorem adjust_origin (A : FieldOfForms E) (S : E →L[ℝ] NullSpace) (a : E) :
    adjust A S a origin = 0 := by
  rw [adjust_eval,sub_self,zero_add]
  exact interpolate_zero _

theorem adjust_node (A : FieldOfForms E) (S : E →L[ℝ] NullSpace) (a : E) (n : ℕ) :
    adjust A S a (node n) = S a n := by
  rw [adjust_eval]
  change A (node n) a - A origin a + interpolate (S a - sample (evaluate A a)) (knot n) = _
  rw [interpolate_knot]
  change A (node n) a - A origin a + (S a n - (A (node n) a - A origin a)) = _
  abel

theorem sampling_adjust (A : FieldOfForms E) (S : E →L[ℝ] NullSpace) (a : E) :
    sampling (adjust A S a) = S a := by
  refine ZeroAtInftyContinuousMap.ext fun n => ?_
  change adjust A S a (node n) - adjust A S a origin = S a n
  rw [adjust_node,adjust_origin,sub_zero]

theorem base_norm (A : FieldOfForms E) (a : E) : ‖baseOp A a‖ ≤ ‖A‖ * ‖a‖ := by
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun _ => ?_
  exact ((A origin).le_opNorm a).trans (mul_le_mul_of_nonneg_right (A.norm_coe_le_norm origin) (norm_nonneg _))

theorem adjust_bound (A : FieldOfForms E) (S : E →L[ℝ] NullSpace) (a : E) :
    ‖adjust A S a‖ ≤ ‖S a‖ + 4 * ‖A‖ * ‖a‖ := by
  change ‖(evaluate A a - baseOp A a) + extend (S a - sample (evaluate A a))‖ ≤ _
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_sub_le _ _) ((extend_bound _).trans (norm_sub_le _ _))).trans
  linarith only [eval_norm A a,base_norm A a,sample_bound (evaluate A a)]

/-! ## Stability under a local Lipschitz correction -/

def plusLinear (ω : ℕ → ℝ → ℝ) (n : ℕ) (t : ℝ) := |t| + |ω n t|

def good (T : E →L[ℝ] SegmentSlope) (ω : ℕ → ℝ → ℝ) : Prop :=
  ∀ a : E, a ≠ 0 → ∀ G : ℝ → ℝ, Differentiable ℝ G →
    (∀ x : I01, deriv G x = T a x) →
    ∀ p ∈ Ioo (0:ℝ) 1, ∀ f : ℝ → ℝ, Differentiable ℝ f →
      LocalRate ω f p → roughness (G+f) p = 1

theorem plusLinear_limit {ω : ℕ → ℝ → ℝ}
    (hω : ∀ n, Tendsto (ω n) (𝓝[>] 0) (𝓝 0)) (j : ℕ) :
    Tendsto (plusLinear ω j) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  unfold plusLinear
  simpa using h.abs.add (hω j).abs

theorem local_lip_error {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) {G : ℝ → ℝ}
    (hG : Differentiable ℝ G) (a : NullSpace) (b : ℝ)
    (hD : ∀ x : I01, deriv G x = interpolate a x - b) :
    ∃ L r : ℝ, 0 ≤ L ∧ 0 < r ∧ ∀ u : ℝ, u ≠ 0 → |u| < r →
      |err G p u| ≤ L * |u| := by
  have h := hp.1
  let L := 2 * (‖a‖ * (12/p))
  have hL : 0 ≤ L := by unfold L; positivity
  refine ⟨L,min (p/2) (1-p),hL,lt_min (half_pos h) (sub_pos.mpr hp.2),?_⟩
  intro u hu hu'
  obtain ⟨x,hx,hx',e⟩ := sec_mvt hG p hu
  have U := abs_lt.mp (hu'.trans_le (min_le_left _ _))
  have V := abs_lt.mp (hu'.trans_le (min_le_right _ _))
  have low : p/2 ≤ x := (le_min (half_le_self h.le) (by linarith)).trans hx
  have X : x ∈ Icc (0:ℝ) 1 := ⟨(half_pos h).le.trans low,
    hx'.trans (max_le hp.2.le (by linarith))⟩
  have ex : deriv G x = interpolate a x - b := hD ⟨x,X⟩
  have ep : deriv G p = interpolate a p - b := hD ⟨p,h.le,hp.2.le⟩
  rw [err_eq _ _ hu,e,ex,ep,sub_sub_sub_cancel_right]
  refine (interpolate_lip a h low (half_le_self h.le)).trans (mul_le_mul_of_nonneg_left ?_ hL)
  exact (segment_point (p := p) ⟨h.le,hp.2.le⟩ ((hu'.trans_le (min_le_left _ _)).trans (by linarith [hp.2] : p/2 < 1)).le hx hx').2

theorem rate_add_lip {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) {G f : ℝ → ℝ}
    (hG : Differentiable ℝ G) (a : NullSpace) (b : ℝ)
    (hD : ∀ x : I01, deriv G x = interpolate a x - b) (hf : Differentiable ℝ f)
    {ω : ℕ → ℝ → ℝ} (h : LocalRate ω f p) : LocalRate (plusLinear ω) (G+f) p := by
  obtain ⟨L,r,hL,hr,H⟩ := local_lip_error hp hG a b hD
  obtain ⟨j,C,s,hs,S⟩ := h
  refine ⟨j,max L C,min r s,lt_min hr hs,?_⟩
  intro u hu hu'
  obtain ⟨ur,us⟩ := lt_min_iff.mp hu'
  rw [err_add hG hf,plusLinear,abs_abs,abs_of_nonneg (add_nonneg (abs_nonneg u) (abs_nonneg (ω j |u|))),mul_add]
  exact (abs_add_le _ _).trans (add_le_add
    ((H u hu ur).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)))
    ((S u hu us).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))))

theorem adjust_good {A : FieldOfForms E} {ω : ℕ → ℝ → ℝ}
    (hA : universal A (plusLinear ω)) (S : E →L[ℝ] NullSpace) :
    good (adjust A S) ω := by
  intro a ha G hG hD p hp f hf h
  let F := primitive (pad (evaluate A a))
  have hF := (primitive_smooth (pad (evaluate A a))).diff
  have hF' : ∀ x : I01, deriv F x = A x a := fun x => (primitive_has _ x).deriv.trans (pad_val (evaluate A a) x.property)
  have D (x : I01) : deriv (G-F) x =
      interpolate (S a - sample (evaluate A a)) x - A origin a := by
    rw [deriv_sub (hG x) (hF x),hD x,hF' x,adjust_eval]
    abel
  have U := hA a ha F hF hF' p hp (G-F+f) ((hG.sub hF).add hf) (rate_add_lip hp (hG.sub hF) _ _ D hf h)
  rwa [show F + (G-F+f) = G+f by abel] at U

theorem small_universal (L : ℕ → E →L[ℝ] ℝ)
    (hL : ∀ a, a ≠ 0 → ∃ i, L i a ≠ 0)
    {ω : ℕ → ℝ → ℝ} (hω : ∀ n, Tendsto (ω n) (𝓝[>] 0) (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ A : FieldOfForms E, universal A ω ∧ ‖A‖ < ε := by
  obtain ⟨U,_,D,H⟩ := generic_universal L hL ω hω
  obtain ⟨A,hb,hA⟩ := (Metric.dense_iff (s := ⋂ i, U i)).mp D 0 ε hε
  refine ⟨A,H A hA,?_⟩
  have h : dist A 0 < ε := Metric.mem_ball.mp hb
  exact (dist_zero_right A).symm.trans_lt h

/-- Arbitrary bounded linear interpolation data on the dyadic nodes. The
extra norm cost can be made as small as desired, uniformly on the unit ball.
The genericity assumption on E is only countable separation at the origin. -/
theorem interpolate_linear (L : ℕ → E →L[ℝ] ℝ)
    (hL : ∀ a, a ≠ 0 → ∃ i, L i a ≠ 0) (S : E →L[ℝ] NullSpace)
    {ω : ℕ → ℝ → ℝ} (hω : ∀ n, Tendsto (ω n) (𝓝[>] 0) (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : E →L[ℝ] SegmentSlope, good T ω ∧
      ∀ a : E, T a origin = 0 ∧ (∀ n, T a (node n) = S a n) ∧
        ‖T a‖ ≤ ‖S a‖ + ε * ‖a‖ := by
  obtain ⟨A,hA,B⟩ := small_universal L hL (plusLinear_limit hω) (show 0 < ε/4 by positivity)
  refine ⟨adjust A S,adjust_good hA S,fun a => ⟨adjust_origin _ _ _,adjust_node _ _ _,?_⟩⟩
  exact (adjust_bound A S a).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)))

/-! ## Separable spaces -/

theorem zero_rate (ω : ℕ → ℝ → ℝ) (p : ℝ) : LocalRate ω 0 p := by
  refine ⟨0,0,1,zero_lt_one,fun u _ _ => ?_⟩
  simp [err,rem]

theorem zero_roughness (p : ℝ) : roughness 0 p = 0 := by
  simp [roughness,ratio,rem]

theorem good.injective {ω : ℕ → ℝ → ℝ} {T : E →L[ℝ] SegmentSlope}
    (hT : good T ω) : Function.Injective T := by
  intro x y hxy
  by_contra h
  have he : T (x-y) = 0 := by rw [map_sub,hxy,sub_self]
  have hx := hT (x-y) (sub_ne_zero.mpr h) 0 Smooth.zero.diff
    (fun x => by simp [he]) (1/2) (by norm_num) 0 Smooth.zero.diff (zero_rate _ _)
  simp [zero_roughness] at hx

theorem separable_coordinates [TopologicalSpace.SeparableSpace E] :
    ∃ L : ℕ → E →L[ℝ] ℝ, ∀ a, a ≠ 0 → ∃ i, L i a ≠ 0 := by
  let z := TopologicalSpace.denseSeq E
  have F (n : ℕ) : ∃ f : E →L[ℝ] ℝ, ‖f‖ ≤ 1 ∧ f (z n) = ‖z n‖ := by
    by_cases h : z n = 0
    · exact ⟨0,by simp,by simp [h]⟩
    obtain ⟨f,hf,he⟩ := exists_dual_vector ℝ (z n) (norm_ne_zero_iff.mpr h)
    exact ⟨f,hf.le,by simpa using he⟩
  choose L hL he using F
  refine ⟨L,?_⟩
  intro a ha
  obtain ⟨i,h⟩ := (TopologicalSpace.denseRange_denseSeq E).exists_dist_lt a (half_pos (norm_pos_iff.mpr ha))
  refine ⟨i,?_⟩
  intro e
  have H := ((L i).le_opNorm (a-z i)).trans (mul_le_of_le_one_left (norm_nonneg _) (hL i))
  rw [map_sub,e,zero_sub,norm_neg,he,norm_norm] at H
  have h' : ‖a - z i‖ < ‖a‖/2 := (dist_eq_norm _ _).symm.trans_lt h
  linarith [norm_sub_norm_le a (z i)]

theorem interpolate_separable [TopologicalSpace.SeparableSpace E]
    (S : E →L[ℝ] NullSpace) {ω : ℕ → ℝ → ℝ}
    (hω : ∀ n, Tendsto (ω n) (𝓝[>] 0) (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : E →L[ℝ] SegmentSlope, Function.Injective T ∧ good T ω ∧
      ∀ a : E, T a origin = 0 ∧ (∀ n, T a (node n) = S a n) ∧
        ‖T a‖ ≤ ‖S a‖ + ε * ‖a‖ := by
  obtain ⟨L,hL⟩ := separable_coordinates (E := E)
  obtain ⟨T,hT,B⟩ := interpolate_linear L hL S hω hε
  exact ⟨T,hT.injective,hT,B⟩

/-- An almost isometric complemented copy of c₀. The projection has norm
at most 2(1 + ε). Its sampling coordinates do not depend on ε or the moduli. -/
theorem complemented {ω : ℕ → ℝ → ℝ}
    (hω : ∀ n, Tendsto (ω n) (𝓝[>] 0) (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : NullSpace →L[ℝ] SegmentSlope, good T ω ∧
      (∀ a : NullSpace, T a origin = 0 ∧ (∀ n, T a (node n) = a n) ∧
        ‖a‖ ≤ ‖T a‖ ∧ ‖T a‖ ≤ (1+ε) * ‖a‖) ∧
      Function.LeftInverse sampling T ∧ IsClosedEmbedding T ∧ IsClosed (range T) ∧
      range (retract T) = range T ∧
      (∀ v, retract T (retract T v) = retract T v) ∧
      ‖retract T‖ ≤ 2 * (1+ε) := by
  obtain ⟨T,hT,G⟩ := interpolate_linear coordinate coordinates_separate
    (ContinuousLinearMap.id ℝ NullSpace) hω hε
  have B (a : NullSpace) : ‖T a‖ ≤ (1+ε) * ‖a‖ := by
    rw [add_mul,one_mul]
    exact (G a).2.2
  have H : Function.LeftInverse sampling T := by
    intro a
    refine ZeroAtInftyContinuousMap.ext fun n => ?_
    change T a (node n) - T a origin = a n
    rw [(G a).1,sub_zero]
    exact (G a).2.1 n
  obtain ⟨emb,closed,ran,fix,norm⟩ := projection H
  refine ⟨T,hT,fun a => ⟨(G a).1,(G a).2.1,lower_bound (G a).2.1,B a⟩,H,emb,closed,ran,fix,?_⟩
  exact norm.trans (mul_le_mul_of_nonneg_left (T.opNorm_le_bound (by positivity) B) (by norm_num))

/-! ## Auxiliary parameters and roughness of primitives -/

def pairTests (L : ℕ → E →L[ℝ] ℝ) (n : ℕ) : E × NullSpace →L[ℝ] ℝ :=
  if n % 2 = 0 then (L (n/2)).comp (ContinuousLinearMap.fst ℝ E NullSpace)
  else (coordinate (n/2)).comp (ContinuousLinearMap.snd ℝ E NullSpace)

theorem pair_separate {L : ℕ → E →L[ℝ] ℝ} (hL : ∀ x, x ≠ 0 → ∃ i, L i x ≠ 0)
    (x : E × NullSpace) (hx : x ≠ 0) : ∃ i, pairTests L i x ≠ 0 := by
  by_cases h : x.1 = 0
  · have hn : x.2 ≠ 0 := fun e => hx (Prod.ext h e)
    obtain ⟨i,hi⟩ := coordinates_separate x.2 hn
    refine ⟨2*i+1,?_⟩
    unfold pairTests
    split
    · omega
    rw [show (2*i+1)/2 = i by omega]
    exact hi
  obtain ⟨i,hi⟩ := hL _ h
  refine ⟨2*i,?_⟩
  unfold pairTests
  split
  · rw [show (2*i)/2 = i by omega]
    exact hi
  · omega

/-- A free auxiliary parameter leaves an injective linear family over each
prescribed null sequence, including the all-zero data. -/
theorem free_parameter (L : ℕ → E →L[ℝ] ℝ)
    (hL : ∀ x, x ≠ 0 → ∃ i, L i x ≠ 0) {ω : ℕ → ℝ → ℝ}
    (hω : ∀ n, Tendsto (ω n) (𝓝[>] 0) (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : E × NullSpace →L[ℝ] SegmentSlope, Function.Injective T ∧ good T ω ∧
      ∀ (b : E) (a : NullSpace), T (b,a) origin = 0 ∧ (∀ n, T (b,a) (node n) = a n) ∧
        ‖a‖ ≤ ‖T (b,a)‖ ∧ ‖T (b,a)‖ ≤ ‖a‖ + ε * max ‖b‖ ‖a‖ := by
  obtain ⟨T,hT,H⟩ := interpolate_linear (pairTests L) (pair_separate hL)
    (ContinuousLinearMap.snd ℝ E NullSpace) hω hε
  refine ⟨T,hT.injective,hT,?_⟩
  intro b a
  obtain ⟨h,v,N⟩ := H (b,a)
  exact ⟨h,v,lower_bound v,N⟩

def integrate (v : SegmentSlope) := primitive (pad v)

theorem integrate_reg (v : SegmentSlope) :
    ContDiff ℝ 1 (integrate v) ∧ (∀ x : I01, deriv (integrate v) x = v x) ∧
      (∀ x : ℝ, |deriv (integrate v) x| ≤ ‖v‖) := by
  have h := primitive_smooth (pad v)
  refine ⟨contDiff_one_iff_deriv.mpr ⟨h.diff,h.cont⟩,
    fun x => (primitive_has (pad v) x).deriv.trans (pad_val v x.property),?_⟩
  intro x
  rw [integrate,(primitive_has (pad v) x).deriv,← Real.norm_eq_abs]
  exact v.norm_coe_le_norm _

theorem good.all_rough {T : E →L[ℝ] SegmentSlope} {ω : ℕ → ℝ → ℝ}
    (hT : good T ω) {a : E} (ha : a ≠ 0) (p : ℝ) (hp : p ∈ Ioo (0:ℝ) 1) :
    roughness (integrate (T a)) p = 1 := by
  obtain ⟨hG,hD,_⟩ := integrate_reg (T a)
  simpa using hT a ha _ (hG.differentiable (by norm_num)) hD p hp 0 Smooth.zero.diff (zero_rate _ _)

/-! ## Exact samples and the derivative bound -/

/-- Arbitrarily small slopes vanish at every node and at the origin, while
retaining universal roughness for all the prescribed perturbations. -/
theorem free_slope {ω : ℕ → ℝ → ℝ}
    (hω : ∀ n, Tendsto (ω n) (𝓝[>] 0) (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ w : SegmentSlope, ‖w‖ < δ ∧ w origin = 0 ∧ (∀ n, w (node n) = 0) ∧
      ∀ p ∈ Ioo (0:ℝ) 1, ∀ f : ℝ → ℝ, Differentiable ℝ f → LocalRate ω f p →
        roughness (integrate w + f) p = 1 := by
  obtain ⟨T,_,hT,H⟩ := interpolate_separable (0 : ℝ →L[ℝ] NullSpace) hω (half_pos hδ)
  obtain ⟨h,v,B⟩ := H 1
  have D : ‖T 1‖ ≤ δ/2 := by simpa using B
  obtain ⟨hG,hD,_⟩ := integrate_reg (T 1)
  exact ⟨T 1,D.trans_lt (half_lt_self hδ),h,v,
    hT 1 one_ne_zero _ (hG.differentiable (by norm_num)) hD⟩

/-- Every convergent sequence, including constant data, is realized by a
single C¹ function of maximal roughness. Its global derivative bound can be
chosen arbitrarily close to the prescribed supremum. -/
theorem exact_samples {a : ℕ → ℝ} {b M δ : ℝ} (ha : Tendsto a atTop (𝓝 b))
    (hM : ∀ n, |a n| ≤ M) (hδ : 0 < δ) {ω : ℕ → ℝ → ℝ}
    (hω : ∀ n, Tendsto (ω n) (𝓝[>] 0) (𝓝 0)) :
    ∃ G : ℝ → ℝ, ContDiff ℝ 1 G ∧ deriv G 0 = b ∧
      (∀ n, deriv G ((1/2:ℝ)^(n+1)) = a n) ∧ (∀ x : ℝ, |deriv G x| < M + δ) ∧
      (∀ p ∈ Ioo (0:ℝ) 1, roughness G p = 1) ∧
      ∀ p ∈ Ioo (0:ℝ) 1, ∀ f : ℝ → ℝ, Differentiable ℝ f →
        LocalRate ω f p → roughness (G + f) p = 1 := by
  obtain ⟨w,hw,h0,hn,H⟩ := free_slope (plusLinear_limit hω) hδ
  let v := bridge a b ha
  obtain ⟨hF,hD,hB⟩ := integrate_reg w
  obtain ⟨hG,hV,hC⟩ := integrate_reg v
  have dF := hF.differentiable (by norm_num)
  have dG := hG.differentiable (by norm_num)
  have D (x : I01) : deriv (integrate w + integrate v) x = w x + v x := by
    rw [deriv_add (dF x) (dG x),hD x,hV x]
  have V (x : I01) : deriv (integrate v) x = interpolate (data a b ha) x - (-b) := by
    rw [hV x,sub_neg_eq_add]
    rfl
  have P (p : ℝ) (hp : p ∈ Ioo (0:ℝ) 1) (f : ℝ → ℝ) (hf : Differentiable ℝ f)
      (hf' : LocalRate ω f p) : roughness (integrate w + integrate v + f) p = 1 := by
    rw [add_assoc]
    exact H p hp _ (dG.add hf) (rate_add_lip hp dG _ _ V hf hf')
  refine ⟨integrate w + integrate v,hF.add hG,?_,?_,?_,?_,P⟩
  · change deriv _ (origin:ℝ) = b
    rw [D origin,h0,zero_add]
    exact (bridge_values ha).1
  · intro n
    change deriv _ ((node n):ℝ) = a n
    rw [D (node n),hn,zero_add]
    exact (bridge_values ha).2 n
  · intro x
    rw [deriv_add (dF x) (dG x)]
    have U : |deriv (integrate v) x| ≤ M := (hC x).trans (bridge_norm ha hM)
    exact (abs_add_le _ _).trans_lt (by linarith [hB x])
  intro p hp
  simpa using P p hp 0 Smooth.zero.diff (zero_rate _ _)

theorem samples_necessary {G : ℝ → ℝ} {a : ℕ → ℝ} {b : ℝ}
    (hG : ContDiff ℝ 1 G) (h : deriv G 0 = b) (H : ∀ n, deriv G ((1/2:ℝ)^(n+1)) = a n) :
    Tendsto a atTop (𝓝 b) := by
  have D := (contDiff_one_iff_deriv.mp hG).2
  rw [← h,show a = deriv G ∘ knot from funext fun i => (H i).symm]
  exact (D.tendsto 0).comp knot_limit

/-- No condition on the prescribed derivative data besides convergence is
needed, even with simultaneous perturbations by a fixed σ-compact family. -/
theorem samples_iff (a : ℕ → ℝ) (b M : ℝ) (hM : ∀ n, |a n| ≤ M)
    (K : ℕ → Set SegmentSlope) (hc : ∀ n, IsCompact (K n)) :
    Tendsto a atTop (𝓝 b) ↔
      ∀ δ : ℝ, 0 < δ → ∃ G : ℝ → ℝ, ContDiff ℝ 1 G ∧ deriv G 0 = b ∧
        (∀ n, deriv G ((1/2:ℝ)^(n+1)) = a n) ∧ (∀ x : ℝ, |deriv G x| < M + δ) ∧
        (∀ p ∈ Ioo (0:ℝ) 1, roughness G p = 1) ∧
        ∀ f : ℝ → ℝ, Differentiable ℝ f →
          (∃ v ∈ ⋃ n, K n, ∀ x : I01, deriv f x = v x) →
            ∀ p ∈ Ioo (0:ℝ) 1, roughness (G+f) p = 1 := by
  constructor
  · intro ha δ hδ
    obtain ⟨G,d,h,v,B,R,H⟩ := exact_samples ha hM hδ
      (ω := fun j => modulus (K j)) (fun j => modulus_limit (hc j))
    refine ⟨G,d,h,v,B,R,?_⟩
    rintro f hf ⟨g,hg,D⟩ p hp
    obtain ⟨n,hn⟩ := mem_iUnion.mp hg
    exact H p hp f hf (rate_of_compact hc hf hp hn D)
  intro h
  obtain ⟨G,d,h0,v,_⟩ := h 1 zero_lt_one
  exact samples_necessary d h0 v

theorem complemented_sigmaCompact (K : ℕ → Set SegmentSlope) (hc : ∀ n, IsCompact (K n))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : NullSpace →L[ℝ] SegmentSlope,
      (∀ a : NullSpace, T a origin = 0 ∧ (∀ n, T a (node n) = a n) ∧
        ‖a‖ ≤ ‖T a‖ ∧ ‖T a‖ ≤ (1+ε) * ‖a‖) ∧
      Function.LeftInverse sampling T ∧ IsClosedEmbedding T ∧ IsClosed (range T) ∧
      range (retract T) = range T ∧
      (∀ v, retract T (retract T v) = retract T v) ∧
      ‖retract T‖ ≤ 2 * (1+ε) ∧
      ∀ a : NullSpace, a ≠ 0 → ContDiff ℝ 1 (integrate (T a)) ∧
        (∀ x : I01, deriv (integrate (T a)) x = T a x) ∧
        (∀ p ∈ Ioo (0:ℝ) 1, roughness (integrate (T a)) p = 1) ∧
        ∀ f : ℝ → ℝ, Differentiable ℝ f →
          (∃ v ∈ ⋃ n, K n, ∀ x : I01, deriv f x = v x) →
            ∀ p ∈ Ioo (0:ℝ) 1, roughness (integrate (T a)+f) p = 1 := by
  obtain ⟨T,hT,V,I,C,R,H,P,N⟩ := complemented (ω := fun j => modulus (K j))
    (fun j => modulus_limit (hc j)) hε
  refine ⟨T,V,I,C,R,H,P,N,?_⟩
  intro a ha
  obtain ⟨hG,hD,_⟩ := integrate_reg (T a)
  refine ⟨hG,hD,hT.all_rough ha,?_⟩
  rintro f hf ⟨v,hv,D⟩ p hp
  obtain ⟨j,hj⟩ := mem_iUnion.mp hv
  exact hT a ha _ (hG.differentiable (by norm_num)) hD p hp f hf (rate_of_compact hc hf hp hj D)

/-- A projection with an explicit sampling formula, including its operator norm bound. -/
theorem complemented_samples (K : ℕ → Set SegmentSlope) (hc : ∀ n, IsCompact (K n))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (z : I01) (d : ℕ → I01) (T : NullSpace →L[ℝ] SegmentSlope)
      (S : SegmentSlope →L[ℝ] NullSpace) (P : SegmentSlope →L[ℝ] SegmentSlope),
      (z : ℝ) = 0 ∧ (∀ n, (d n : ℝ) = (1/2:ℝ)^(n+1)) ∧
      (∀ v n, S v n = v (d n) - v z) ∧ ‖S‖ ≤ 2 ∧ P = T.comp S ∧
      (∀ a : NullSpace, T a z = 0 ∧ (∀ n, T a (d n) = a n) ∧
        ‖a‖ ≤ ‖T a‖ ∧ ‖T a‖ ≤ (1+ε) * ‖a‖) ∧
      Function.LeftInverse S T ∧ IsClosedEmbedding T ∧ IsClosed (range T) ∧
      range (P) = range T ∧
      (∀ v, P (P v) = P v) ∧
      ‖P‖ ≤ 2 * (1+ε) ∧
      ∀ a : NullSpace, a ≠ 0 → ContDiff ℝ 1 (integrate (T a)) ∧
        (∀ x : I01, deriv (integrate (T a)) x = T a x) ∧
        (∀ p ∈ Ioo (0:ℝ) 1, roughness (integrate (T a)) p = 1) ∧
        ∀ f : ℝ → ℝ, Differentiable ℝ f →
          (∃ v ∈ ⋃ n, K n, ∀ x : I01, deriv f x = v x) →
            ∀ p ∈ Ioo (0:ℝ) 1, roughness (integrate (T a)+f) p = 1 := by
  obtain ⟨T,V,I,C,R,H,P,N,F⟩ := complemented_sigmaCompact K hc hε
  exact ⟨origin,node,T,sampling,retract T,rfl,fun _ => rfl,fun _ _ => rfl,
    sampling_bound,rfl,V,I,C,R,H,P,N,F⟩

end Interpolate
end Rough
end
