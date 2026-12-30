module

public import Math.Analysis.EverywhereRoughness.Packets
public import Math.Library.Analysis.DyadicSampling
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Topology.Baire.CompleteMetrizable

@[expose] public section


open Filter Topology Set MeasureTheory OMA.S_mo_350221
noncomputable section
namespace Rough

/-! ## Simultaneous perturbations on a residual set of bounded continuous slopes

An oscillation packet with independently chosen radius is enough. We use
its stability margin to absorb first a continuous background slope and
then an arbitrary differentiable perturbation with a prescribed local rate.
The successive pointwise choices can depend on the perturbation.
-/

theorem uniformPacket {b : ℝ} (hb : 0 < b) (hb' : b < 1/100) :
    ∃ n : ℕ, ∃ c > (0:ℝ), ∀ R : ℝ, 0 < R → R ≤ b →
      ∃ Q, Smooth Q ∧ (∀ x, |deriv Q x| ≤ 4*n) ∧
        ∀ x ∈ unitSeg, Robust (10*b) R (4*n+3) c (err Q x) := by
  obtain ⟨μ,c,F,C⟩ := cell_exists hb hb'
  have hm := C.pos
  obtain ⟨n,hn⟩ := exists_nat_gt (1000/(b*μ))
  have hbig : 1000 ≤ b*(n*μ) := by
    rw [div_lt_iff₀ (mul_pos hb hm)] at hn
    linarith
  let δ := 1/((n:ℝ)+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : (n:ℝ)*δ ≤ 1 := by
    unfold δ
    field_simp
    linarith
  let m : ℕ → ℝ := Nat.rec 1 (fun _ x => budget b μ δ c x)
  have pos (j : ℕ) : 0 < m j := by
    induction j
    · exact one_pos
    rename_i j ih
    change 0 < budget b μ δ c (m j)
    have hc := C.margin
    unfold budget
    positivity
  refine ⟨n,min (m n) 1,lt_min (pos _) one_pos,fun R hr hr' => ?_⟩
  have all (j : ℕ) : ∃ K V Q, Progress 0 b μ R δ j K V (m j) Q := by
    induction j
    · refine ⟨_,_,_,start_progress Smooth.zero hb hr ?_ μ δ⟩
      intro p _ u _ _
      simp [err,rem]
    rename_i j ih
    obtain ⟨K,V,Q,H⟩ := ih
    exact progress_step C H hb hb' hδ hr hr'
  obtain ⟨K,V,Q,E⟩ := all n
  refine ⟨Q,E.reg,fun x => ?_,progress_finish C E hb hb' hr hr' hbig hδ'⟩
  simpa using E.change x

abbrev Slope := BoundedContinuousFunction ℝ ℝ

def primitive (g : Slope) (x : ℝ) := ∫ t in (0:ℝ)..x, g t

def Protected (ω : ℝ → ℝ) (a : ℝ) (g : Slope) : Prop :=
  ∀ p ∈ unitSeg, ∀ Y : ℝ → ℝ,
    (∀ u : ℝ, u ≠ 0 → |u| ≤ a → |Y u - err (primitive g) p u| ≤ ω |u|) →
      Hit a a a Y

theorem primitive_has (g : Slope) (x : ℝ) : HasDerivAt (primitive g) (g x) x := by
  exact intervalIntegral.integral_hasDerivAt_right (g.continuous.intervalIntegrable 0 x)
    (g.continuous.stronglyMeasurable.stronglyMeasurableAtFilter) g.continuous.continuousAt

theorem primitive_smooth (g : Slope) : Smooth (primitive g) := by
  refine ⟨fun x => (primitive_has g x).differentiableAt,?_⟩
  rw [show deriv (primitive g) = ⇑g from funext (fun x => (primitive_has g x).deriv)]
  exact g.continuous

theorem smallPacket {b r : ℝ} (hb : 0 < b) (hb' : b < 1/100) (hr : 0 < r) :
    ∃ c > (0:ℝ), ∀ R : ℝ, 0 < R → R ≤ b →
      ∃ Q, Smooth Q ∧ (∀ x, |deriv Q x| ≤ r) ∧
        ∀ x ∈ unitSeg, Robust (10*b) R (10*b) c (err Q x) := by
  obtain ⟨n,c,hc,H⟩ := uniformPacket hb hb'
  let k := min (10*b) r / (4*n+3)
  have hk : 0 < k := by unfold k; positivity
  have e : k*(4*n+3) = min (10*b) r := div_mul_cancel₀ _ (by positivity)
  refine ⟨k*c,mul_pos hk hc,fun R hR hR' => ?_⟩
  obtain ⟨Q,hQ,G,L⟩ := H R hR hR'
  refine ⟨_,hQ.scale k,fun x => ?_,fun x hx => ?_⟩
  · rw [deriv_const_mul _ (hQ.diff x),abs_mul,abs_of_pos hk]
    exact (mul_le_mul_of_nonneg_left (G x) hk.le).trans (by linarith [min_le_right (10*b) r])
  apply (L x hx).rescale (r := 1) (d := 0) one_ne_zero hk (by simp)
    (e.trans_le (min_le_left _ _)) (by simp)
  intro u _ _
  simp [err_scale hQ.diff]

theorem err_stability {f g : ℝ → ℝ} (hf : Smooth f) (hg : Smooth g)
    {r : ℝ} (h : ∀ x, |deriv f x - deriv g x| ≤ r)
    (p u : ℝ) (hu : u ≠ 0) : |err f p u - err g p u| ≤ 2*r := by
  have D : ∀ x, |deriv (f-g) x| ≤ r := by
    intro x
    rw [deriv_sub (hf.diff x) (hg.diff x)]
    exact h x
  have H := sec_bound (hf.diff.sub hg.diff) hu D p
  rw [err_eq _ _ hu,err_eq _ _ hu,sub_sub_sub_comm,two_mul]
  apply (abs_sub _ _).trans
  refine add_le_add ?_ (h p)
  have E : sec f p u - sec g p u = sec (f-g) p u := by
    unfold sec
    simp only [Pi.sub_apply]
    ring
  exact E.symm ▸ H

theorem derivative_as_slope {Q : ℝ → ℝ} {r : ℝ} (hq : Smooth Q)
    (h : ∀ x, |deriv Q x| ≤ r) : ∃ g : Slope, ∀ x, g x = deriv Q x := by
  refine ⟨BoundedContinuousFunction.mkOfBound ⟨deriv Q,hq.cont⟩ (r+r) ?_,fun _ => rfl⟩
  intro x y
  rw [Real.dist_eq]
  exact (abs_sub _ _).trans (add_le_add (h x) (h y))

theorem dense_protected {ω : ℝ → ℝ} (hω : Tendsto ω (𝓝[>] 0) (𝓝 0))
    {b : ℝ} (hb : 0 < b) (hb' : b < 1/100) :
    Dense (interior {g : Slope | Protected ω (10*b) g}) := by
  rw [Metric.dense_iff]
  intro g r hr
  obtain ⟨c,hc,H⟩ := smallPacket hb hb' (half_pos hr)
  have hg := primitive_smooth g
  obtain ⟨s,hs,_,L⟩ := hg.small (show 0 < c/4 by positivity)
  obtain ⟨t,ht,Z⟩ := Metric.mem_nhdsWithin_iff.mp (hω.eventually (gt_mem_nhds (show 0 < c/4 by positivity)))
  let R := min (min s b) (t/2)
  have hR : 0 < R := lt_min (lt_min hs hb) (half_pos ht)
  have Rs : R ≤ s := (min_le_left _ _).trans (min_le_left _ _)
  have Rb : R ≤ b := (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨Q,hQ,D,E⟩ := H R hR Rb
  obtain ⟨w,hw⟩ := derivative_as_slope hQ D
  refine ⟨g+w,?_,?_⟩
  · apply Metric.mem_ball.mpr
    refine lt_of_le_of_lt ((BoundedContinuousFunction.dist_le (half_pos hr).le).mpr ?_) (half_lt_self hr)
    intro x
    simp only [Real.dist_eq,BoundedContinuousFunction.add_apply,add_sub_cancel_left,hw]
    exact D x
  rw [mem_interior_iff_mem_nhds]
  refine mem_of_superset (Metric.ball_mem_nhds (g+w) (show 0 < c/8 by positivity)) ?_
  intro l hl p hp Y hY
  have r10 : R ≤ 10*b := by linarith
  have hy : Hit (10*b) R (10*b) Y := by
    apply E p hp
    intro u hu hR'
    have A := hY u hu (hR'.trans r10)
    have B : ω |u| < c/4 := by
      apply Z
      refine ⟨?_,abs_pos.mpr hu⟩
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_abs]
      exact hR'.trans_lt ((min_le_right _ _).trans_lt (half_lt_self ht))
    have C : ∀ x, |deriv (primitive l) x - deriv (primitive g + Q) x| ≤ c/8 := by
      intro x
      rw [deriv_add (hg.diff x) (hQ.diff x), (primitive_has l x).deriv,(primitive_has g x).deriv,← hw]
      have K := (BoundedContinuousFunction.dist_coe_le_dist x).trans (Metric.mem_ball.mp hl).le
      simpa only [Real.dist_eq,BoundedContinuousFunction.add_apply] using K
    have D' := err_stability (primitive_smooth l) (hg.add hQ) C p u hu
    rw [err_add hg.diff hQ.diff] at D'
    have e := L p hp u hu (hR'.trans Rs)
    exact abs_le.mpr ⟨by linarith only [abs_le.mp A,B,abs_le.mp D',abs_le.mp e,hc],
      by linarith only [abs_le.mp A,B,abs_le.mp D',abs_le.mp e,hc]⟩
  obtain ⟨a,ha,ha',x,hx,rx,F,G⟩ := hy
  exact ⟨a,ha,ha',x,hx,rx.trans r10,F,G⟩

theorem generic_protected (ω : ℕ → ℝ → ℝ)
    (hω : ∀ n, Tendsto (ω n) (𝓝[>] 0) (𝓝 0)) :
    ∃ U : ℕ → Set Slope, (∀ n, IsOpen (U n)) ∧ Dense (⋂ n, U n) ∧
      ∀ g ∈ ⋂ n, U n, ∀ p ∈ Ioo (0:ℝ) 1, ∀ f : ℝ → ℝ, Differentiable ℝ f →
        (∀ᶠ n : ℕ in atTop, ∀ u : ℝ, u ≠ 0 → |u| ≤ 10 * ((1/2:ℝ)^n/200) →
            |err f p u| ≤ ω n |u|) →
        roughness (primitive g + f) p = 1 := by
  let b : ℕ → ℝ := fun n => (1/2:ℝ)^n/200
  have hb (n : ℕ) : 0 < b n := by unfold b; positivity
  have hb' (n : ℕ) : b n < 1/100 := by
    have hu : (1/2:ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    unfold b
    linarith
  let U := fun n => interior {g : Slope | Protected (ω n) (10*b n) g}
  have ho (n) : IsOpen (U n) := isOpen_interior
  refine ⟨U,ho,dense_iInter_of_isOpen ho (fun n => dense_protected (hω n) (hb n) (hb' n)),?_⟩
  intro g hg p hp f hf h
  have hd := (primitive_smooth g).diff
  apply full_of_hit (hd.add hf) hp
  intro d hd'
  have T : Tendsto (fun n => 10*b n) atTop (𝓝 0) := by
    have A : Tendsto (fun n : ℕ => (1/2:ℝ)^n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [b] using (A.div_const 200).const_mul 10
  obtain ⟨n,hn,hn'⟩ := ((T.eventually (gt_mem_nhds hd')).and h).exists
  have E : Protected (ω n) (10*b n) g := interior_subset (mem_iInter.mp hg n)
  refine ⟨10*b n,mul_pos (by norm_num) (hb n),hn,E p ⟨hp.1.le,hp.2.le⟩ _ ?_⟩
  intro u hu hu'
  rw [err_add hd hf,add_sub_cancel_left]
  exact hn' _ hu hu'

/-- An arbitrary countable collection of error moduli. The choice of modulus,
constant and neighborhood can depend on the perturbation and the point. -/
def LocalRate (ω : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (p : ℝ) : Prop :=
  ∃ j : ℕ, ∃ C r : ℝ, 0 < r ∧ ∀ u : ℝ, u ≠ 0 → |u| < r →
    |err f p u| ≤ C * |ω j (abs u)|

def envelope (ω : ℕ → ℝ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  n * ∑ j ∈ Finset.range (n+1), |ω j t|

theorem LocalRate.eventual {ω : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {p : ℝ} (h : LocalRate ω f p) :
    ∀ᶠ n : ℕ in atTop, ∀ u : ℝ, u ≠ 0 → |u| ≤ 10 * ((1/2:ℝ)^n/200) →
      |err f p u| ≤ envelope ω n |u| := by
  obtain ⟨j,C,r,hr,H⟩ := h
  obtain ⟨N,hN⟩ := exists_nat_gt C
  have T : Tendsto (fun n : ℕ => 10*((1/2:ℝ)^n/200)) atTop (𝓝 0) := by
    have A : Tendsto (fun n : ℕ => (1/2:ℝ)^n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using (A.div_const 200).const_mul 10
  filter_upwards [T.eventually (gt_mem_nhds hr),eventually_ge_atTop j,eventually_ge_atTop N] with n hn hj hN'
  intro u hu hu'
  have cn : C ≤ (n:ℝ) := hN.le.trans (by exact_mod_cast hN')
  refine (H u hu (hu'.trans_lt hn)).trans ?_
  unfold envelope
  apply mul_le_mul cn _ (abs_nonneg _) (Nat.cast_nonneg n)
  exact Finset.single_le_sum (f := fun i => |ω i (abs u)|) (fun i _ => abs_nonneg _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

theorem envelope_limit {ω : ℕ → ℝ → ℝ} (h : ∀ n, Tendsto (ω n) (𝓝[>] 0) (𝓝 0))
    (n : ℕ) : Tendsto (envelope ω n) (𝓝[>] 0) (𝓝 0) := by
  have A := tendsto_finsetSum (f := fun j t => |ω j t|) (a := fun _ => (0:ℝ))
    (Finset.range (n+1)) (fun j _ => (tendsto_zero_iff_abs_tendsto_zero _).mp (h j))
  simpa using! A.const_mul (n:ℝ)

theorem residual_perturbations (ω : ℕ → ℝ → ℝ) (hω : ∀ j, Tendsto (ω j) (𝓝[>] 0) (𝓝 0)) :
    ∃ U : ℕ → Set Slope, (∀ n, IsOpen (U n)) ∧ Dense (⋂ n, U n) ∧
      ∀ g ∈ ⋂ n, U n, ContDiff ℝ 1 (primitive g) ∧
      ∀ p ∈ Ioo (0:ℝ) 1, ∀ f : ℝ → ℝ, Differentiable ℝ f →
        LocalRate ω f p → roughness (primitive g + f) p = 1 := by
  obtain ⟨U,hU,D,H⟩ := generic_protected _ (envelope_limit hω)
  refine ⟨U,hU,D,fun g hg => ⟨?_,fun p hp f hf L => H g hg p hp f hf L.eventual⟩⟩
  exact contDiff_one_iff_deriv.mpr ⟨(primitive_smooth g).diff,(primitive_smooth g).cont⟩

theorem universal_C1_example (ω : ℕ → ℝ → ℝ) (hω : ∀ j, Tendsto (ω j) (𝓝[>] 0) (𝓝 0)) :
    ∃ G : ℝ → ℝ, ContDiff ℝ 1 G ∧ (∀ p ∈ Ioo (0:ℝ) 1, roughness G p = 1) ∧
      ∀ p ∈ Ioo (0:ℝ) 1, ∀ f : ℝ → ℝ, Differentiable ℝ f →
        LocalRate ω f p → roughness (G + f) p = 1 := by
  obtain ⟨U,_,D,H⟩ := residual_perturbations ω hω
  obtain ⟨g,hg⟩ := D.nonempty
  obtain ⟨hg',L⟩ := H g hg
  refine ⟨primitive g,hg',?_,L⟩
  intro p hp
  have Z : LocalRate ω 0 p := by
    refine ⟨0,0,1,zero_lt_one,fun u _ _ => ?_⟩
    simp [err,rem]
  simpa using L p hp 0 Smooth.zero.diff Z

theorem problem_350221 :
    ∃ f : ℝ → ℝ, DifferentiableOn ℝ f (Set.Icc 0 1) ∧
      ∀ p ∈ Set.Ioo (0 : ℝ) 1, roughness f p = 1 := by
  obtain ⟨f,hf,h,_⟩ := universal_C1_example (fun _ t => t) (fun _ => tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
  exact ⟨f,(contDiff_one_iff_deriv.mp hf).1.differentiableOn,h⟩

def oscillations (K : Set SegmentSlope) (r : ℝ) : Set ℝ :=
  insert 0 {d | ∃ g ∈ K, ∃ x y : ↥(Icc (0:ℝ) 1), dist x y ≤ r ∧ d = dist (g x) (g y)}

def modulus (K : Set SegmentSlope) (r : ℝ) := sSup (oscillations K r)

theorem oscillations_bounded {K : Set SegmentSlope} (hK : IsCompact K) (r : ℝ) :
    BddAbove (oscillations K r) := by
  have C : Continuous (fun p : SegmentSlope × ↥(Icc (0:ℝ) 1) => p.1 p.2) := continuous_eval
  obtain ⟨m,hm⟩ := (hK.prod isCompact_univ).exists_bound_of_continuousOn C.continuousOn
  refine ⟨max 0 (m+m),fun d hd => ?_⟩
  rcases hd with rfl|⟨g,hg,x,y,_,rfl⟩
  · exact le_max_left _ _
  refine le_trans ?_ (le_max_right _ _)
  rw [dist_eq_norm]
  exact (norm_sub_le _ _).trans (add_le_add (hm (g,x) ⟨hg,mem_univ _⟩) (hm (g,y) ⟨hg,mem_univ _⟩))

theorem modulus_limit {K : Set SegmentSlope} (hK : IsCompact K) :
    Tendsto (modulus K) (𝓝[>] 0) (𝓝 0) := by
  have C : Continuous (fun p : SegmentSlope × ↥(Icc (0:ℝ) 1) => p.1 p.2) := continuous_eval
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨δ,hδ,H⟩ := Metric.uniformContinuousOn_iff.mp
    ((hK.prod isCompact_univ).uniformContinuousOn_of_continuous C.continuousOn) (ε/2) (half_pos he)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)] with r hr
  have z : (0:ℝ) ∈ oscillations K r := Or.inl rfl
  have m : 0 ≤ modulus K r := le_csSup (oscillations_bounded hK r) z
  rw [Real.dist_eq,sub_zero,abs_of_nonneg m]
  apply lt_of_le_of_lt _ (half_lt_self he)
  apply csSup_le ⟨0,z⟩
  intro d hd
  rcases hd with rfl|⟨g,hg,x,y,hxy,rfl⟩
  · exact (half_pos he).le
  exact (H (g,x) ⟨hg,mem_univ _⟩ (g,y) ⟨hg,mem_univ _⟩
    (by rw [dist_prod_same_left]; exact hxy.trans_lt hr)).le

theorem rate_of_compact {K : ℕ → Set SegmentSlope} (hc : ∀ n, IsCompact (K n))
    {f : ℝ → ℝ} (hf : Differentiable ℝ f) {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1)
    {n : ℕ} {g : SegmentSlope} (hg : g ∈ K n)
    (h : ∀ x : ↥(Icc (0:ℝ) 1), deriv f x = g x) :
    LocalRate (fun j => modulus (K j)) f p := by
  refine ⟨n,1,min p (1-p),lt_min hp.1 (sub_pos.mpr hp.2),?_⟩
  intro u hu hu'
  obtain ⟨x,hx,hx',e⟩ := sec_mvt hf p hu
  have U := abs_lt.mp (hu'.trans_le (min_le_left _ _))
  have V := abs_lt.mp (hu'.trans_le (min_le_right _ _))
  have a : x ∈ Icc (0:ℝ) 1 := ⟨(le_min hp.1.le (by linarith)).trans hx,
    hx'.trans (max_le hp.2.le (by linarith))⟩
  let X : ↥(Icc (0:ℝ) 1) := ⟨x,a⟩
  let P : ↥(Icc (0:ℝ) 1) := ⟨p,hp.1.le,hp.2.le⟩
  have D : dist X P ≤ |u| := (segment_point (p := p) ⟨hp.1.le,hp.2.le⟩
    ((hu'.trans_le (min_le_left _ _)).trans hp.2).le hx hx').2
  rw [err_eq _ _ hu,e,one_mul]
  apply le_trans _ (le_abs_self _)
  apply le_csSup (oscillations_bounded (hc n) _)
  right
  refine ⟨g,hg,X,P,D,?_⟩
  rw [Real.dist_eq,← h,← h]

theorem sigmaCompact_perturbations (K : ℕ → Set SegmentSlope) (hc : ∀ n, IsCompact (K n)) :
    ∃ U : ℕ → Set Slope, (∀ n, IsOpen (U n)) ∧ Dense (⋂ n, U n) ∧
      ∀ g ∈ ⋂ n, U n, ContDiff ℝ 1 (primitive g) ∧
      ∀ f : ℝ → ℝ, Differentiable ℝ f →
        (∃ v ∈ ⋃ n, K n, ∀ x : ↥(Icc (0:ℝ) 1), deriv f x = v x) →
        ∀ p ∈ Ioo (0:ℝ) 1, roughness (primitive g + f) p = 1 := by
  obtain ⟨U,hU,D,H⟩ := residual_perturbations (fun n => modulus (K n)) (fun n => modulus_limit (hc n))
  refine ⟨U,hU,D,fun g hg => ⟨(H g hg).1,?_⟩⟩
  rintro f hf ⟨v,hv,he⟩ p hp
  obtain ⟨n,hn⟩ := mem_iUnion.mp hv
  exact (H g hg).2 p hp f hf (rate_of_compact hc hf hp hn he)

def cut (g : Slope) : SegmentSlope := ⟨fun x => g x, g.continuous.comp continuous_subtype_val⟩

def pad (l : SegmentSlope) : Slope :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => l (Set.projIcc 0 1 zero_le_one x),l.continuous.comp continuous_projIcc⟩
    (‖l‖ + ‖l‖) (fun x y => by
      rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans (add_le_add (l.norm_coe_le_norm _) (l.norm_coe_le_norm _)))

theorem pad_val (l : SegmentSlope) {x : ℝ} (h : x ∈ Icc (0:ℝ) 1) :
    pad l x = l ⟨x,h⟩ := by
  change l (Set.projIcc (0:ℝ) 1 zero_le_one x) = _
  rw [Set.projIcc_of_mem _ h]

theorem cut_open {U : Set Slope} (h : IsOpen U) : IsOpen (cut '' U) := by
  rw [Metric.isOpen_iff] at h ⊢
  rintro _ ⟨g,hg,rfl⟩
  obtain ⟨r,hr,H⟩ := h g hg
  refine ⟨r,hr,?_⟩
  intro l hl
  refine ⟨g + pad (l-cut g),H ?_,?_⟩
  · rw [Metric.mem_ball]
    refine lt_of_le_of_lt ((BoundedContinuousFunction.dist_le dist_nonneg).mpr ?_) (Metric.mem_ball.mp hl)
    intro x
    have e := ContinuousMap.dist_apply_le_dist (f := l) (g := cut g) (Set.projIcc (0:ℝ) 1 zero_le_one x)
    simp only [Real.dist_eq,BoundedContinuousFunction.add_apply,add_sub_cancel_left]
    exact (Real.dist_eq _ _).symm.le.trans e
  ext x
  change g x + pad (l-cut g) x = l x
  rw [pad_val _ x.property]
  change g x + (l x - g x) = l x
  ring

theorem cut_dense {U : Set Slope} (h : Dense U) : Dense (cut '' U) := by
  rw [Metric.dense_iff] at h ⊢
  intro l r hr
  obtain ⟨g,H,hg⟩ := h (pad l) r hr
  refine ⟨cut g,?_,mem_image_of_mem _ hg⟩
  rw [Metric.mem_ball]
  refine lt_of_le_of_lt ((ContinuousMap.dist_le dist_nonneg).mpr ?_) (Metric.mem_ball.mp H)
  intro x
  have a := BoundedContinuousFunction.dist_coe_le_dist (f := g) (g := pad l) x.val
  rw [pad_val l x.property] at a
  exact a

theorem local_eq {f g : ℝ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (h : ∀ x ∈ Icc (0:ℝ) 1, deriv f x = deriv g x)
    {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) {u : ℝ} (hu : u ≠ 0)
    (hu' : |u| < min p (1-p)) : err f p u = err g p u := by
  obtain ⟨x,hx,hx',e⟩ := sec_mvt (hf.sub hg) p hu
  have U := abs_lt.mp (hu'.trans_le (min_le_left _ _))
  have V := abs_lt.mp (hu'.trans_le (min_le_right _ _))
  have a : x ∈ Icc (0:ℝ) 1 := ⟨(le_min hp.1.le (by linarith)).trans hx,
    hx'.trans (max_le hp.2.le (by linarith))⟩
  rw [deriv_sub (hf x) (hg x),h x a,sub_self] at e
  rw [err_eq _ _ hu,err_eq _ _ hu,h p ⟨hp.1.le,hp.2.le⟩]
  congr 1
  apply sub_eq_zero.mp
  rw [← e]
  unfold sec
  simp only [Pi.sub_apply]
  ring

theorem segment_generic (ω : ℕ → ℝ → ℝ) (hω : ∀ j, Tendsto (ω j) (𝓝[>] 0) (𝓝 0)) :
    ∃ V : ℕ → Set SegmentSlope, (∀ n, IsOpen (V n)) ∧ Dense (⋂ n, V n) ∧
      ∀ l ∈ ⋂ n, V n, ∀ G : ℝ → ℝ, Differentiable ℝ G →
        (∀ x : ↥(Icc (0:ℝ) 1), deriv G x = l x) →
        ∀ p ∈ Ioo (0:ℝ) 1, ∀ f : ℝ → ℝ, Differentiable ℝ f →
          LocalRate ω f p → roughness (G + f) p = 1 := by
  let b : ℕ → ℝ := fun n => (1/2:ℝ)^n/200
  have hb (n : ℕ) : 0 < b n := by unfold b; positivity
  have hb' (n : ℕ) : b n < 1/100 := by
    have hu : (1/2:ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    unfold b
    linarith
  let U := fun n => interior {g : Slope | Protected (envelope ω n) (10*b n) g}
  let V := fun n => cut '' U n
  have ho (n) : IsOpen (V n) := cut_open isOpen_interior
  have hd (n) : Dense (V n) := cut_dense (dense_protected (envelope_limit hω n) (hb n) (hb' n))
  refine ⟨V,ho,dense_iInter_of_isOpen ho hd,?_⟩
  intro l hl G hG H p hp f hf L
  apply full_of_hit (hG.add hf) hp
  intro d hd'
  have T : Tendsto (fun n => 10*b n) atTop (𝓝 0) := by
    have A : Tendsto (fun n : ℕ => (1/2:ℝ)^n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [b] using (A.div_const 200).const_mul 10
  have hr : 0 < min p (1-p) := lt_min hp.1 (sub_pos.mpr hp.2)
  obtain ⟨n,hn,hn'⟩ := ((T.eventually (gt_mem_nhds (lt_min hd' hr))).and L.eventual).exists
  obtain ⟨g,hg,e⟩ := mem_iInter.mp hl n
  have E : Protected (envelope ω n) (10*b n) g := interior_subset hg
  have a : ∀ x ∈ Icc (0:ℝ) 1, deriv G x = deriv (primitive g) x := by
    intro x hx
    rw [(primitive_has g x).deriv]
    have h := H ⟨x,hx⟩
    rw [← e] at h
    exact h
  refine ⟨10*b n,mul_pos (by norm_num) (hb n),lt_min_iff.mp hn |>.1,E p ⟨hp.1.le,hp.2.le⟩ _ ?_⟩
  intro u hu hu'
  rw [err_add hG hf,local_eq hG (primitive_smooth g).diff a hp hu
    (hu'.trans_lt (lt_min_iff.mp hn).2),add_sub_cancel_left]
  exact hn' _ hu hu'

theorem segment_sigmaCompact (K : ℕ → Set SegmentSlope) (hc : ∀ n, IsCompact (K n)) :
    ∃ V : ℕ → Set SegmentSlope, (∀ n, IsOpen (V n)) ∧ Dense (⋂ n, V n) ∧
      ∀ l ∈ ⋂ n, V n, ContDiff ℝ 1 (primitive (pad l)) ∧
      (∀ x : ↥(Icc (0:ℝ) 1), deriv (primitive (pad l)) x = l x) ∧
      (∀ f : ℝ → ℝ, Differentiable ℝ f →
        (∃ v ∈ ⋃ n, K n, ∀ x : ↥(Icc (0:ℝ) 1), deriv f x = v x) →
        ∀ p ∈ Ioo (0:ℝ) 1, roughness (primitive (pad l) + f) p = 1) := by
  obtain ⟨V,hV,D,H⟩ := segment_generic (fun n => modulus (K n)) (fun n => modulus_limit (hc n))
  refine ⟨V,hV,D,fun l hl => ?_⟩
  have h := primitive_smooth (pad l)
  have G (x : ↥(Icc (0:ℝ) 1)) : deriv (primitive (pad l)) x = l x :=
    (primitive_has (pad l) x).deriv.trans (pad_val l x.property)
  refine ⟨contDiff_one_iff_deriv.mpr ⟨h.diff,h.cont⟩,G,?_⟩
  rintro f hf ⟨v,hv,he⟩ p hp
  obtain ⟨n,hn⟩ := mem_iUnion.mp hv
  exact H l hl _ h.diff G p hp f hf (rate_of_compact hc hf hp hn he)

theorem segment_residual :
    ∃ V : ℕ → Set SegmentSlope, (∀ n, IsOpen (V n)) ∧ Dense (⋂ n, V n) ∧
      ∀ l ∈ ⋂ n, V n, ContDiff ℝ 1 (primitive (pad l)) ∧
      (∀ x : ↥(Icc (0:ℝ) 1), deriv (primitive (pad l)) x = l x) ∧
      ∀ p ∈ Ioo (0:ℝ) 1, roughness (primitive (pad l)) p = 1 := by
  obtain ⟨V,hV,D,H⟩ := segment_sigmaCompact (fun _ => ({0} : Set SegmentSlope)) (fun _ => isCompact_singleton)
  refine ⟨V,hV,D,fun l hl => ?_⟩
  obtain ⟨h,G,K⟩ := H l hl
  refine ⟨h,G,?_⟩
  have e : ∃ v ∈ ⋃ _ : ℕ, ({0} : Set SegmentSlope), ∀ x : ↥(Icc (0:ℝ) 1), deriv (0 : ℝ → ℝ) x = v x := by
    refine ⟨0,mem_iUnion.mpr ⟨0,rfl⟩,?_⟩
    simp
  simpa using K 0 Smooth.zero.diff e

end Rough
end
