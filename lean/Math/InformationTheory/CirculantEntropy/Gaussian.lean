module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.InformationTheory.CirculantEntropy.Definitions

-- Adapted and reorganized for Lean 4.35.0. See NOTICE for attribution.

@[expose] public section

-- MO176987. Entropy of a partial circulant matrix times a binary vector.
-- Credit: @yxchen-leo with Codex (GPT-6), building on @para1lel's proof
-- for log n <= 99 (PR 195433) and the finite Fourier approach discussed
-- by @wtho704 in desk note 2418358. See also desk note 2602702.
-- The development covers every n >= 2. Entropy.lean assembles
-- the three ranges. All estimates at infinity are proved in this library
-- from Mathlib, including the Gaussian lattice estimate.

-- A Gaussian mass bound with a finite symmetry.
-- Credit: @yxchen-leo with Codex (GPT-6).
-- The covariance optimization and the parity comparison build on
-- Letwin, Reis and Rothvoss, arXiv:2610.29238v2, Section 3,
-- and the Regev and Stephens-Davidowitz inequality used there.
-- Maximizing the penalized sum only over operators commuting with an
-- isometry yields an invariant subspace if the desired bound fails.

noncomputable section
namespace SmallMass
open Finset Real Filter Topology
open scoped BigOperators RealInnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {ι : Type} [Fintype ι]
abbrev Op (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] := E →L[ℝ] E

abbrev Rigid (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] := E ≃ₗᵢ[ℝ] E
variable {B : Op E} {R : Rigid E}

def massTr (B : Op E) := LinearMap.trace ℝ E B.toLinearMap
theorem trace_basis (B : Op E) : massTr B =
    ∑ i, ⟪stdOrthonormalBasis ℝ E i, B (stdOrthonormalBasis ℝ E i)⟫ :=
  LinearMap.trace_eq_sum_inner _ _
theorem trace_cont : Continuous (massTr (E:=E)) := by
  simp_rw [show massTr (E:=E) = fun B =>
    ∑ i, ⟪stdOrthonormalBasis ℝ E i, B (stdOrthonormalBasis ℝ E i)⟫ by funext;rw [trace_basis]]
  fun_prop

structure Nice (R : Rigid E) (B : Op E) : Prop where
  pos : ∀ v, 0 ≤ ⟪v,B v⟫
  symm : ∀ v w, ⟪v,B w⟫=⟪B v,w⟫
  comm : ∀ v, B (R v)=R (B v)

theorem Nice.tr (h : Nice R B) : 0 ≤ massTr B := by
  rw [trace_basis];exact sum_nonneg fun i _ => h.pos _
theorem nice_closed (R : Rigid E) : IsClosed {B : Op E | Nice R B} := by
  have he : {B : Op E | Nice R B} =
      (⋂ v, {B | 0 ≤ ⟪v,B v⟫}) ∩ (⋂ v, ⋂ w, {B | ⟪v,B w⟫=⟪B v,w⟫}) ∩
      (⋂ v, {B | B (R v)=R (B v)}) := by
    ext B
    simp only [Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_iInter]
    exact ⟨fun h => ⟨⟨h.pos,h.symm⟩,h.comm⟩,fun h => ⟨h.1.1,h.1.2,h.2⟩⟩
  rw [he]
  exact ((isClosed_iInter fun v => isClosed_le continuous_const (by fun_prop)).inter
    (isClosed_iInter fun v => isClosed_iInter fun w => isClosed_eq (by fun_prop) (by fun_prop))).inter
    (isClosed_iInter fun v => isClosed_eq (by fun_prop) (by fun_prop))

omit [FiniteDimensional ℝ E] in
theorem Nice.cs (h : Nice R B) (v w : E) : ⟪v,B w⟫^2 ≤ ⟪v,B v⟫*⟪w,B w⟫ := by
  have p (t : ℝ) : 0 ≤ ⟪v,B v⟫+2*t*⟪v,B w⟫+t^2*⟪w,B w⟫ := by
    have ht := h.pos (v+t • w)
    rw [map_add,map_smul,inner_add_left,inner_add_right,inner_add_right,
      real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,real_inner_smul_right,
      real_inner_comm (B v) w,←h.symm v w] at ht
    linarith
  by_cases hw : ⟪w,B w⟫=0
  · by_cases ha : ⟪v,B w⟫=0
    · simp [hw,ha]
    have hl := p ((-⟪v,B v⟫-1)/(2*⟪v,B w⟫))
    rw [hw,mul_zero,add_zero,show 2*((-⟪v,B v⟫-1)/(2*⟪v,B w⟫))*⟪v,B w⟫=
      -⟪v,B v⟫-1 by field_simp] at hl
    linarith
  have hl := p (-⟪v,B w⟫/⟪w,B w⟫)
  have hpos := lt_of_le_of_ne (h.pos w) (Ne.symm hw)
  field_simp at hl
  linarith

theorem Nice.norm (h : Nice R B) : ‖B‖ ≤ massTr B := by
  apply ContinuousLinearMap.opNorm_le_bound _ h.tr
  intro v
  have hv : ‖B v‖^2 ≤ massTr B * ⟪v,B v⟫ := by
    rw [trace_basis,sum_mul,←(stdOrthonormalBasis ℝ E).sum_sq_inner_right (B v)]
    exact sum_le_sum (fun i _ => h.cs _ _)
  rcases eq_or_ne (B v) 0 with he|he
  · rw [he,norm_zero];exact mul_nonneg h.tr (norm_nonneg _)
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr he)
  rw [←sq,mul_assoc]
  exact hv.trans (mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) h.tr)

theorem Nice.quad_le (h : Nice R B) (y : E) :
    ⟪y,B y⟫ ≤ massTr B * ‖y‖^2 := by
  have h₁ := (B.le_opNorm y).trans (mul_le_mul_of_nonneg_right h.norm (norm_nonneg y))
  apply (real_inner_le_norm y (B y)).trans
  simpa [sq,mul_left_comm,mul_assoc] using mul_le_mul_of_nonneg_left h₁ (norm_nonneg y)

def wt (B : Op E) (x : E) := ⨅ y : E, exp (⟪y,B y⟫-2*⟪x,y⟫)
omit [FiniteDimensional ℝ E] in
theorem wt_nn (B : Op E) (x : E) : 0 ≤ wt B x := le_ciInf fun _ => (exp_pos _).le
omit [FiniteDimensional ℝ E] in
theorem wt_le (B : Op E) (x y : E) : wt B x ≤ exp (⟪y,B y⟫-2*⟪x,y⟫) :=
  ciInf_le ⟨0,by rintro _ ⟨u,rfl⟩;exact (exp_pos _).le⟩ _
omit [FiniteDimensional ℝ E] in
theorem wt_one (B : Op E) (x : E) : wt B x ≤ 1 := by simpa using wt_le B x 0
omit [FiniteDimensional ℝ E] in
theorem Nice.wt_eq (h : Nice R B) (v : E) : wt B (B v)=exp (-⟪v,B v⟫) := by
  apply le_antisymm
  · apply (wt_le B _ v).trans
    rw [real_inner_comm (B v) v]
    exact le_of_eq (by congr 1;ring)
  apply le_ciInf
  intro y
  apply exp_le_exp.mpr
  have hv := h.pos (y-v)
  rw [map_sub,inner_sub_left,inner_sub_right,inner_sub_right,h.symm v y,
    real_inner_comm (B v) y] at hv
  linarith
omit [FiniteDimensional ℝ E] in
theorem Nice.wt0 (h : Nice R B) : wt B 0 = 1 := by simpa using h.wt_eq 0

theorem Nice.repr (h : Nice R B) {x : E} (hp : wt B x ≠ 0) : ∃ y, B y=x := by
  have hs : B.toLinearMap.IsSymmetric := fun v w => (h.symm v w).symm
  change x ∈ LinearMap.range B.toLinearMap
  rw [←Submodule.orthogonal_orthogonal (LinearMap.range B.toLinearMap),hs.orthogonal_range,Submodule.mem_orthogonal]
  intro u hu
  change B u=0 at hu
  by_contra! hn
  rw [real_inner_comm] at hn
  let t := (1-log (wt B x))/(2*⟪x,u⟫)
  have hx := wt_le B x (t • u)
  rw [map_smul,hu,smul_zero,inner_zero_right,real_inner_smul_right,
    show 0-2*(t*⟪x,u⟫)=log (wt B x)-1 by unfold t;field_simp;ring] at hx
  exact (not_le.mpr (sub_lt_self (log (wt B x)) one_pos))
    ((Real.log_le_iff_le_exp (lt_of_le_of_ne (wt_nn _ _) hp.symm)).mpr hx)

theorem Nice.wt_shift (h : Nice R B) (v x : E) :
    wt B (x-B v)=wt B x * wt B (B v) * exp (2*⟪x,v⟫) := by
  by_cases hx : wt B x=0
  · rw [hx,zero_mul,zero_mul]
    by_contra hn
    obtain ⟨y,hy⟩ := h.repr hn
    have e : B (y+v)=x := by rw [map_add,hy,sub_add_cancel]
    rw [←e,h.wt_eq] at hx
    exact (exp_pos _).ne' hx
  obtain ⟨u,rfl⟩ := h.repr hx
  rw [←map_sub,h.wt_eq,h.wt_eq,h.wt_eq,←exp_add,←exp_add]
  congr 1
  rw [map_sub,inner_sub_left,inner_sub_right,inner_sub_right,h.symm u v,real_inner_comm (B u) v]
  ring

def term (B : Op E) (x : E) := exp (-(π/2)*massTr B)*wt B x
theorem term_semict (x : E) : UpperSemicontinuous (fun B : Op E => term B x) := by
  have he (B : Op E) : term B x=⨅ y : E,exp (-(π/2)*massTr B+⟪y,B y⟫-2*⟪x,y⟫) := by
    simp only [sub_eq_add_neg,add_assoc,exp_add]
    unfold term wt
    rw [Real.mul_iInf_of_nonneg (exp_pos _).le]
    simp_rw [sub_eq_add_neg,exp_add]
  simp_rw [he]
  apply upperSemicontinuous_ciInf
  · exact fun B => ⟨0,by rintro _ ⟨y,rfl⟩;exact (exp_pos _).le⟩
  intro i
  apply Continuous.upperSemicontinuous
  have ht := trace_cont (E:=E)
  fun_prop

omit [FiniteDimensional ℝ E] in
theorem pointing (x : E) : ∃ v : E, ‖v‖ ≤ 1 ∧ ⟪x,v⟫=‖x‖ := by
  by_cases h : x=0
  · exact ⟨0,by simp,by simp [h]⟩
  have hx := norm_pos_iff.mpr h
  refine ⟨‖x‖⁻¹ • x,?_,?_⟩
  · simp [norm_smul,inv_mul_cancel₀ hx.ne']
  · rw [real_inner_smul_right,real_inner_self_eq_norm_sq];field_simp

theorem Nice.term_le (h : Nice R B) (x : E) :
    term B x ≤ exp (-massTr B/2)*exp (-2*‖x‖) := by
  obtain ⟨v,hv,he⟩ := pointing x
  apply (mul_le_mul_of_nonneg_left (wt_le B x v) (exp_pos _).le).trans
  rw [←exp_add,←exp_add,exp_le_exp,he]
  have ha : ⟪v,B v⟫ ≤ massTr B :=
    (h.quad_le v).trans (mul_le_of_le_one_right h.tr (by nlinarith [norm_nonneg v]))
  nlinarith [mul_le_mul_of_nonneg_right pi_gt_three.le h.tr]
omit [FiniteDimensional ℝ E] in
theorem term_nn (B : Op E) (x : E) : 0 ≤ term B x :=
  mul_nonneg (exp_pos _).le (wt_nn _ _)

abbrev Point (ι : Type) := ι → ℤ
variable {G : Point ι →+ E}
def decays (G : Point ι →+ E) := Summable (fun i => exp (-2*‖G i‖))
def total (G : Point ι →+ E) (B : Op E) := ∑' i, wt B (G i)
def score (G : Point ι →+ E) (B : Op E) := ∑' i, term B (G i)
omit [FiniteDimensional ℝ E] [Fintype ι] in
theorem score_eq (G : Point ι →+ E) (B : Op E) :
    score G B=exp (-(π/2)*massTr B)*total G B := by
  rw [total,←tsum_mul_left];rfl
theorem Nice.coarse (h : Nice R B) (x : E) : term B x ≤ exp (-2*‖x‖) :=
  (h.term_le x).trans (mul_le_of_le_one_left (exp_pos _).le
    (Real.exp_le_one_iff.mpr (by linarith [h.tr])))

omit [Fintype ι] in
theorem decays.sum (hg : decays G) (h : Nice R B) : Summable fun i => term B (G i) :=
  Summable.of_nonneg_of_le (fun _ => term_nn B _) (fun _ => h.coarse _) hg
omit [Fintype ι] in
theorem decays.wt (hg : decays G) (h : Nice R B) : Summable fun i => SmallMass.wt B (G i) := by
  have hh := (hg.sum h).mul_left (exp (-(π/2)*massTr B))⁻¹
  simpa only [term,inv_mul_cancel_left₀ (exp_pos _).ne'] using hh
omit [Fintype ι] in
theorem decays.pos (hg : decays G) (h : Nice R B) : 1 ≤ total G B := by
  have e := (hg.wt h).le_tsum 0 (fun i _ => wt_nn _ _)
  rw [map_zero,h.wt0] at e
  exact e

theorem score_upper (hg : decays G) (R : Rigid E) :
    UpperSemicontinuousOn (score G) {B : Op E | Nice R B} := by
  classical
  let d (i : Point ι) := exp (-2*‖G i‖)
  let D := ∑' i,d i
  let f (l : Finset (Point ι)) (A : Op E) := D + ∑ i ∈ l,(term A (G i)-d i)
  have hu (l : Finset (Point ι)) : UpperSemicontinuous (f l) := by
    induction l using Finset.induction_on with
    | empty =>
      simp only [f,sum_empty,add_zero];exact continuous_const.upperSemicontinuous
    | insert i l hi ih =>
      rw [show f (insert i l)=(fun A => f l A+(term A (G i)+(-d i))) by
        funext A;unfold f;rw [sum_insert hi];ring]
      exact ih.add ((term_semict _).add continuous_const.upperSemicontinuous)
  have hb (l : Finset (Point ι)) (A : Op E) (ha : Nice R A) : score G A ≤ f l A := by
    have hv := (Summable.sub hg (hg.sum ha)).sum_le_tsum l
      (fun i _ => sub_nonneg.mpr (ha.coarse _))
    rw [Summable.tsum_sub hg (hg.sum ha),sum_sub_distrib] at hv
    change (∑ i ∈ l,d i)-(∑ i ∈ l,term A (G i)) ≤ D-score G A at hv
    unfold f;rw [sum_sub_distrib];linarith
  intro B h
  apply upperSemicontinuousWithinAt_iff.mpr
  intro y hy
  have ht : Tendsto (fun l : Finset (Point ι) => f l B) atTop (𝓝 (score G B)) := by
    have hv := ((hg.sum h).sub (show Summable d from hg)).hasSum
    rw [(hg.sum h).tsum_sub hg] at hv
    change Tendsto (fun l : Finset (Point ι) => ∑ i ∈ l,(term B (G i)-d i)) atTop
      (𝓝 (score G B-D)) at hv
    have hv' := (tendsto_const_nhds (x:=D)).add hv
    rw [add_sub_cancel] at hv'
    exact hv'
  obtain ⟨l,hl⟩ := (ht.eventually (gt_mem_nhds hy)).exists
  filter_upwards [((upperSemicontinuousAt_iff.mp (hu l B)) y hl).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with A hA ha
  exact lt_of_le_of_lt (hb l A ha) hA

theorem score_max (hg : decays G) (R : Rigid E) :
    ∃ B, Nice R B ∧ ∀ A, Nice R A → score G A ≤ score G B := by
  let d (i : Point ι) := exp (-2*‖G i‖)
  let D := ∑' i,d i
  have hD : 1 ≤ D := by simpa [D,d] using
    (show Summable d from hg).le_tsum 0 (fun i _ => (exp_pos _).le)
  let K := Metric.closedBall (0:Op E) (2*D) ∩ {A | Nice R A}
  have hk : IsCompact K := (isCompact_closedBall _ _).inter_right (nice_closed R)
  have h0 : Nice R 0 := by constructor <;> simp
  have hz : (0:Op E) ∈ K := ⟨Metric.mem_closedBall_self (by linarith),h0⟩
  obtain ⟨B,hb,hm⟩ := UpperSemicontinuousOn.exists_isMaxOn ⟨0,hz⟩ hk
    ((score_upper hg R).mono Set.inter_subset_right)
  refine ⟨B,hb.2,fun A ha => ?_⟩
  by_cases he : ‖A‖ ≤ 2*D
  · exact hm (show A ∈ K from ⟨by simpa [Metric.mem_closedBall],ha⟩)
  apply le_trans _ (hm hz)
  have hs : 1 ≤ score G (0:Op E) := by
    rw [score_eq,show massTr (0:Op E)=0 by simp [trace_basis],mul_zero,exp_zero,one_mul]
    exact hg.pos h0
  apply le_trans _ hs
  apply ((hg.sum ha).tsum_le_tsum (fun i => ha.term_le (G i))
    ((show Summable d from hg).mul_left _)).trans
  rw [tsum_mul_left,neg_div,exp_neg,inv_mul_le_iff₀ (by positivity),mul_one]
  change D ≤ _
  linarith [ha.norm,Real.add_one_le_exp (massTr A/2)]

def light (B : Op E) (v x : E) := √(wt B x)*exp ⟪x,v⟫
def tilt (B : Op E) (v x : E) := wt B x*exp (2*⟪x,v⟫)
def moment (G : Point ι →+ E) (B : Op E) (v : E) := ∑' i, tilt B v (G i)
omit [FiniteDimensional ℝ E] in
theorem light_nn (B : Op E) (v x : E) : 0 ≤ light B v x :=
  mul_nonneg (Real.sqrt_nonneg _) (exp_pos _).le
omit [FiniteDimensional ℝ E] in
theorem tilt_nn (B : Op E) (v x : E) : 0 ≤ tilt B v x :=
  mul_nonneg (wt_nn _ _) (exp_pos _).le
omit [FiniteDimensional ℝ E] in
theorem light_sq (B : Op E) (v x : E) : light B v x^2 = tilt B v x := by
  rw [light,mul_pow,Real.sq_sqrt (wt_nn _ _),sq,←exp_add,←two_mul];rfl
omit [FiniteDimensional ℝ E] [Fintype ι] in
theorem moment_zero (G : Point ι →+ E) (B : Op E) : moment G B 0=total G B := by
  simp [moment,tilt,total]
theorem Nice.light_bound (h : Nice R B) (v x : E) :
    light B v x ≤ exp (massTr B*(‖v‖+2)^2/2)*exp (-2*‖x‖) := by
  obtain ⟨u,hu,he⟩ := pointing x
  rw [←exp_add]
  apply le_of_sq_le_sq _ (exp_pos _).le
  rw [light_sq,tilt,sq,←exp_add]
  apply (mul_le_mul_of_nonneg_right (wt_le B x (v+(2:ℝ) • u)) (exp_pos _).le).trans
  rw [←exp_add,exp_le_exp,inner_add_right x,real_inner_smul_right,he]
  have ha : ‖v+(2:ℝ) • u‖ ≤ ‖v‖+2 := by
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    linarith
  have hb := (h.quad_le (v+(2:ℝ) • u)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ha 2) h.tr)
  linarith only [hb]
omit [Fintype ι] in
theorem decays.light (hg : decays G) (h : Nice R B) (v : E) :
    Summable fun i => SmallMass.light B v (G i) :=
  Summable.of_nonneg_of_le (fun _ => light_nn _ _ _) (fun _ => h.light_bound v _)
    ((show Summable _ from hg).mul_left _)
omit [Fintype ι] in
theorem decays.tilt (hg : decays G) (h : Nice R B) (v : E) :
    Summable fun i => SmallMass.tilt B v (G i) := by
  simp_rw [←light_sq]
  have hs := hg.light h v
  apply Summable.of_nonneg_of_le (fun i => sq_nonneg _) _ (hs.mul_left (∑' i, SmallMass.light B v (G i)))
  intro i
  rw [sq]
  exact mul_le_mul_of_nonneg_right (hs.le_tsum _ (fun j _ => light_nn _ _ _)) (light_nn _ _ _)
omit [FiniteDimensional ℝ E] in
theorem Nice.zero_out (h : Nice R B) {x : E} (hx : wt B x=0) (v : E) : x≠B v := by
  intro he;rw [he,h.wt_eq] at hx;exact (exp_pos _).ne' hx

theorem Nice.parallelogram (h : Nice R B) (x y : E) :
    wt B (x+y)*wt B (x-y)=(wt B x*wt B y)^2 := by
  by_cases hk : wt B (x+y)*wt B (x-y)=0
  · rw [hk,eq_comm,sq_eq_zero_iff,mul_eq_zero]
    by_contra! ha
    obtain ⟨v,rfl⟩ := h.repr ha.1
    obtain ⟨w,rfl⟩ := h.repr ha.2
    rw [←map_add,←map_sub,h.wt_eq,h.wt_eq] at hk
    exact (mul_pos (exp_pos _) (exp_pos _)).ne' hk
  obtain ⟨u,hu⟩ := h.repr (left_ne_zero_of_mul hk)
  obtain ⟨v,hv⟩ := h.repr (right_ne_zero_of_mul hk)
  have ex : B ((2:ℝ)⁻¹ • (u+v))=x := by
    rw [map_smul,map_add,hu,hv,show x+y+(x-y)=(2:ℝ) • x by module]
    exact inv_smul_smul₀ (by norm_num) _
  have ey : B ((2:ℝ)⁻¹ • (u-v))=y := by
    rw [map_smul,map_sub,hu,hv,show x+y-(x-y)=(2:ℝ) • y by module]
    exact inv_smul_smul₀ (by norm_num) _
  rw [←hu,←hv,←ex,←ey,h.wt_eq,h.wt_eq,h.wt_eq,h.wt_eq,sq]
  simp only [←exp_add,map_smul,map_add,map_sub,inner_add_left,inner_add_right,inner_sub_left,
    inner_sub_right,real_inner_smul_left,real_inner_smul_right]
  congr 1
  ring

theorem Nice.double (h : Nice R B) (z v x y : E) :
    light B (z+v) (x+y)*light B (z-v) (x-y)=tilt B z x*tilt B v y := by
  have e : √(wt B (x+y))*√(wt B (x-y))=wt B x*wt B y := by
    rw [←Real.sqrt_mul (wt_nn _ _),h.parallelogram,Real.sqrt_sq (mul_nonneg (wt_nn _ _) (wt_nn _ _))]
  rw [light,light,tilt,tilt,mul_mul_mul_comm, e,mul_mul_mul_comm (wt B x) (exp (2*⟪x,z⟫)),←exp_add,←exp_add]
  congr 2
  simp only [inner_add_left,inner_sub_left,inner_add_right,inner_sub_right]
  ring

abbrev Tag (ι : Type) := ι → Fin 2
def parity (i : Point ι) : Tag ι :=
  fun j => ⟨(i j%2).toNat,by omega⟩
omit [Fintype ι] in
theorem parity_equal (i j : Point ι) : parity (i+j)=parity (i-j) := by
  funext k;apply Fin.ext;simp only [parity,Pi.add_apply,Pi.sub_apply];omega
omit [Fintype ι] in
theorem parity_sol {i j : Point ι} (h : parity i=parity j) :
    ∃ a b : Point ι, a+b=i ∧ a-b=j := by
  refine ⟨fun k => (i k+j k)/2,fun k => (i k-j k)/2,?_⟩
  constructor <;> funext k <;> have e := congrArg Fin.val (congrFun h k) <;>
    simp only [parity,Pi.add_apply,Pi.sub_apply] at * <;> omega

open scoped Classical
def strip (G : Point ι →+ E) (B : Op E) (v : E) (p : Tag ι) (i : Point ι) :=
  if parity i=p then light B v (G i) else 0
omit [FiniteDimensional ℝ E] in
theorem strip_nn (G : Point ι →+ E) (B : Op E) (v : E) (p : Tag ι) (i : Point ι) :
    0 ≤ strip G B v p i := by unfold strip;split;exact light_nn _ _ _;exact le_rfl
theorem decays.strip (hg : decays G) (h : Nice R B) (v : E) (p : Tag ι) :
    Summable (SmallMass.strip G B v p) :=
  Summable.of_nonneg_of_le (strip_nn _ _ _ _) (fun i => by
    unfold SmallMass.strip;split;exact le_rfl;exact light_nn _ _ _) (hg.light h v)

theorem parity_product (G : Point ι →+ E) (h : Nice R B) (z v : E) :
    (∑' q : Point ι × Point ι, ∑ p : Tag ι,
        strip G B (z+v) p q.1 * strip G B (z-v) p q.2)=
      ∑' q : Point ι × Point ι, tilt B z (G q.1) * tilt B v (G q.2) := by
  classical
  apply tsum_eq_tsum_of_ne_zero_bij (fun q => (q.val.1+q.val.2,q.val.1-q.val.2))
  · intro q t e
    apply Subtype.ext
    have e₁ := congrArg Prod.fst e
    have e₂ := congrArg Prod.snd e
    apply Prod.ext <;> funext k <;> have e₃ := congrFun e₁ k <;> have e₄ := congrFun e₂ k <;>
      simp only [Pi.add_apply,Pi.sub_apply] at e₃ e₄ <;> omega
  · rintro ⟨i,j⟩ hv
    have f : parity i=parity j := by
      by_contra hn
      apply hv
      simp [strip,ite_mul,mul_ite,hn]
    obtain ⟨a,b,rfl,rfl⟩ := parity_sol f
    refine ⟨⟨(a,b),?_⟩,rfl⟩
    simpa [Function.mem_support,strip,ite_mul,mul_ite,parity_equal,map_add,map_sub,h.double] using hv
  · rintro ⟨⟨a,b⟩,hq⟩
    simp [strip,ite_mul,mul_ite,parity_equal,map_add,map_sub,h.double]

def coset (G : Point ι →+ E) (B : Op E) (v : E) (p : Tag ι) :=
  ∑' i, strip G B v p i

theorem moment_pair (hg : decays G) (h : Nice R B) (z v : E) :
    moment G B z*moment G B v=∑ p,coset G B (z+v) p*coset G B (z-v) p := by
  rw [moment,moment,tsum_mul_tsum_of_summable_norm (hg.tilt h z).norm (hg.tilt h v).norm,
    ←parity_product G h z v,Summable.tsum_finsetSum
      (f:=fun p (q : Point ι × Point ι) => strip G B (z+v) p q.1 * strip G B (z-v) p q.2)
      (fun p _ => (hg.strip h _ _).mul_of_nonneg (hg.strip h _ _) (strip_nn _ _ _ _) (strip_nn _ _ _ _))]
  apply sum_congr rfl
  intro p _
  exact (tsum_mul_tsum_of_summable_norm (hg.strip h _ p).norm (hg.strip h _ p).norm).symm

theorem moment_pow (hg : decays G) (h : Nice R B) (z : E) :
    moment G B z ^ 4 ≤ moment G B (z+z) * (total G B)^3 := by
  have hc := sum_mul_sq_le_sq_mul_sq univ (coset G B (z+z)) (coset G B 0)
  have h₁ := moment_pair hg h z z
  have h₂ := moment_pair hg h (z+z) 0
  have h₃ := moment_pair hg h (0:E) 0
  simp only [sub_self,sub_zero,add_zero,moment_zero] at h₁ h₂ h₃
  simp only [sq] at hc
  rw [←h₁,←h₂,←h₃] at hc
  convert hc using 1 <;> ring
omit [Fintype ι] in
theorem moment_pos (hg : decays G) (h : Nice R B) (z : E) :
    0 < moment G B z := by
  have he := (hg.tilt h z).le_tsum 0 (fun i _ => tilt_nn _ _ _)
  rw [map_zero,tilt,h.wt0,inner_zero_left,mul_zero,exp_zero,one_mul] at he
  exact zero_lt_one.trans_le he

theorem boosted (hg : decays G) (h : Nice R B)
    (hl : ∀ v, total G B*(1+π*‖B v‖^2) ≤ moment G B v) (v : E) :
    total G B * exp (π*‖B v‖^2) ≤ moment G B v := by
  have ht : 0 < total G B := lt_of_lt_of_le zero_lt_one (hg.pos h)
  let l (v : E) := Real.log (moment G B v/total G B)
  have h₂ (v : E) : 4*l v ≤ l (v+v) := by
    have hv := moment_pos hg h v
    have hh : (moment G B v/total G B)^4 ≤ moment G B (v+v)/total G B := by
      rw [div_pow,div_le_div_iff₀ (by positivity) ht]
      apply le_trans (mul_le_mul_of_nonneg_right (moment_pow hg h v) ht.le)
      exact le_of_eq (by ring)
    have he := Real.log_le_log (by positivity) hh
    rw [Real.log_pow] at he
    norm_num at he
    exact he
  have hv (n : ℕ) (z : E) : π*‖B z‖^2 ≤ (1+(1/4:ℝ)^n*(π*‖B z‖^2))*l z := by
    induction n generalizing z with
    | zero =>
      let a := 1+π*‖B z‖^2
      have ha : 0 < a := by unfold a;positivity
      have he : a ≤ moment G B z/total G B := (le_div_iff₀ ht).mpr (by rw [mul_comm];exact hl z)
      have hx := Real.log_le_sub_one_of_pos (inv_pos.mpr ha)
      rw [Real.log_inv] at hx
      have hy : Real.log a ≤ l z := Real.log_le_log ha he
      rw [pow_zero,one_mul]
      have he' := mul_le_mul_of_nonneg_left (show 1-a⁻¹ ≤ l z by linarith) ha.le
      rw [mul_sub,mul_inv_cancel₀ ha.ne'] at he'
      unfold a at he';linarith
    | succ n ih =>
      let u : E := (2:ℝ)⁻¹ • z
      have hu : u+u=z := by unfold u;module
      have he := h₂ u
      rw [hu] at he
      have hn : ‖B u‖=2⁻¹*‖B z‖ := by
        rw [show B u=(2:ℝ)⁻¹ • B z by unfold u;rw [map_smul],norm_smul,
          Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2⁻¹)]
      have hs := ih u
      rw [hn] at hs
      rw [pow_succ (1/4:ℝ) n]
      linarith only [hs,mul_le_mul_of_nonneg_left he
        (show 0 ≤ 1+(1/4:ℝ)^n*(π*((2:ℝ)⁻¹*‖B z‖)^2) by positivity)]
  have ht' := (tendsto_const_nhds (x:=(1:ℝ))).add
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (1/4:ℝ) by norm_num)
      (by norm_num)).mul_const (π*‖B v‖^2))
  have hf := ge_of_tendsto' ((ht').mul_const (l v)) (fun n => hv n v)
  rw [zero_mul,add_zero,one_mul] at hf
  rw [mul_comm,←le_div_iff₀ ht,←Real.le_log_iff_exp_le (div_pos (moment_pos hg h v) ht)]
  exact hf

theorem Nice.wt_neg (h : Nice R B) (x : E) : wt B (-x)=wt B x := by
  by_cases hv : wt B x=0
  · rw [hv]
    by_contra hn
    obtain ⟨v,he⟩ := h.repr hn
    have hu : B (-v)=x := by rw [map_neg,he,neg_neg]
    rw [←hu,h.wt_eq] at hv;exact (exp_pos _).ne' hv
  obtain ⟨v,rfl⟩ := h.repr hv
  rw [←map_neg,h.wt_eq,h.wt_eq];simp
theorem Nice.wt_rot (h : Nice R B) (x : E) : wt B (R x)=wt B x := by
  by_cases hv : wt B x=0
  · rw [hv]
    by_contra hn
    obtain ⟨v,e⟩ := h.repr hn
    have hu : B (R.symm v)=x :=
      R.injective (by rw [←h.comm,R.apply_symm_apply,e])
    rw [←hu,h.wt_eq] at hv;exact (exp_pos _).ne' hv
  obtain ⟨v,rfl⟩ := h.repr hv
  rw [←h.comm,h.wt_eq,h.wt_eq,h.comm,R.inner_map_map]

def preserves (G : Point ι →+ E) (R : Rigid E) :=
  ∃ t : Equiv.Perm (Point ι), ∀ i, G (t i)=R (G i)
omit [Fintype ι] in
theorem moment_neg (G : Point ι →+ E) (h : Nice R B) (z : E) :
    moment G B (-z)=moment G B z := by
  unfold moment
  rw [←Equiv.tsum_eq (Equiv.neg (Point ι)) (fun i => tilt B (-z) (G i))]
  simp [tilt,h.wt_neg]
omit [Fintype ι] in
theorem moment_rot (hp : preserves G R) (h : Nice R B) (z : E) (j : ℕ) :
    moment G B ((R^j) z)=moment G B z := by
  obtain ⟨t,ht⟩ := hp
  induction j with
  | zero => rfl
  | succ j ih =>
    conv_rhs => rw [←ih]
    unfold moment
    rw [←Equiv.tsum_eq t (fun i => tilt B ((R^(j+1)) z) (G i))]
    apply tsum_congr;intro i
    rw [pow_succ',ht,tilt,tilt,h.wt_rot]
    change _*exp (2*⟪R _,R _⟫)=_
    rw [R.inner_map_map];rfl

def variance (B : Op E) (v x : E) := wt B x*⟪x,v⟫^2
omit [FiniteDimensional ℝ E] in
theorem variance_le (B : Op E) (v x : E) :
    variance B v x ≤ (tilt B v x+tilt B (-v) x-2*wt B x)/4 := by
  let a := ⟪x,v⟫
  have he : a^2 ≤ Real.sinh a^2 := by
    rcases le_total 0 a with ha|ha
    · exact pow_le_pow_left₀ ha (Real.self_le_sinh_iff.mpr ha) 2
    · nlinarith [Real.sinh_le_self_iff.mpr ha]
  have hu : a^2 ≤ (exp (2*a)+exp (-(2*a))-2)/4 := by
    rw [Real.sinh_sq] at he
    linarith [Real.cosh_eq (2*a),Real.cosh_two_mul a,Real.sinh_sq a]
  rw [variance,tilt,tilt,inner_neg_right,mul_neg]
  convert mul_le_mul_of_nonneg_left hu (wt_nn B x) using 1
  unfold a
  ring
omit [Fintype ι] in
theorem decays.var_bound (hg : decays G) (h : Nice R B) (v : E) :
    Summable (fun i => variance B v (G i)) ∧
    (∑' i, variance B v (G i)) ≤ (moment G B v-total G B)/2 := by
  have hs := (((hg.tilt h v).add (hg.tilt h (-v))).sub ((hg.wt h).mul_left 2)).div_const 4
  have hm := Summable.of_nonneg_of_le
    (fun i => mul_nonneg (wt_nn B (G i)) (sq_nonneg ⟪G i,v⟫))
    (fun i => variance_le B v (G i)) hs
  refine ⟨hm,le_trans (hm.tsum_le_tsum (fun i => variance_le B v (G i)) hs) ?_⟩
  rw [tsum_div_const,((hg.tilt h v).add (hg.tilt h (-v))).tsum_sub ((hg.wt h).mul_left 2),
    (hg.tilt h v).tsum_add (hg.tilt h (-v)),tsum_mul_left,←total,←moment,←moment,moment_neg G h]
  exact le_of_eq (by ring)

open InnerProductSpace
def move (B : Op E) (R : Rigid E) (d : ℕ) (v : E) :=
  ∑ i ∈ range d,rankOne ℝ (B ((R^i) v)) (B ((R^i) v))
omit [FiniteDimensional ℝ E] in
theorem Nice.comm_pow (h : Nice R B) (v : E) (i : ℕ) :
    B ((R^i) v)=(R^i) (B v) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ']
    change B (R ((R^i) v))=R ((R^i) (B v))
    rw [h.comm,ih]
omit [FiniteDimensional ℝ E] in
theorem move_apply (B : Op E) (R : Rigid E) (d : ℕ) (v x : E) :
    move B R d v x=∑ i ∈ range d, ⟪B ((R^i) v),x⟫ • B ((R^i) v) := by
  simp only [move,_root_.sum_apply,rankOne_apply]
omit [FiniteDimensional ℝ E] in
theorem Nice.move_comm (h : Nice R B) {d : ℕ} (hd : R^d=1) (v x : E) :
    move B R d v (R x)=R (move B R d v x) := by
  let f (i : ℕ) := ⟪B ((R^i) v),R x⟫ • B ((R^i) v)
  have e : f d=f 0 := by simp [f,hd]
  have he : ∑ i ∈ range d, f i=∑ i ∈ range d, f (i+1) := by
    have ht := sum_range_succ' f d
    rw [sum_range_succ,e] at ht
    exact add_right_cancel ht
  rw [move_apply,move_apply,map_sum,he]
  refine sum_congr rfl (fun i _ => ?_)
  unfold f
  rw [pow_succ']
  change ⟪B (R _),R x⟫ • B (R _)=_
  rw [h.comm,R.inner_map_map,map_smul]
  rfl

omit [FiniteDimensional ℝ E] in
theorem move_symm (B : Op E) (R : Rigid E) (d : ℕ) (v x y : E) :
    ⟪x,move B R d v y⟫=⟪move B R d v x,y⟫ := by
  rw [move_apply,move_apply,inner_sum,sum_inner]
  exact sum_congr rfl fun i _ => by
    rw [real_inner_smul_right,real_inner_smul_left,real_inner_comm _ x,mul_comm]

omit [FiniteDimensional ℝ E] in
theorem move_inner (B : Op E) (R : Rigid E) (d : ℕ) (v x : E) :
    ⟪x,move B R d v x⟫=∑ i ∈ range d, ⟪x,B ((R^i) v)⟫^2 := by
  rw [move_apply,inner_sum]
  exact sum_congr rfl fun i _ => by rw [real_inner_smul_right,real_inner_comm x _,sq]

theorem trace_move (h : Nice R B) (d : ℕ) (v : E) (t : ℝ) :
    massTr (B-t • move B R d v)=massTr B-t*d*‖B v‖^2 := by
  rw [trace_basis,trace_basis,show (∑ i, ⟪stdOrthonormalBasis ℝ E i,B (stdOrthonormalBasis ℝ E i)⟫)
      =massTr B from (trace_basis B).symm]
  simp only [sub_apply,smul_apply,
    inner_sub_right,real_inner_smul_right,move_inner,sum_sub_distrib,←mul_sum]
  rw [sum_comm (s:=univ) (t:=range d)]
  simp only [OrthonormalBasis.sum_sq_inner_right,h.comm_pow,LinearIsometryEquiv.norm_map,sum_const,
    card_range,nsmul_eq_mul,←trace_basis,mul_assoc]

def rate (B : Op E) (d : ℕ) (v : E) : ℝ := 1+d*⟪v,B v⟫
omit [FiniteDimensional ℝ E] in
theorem rate_pos (h : Nice R B) (d : ℕ) (v : E) : 0 < rate B d v :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg (Nat.cast_nonneg _) (h.pos _))
omit [FiniteDimensional ℝ E] in
theorem move_bound (h : Nice R B) (d : ℕ) (v x : E) :
    ⟪x,move B R d v x⟫ ≤ rate B d v*⟪x,B x⟫ := by
  rw [move_inner]
  apply le_trans (sum_le_sum (s:=range d) (fun i _ => h.cs x ((R^i) v)))
  simp only [h.comm_pow,LinearIsometryEquiv.inner_map_map,sum_const,card_range,nsmul_eq_mul]
  unfold rate;linarith [h.pos x]

def shrink (B : Op E) (R : Rigid E) (d : ℕ) (v : E) (t : ℝ) :=
  B-(t/(1+t*rate B d v)) • move B R d v
omit [FiniteDimensional ℝ E] in
theorem Nice.shrunk (h : Nice R B) {d : ℕ} (hd : R^d=1) (v : E) {t : ℝ} (ht : 0 < t) :
    Nice R (shrink B R d v t) := by
  have hh := rate_pos h d v
  unfold shrink
  constructor
  · intro x
    simp only [sub_apply,smul_apply,inner_sub_right,
      real_inner_smul_right,sub_nonneg,div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0<1+t*rate B d v)]
    linarith only [mul_le_mul_of_nonneg_left (move_bound h d v x) ht.le,h.pos x]
  · intro x y
    simp only [sub_apply,smul_apply,inner_sub_left,
      real_inner_smul_left,inner_sub_right,real_inner_smul_right,h.symm x y,move_symm]
  · intro x
    simp only [sub_apply,smul_apply,h.move_comm hd,
      h.comm,map_sub,map_smul]

omit [FiniteDimensional ℝ E] in
theorem shrink_est (h : Nice R B) (d : ℕ) (v y b : E) {t : ℝ} (ht : 0<t) :
    t/(1+t*rate B d v)*⟪y,move B R d v y⟫ ≤
      t*⟪b,move B R d v b⟫+⟪y-b,B (y-b)⟫ := by
  have hp := rate_pos h d v
  let u := t*rate B d v
  have hu : 0 < u := mul_pos ht hp
  have hv (i : ℕ) :
      u*⟪y,B ((R^i) v)⟫^2 ≤ u*(1+u)*⟪b,B ((R^i) v)⟫^2+(1+u)*⟪y-b,B ((R^i) v)⟫^2 := by
    rw [inner_sub_left]
    linarith only [sq_nonneg (⟪y,B ((R^i) v)⟫-(1+u)*⟪b,B ((R^i) v)⟫)]
  have hk := sum_le_sum (s:=range d) (fun i _ => hv i)
  rw [sum_add_distrib,←mul_sum,←mul_sum,←mul_sum,←move_inner,←move_inner,←move_inner] at hk
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hp
  unfold u at hk
  linarith only [hk,mul_le_mul_of_nonneg_left (move_bound h d v (y-b))
    (show 0 ≤ 1+t*rate B d v by positivity)]

def diffSum (B : Op E) (R : Rigid E) (d : ℕ) (v x : E) :=
  ∑ i ∈ range d, variance B ((R^i) v) x
theorem shrink_lower (h : Nice R B) (d : ℕ) (v x : E) {t : ℝ} (ht : 0<t) :
    wt B x-t*diffSum B R d v x ≤ wt (shrink B R d v t) x := by
  by_cases hx : wt B x=0
  · simpa [hx,diffSum,variance] using (wt_nn (shrink B R d v t) x)
  obtain ⟨b,rfl⟩ := h.repr hx
  have eq : diffSum B R d v (B b)=wt B (B b)*⟪b,move B R d v b⟫ := by
    simp only [diffSum,variance,←mul_sum,move_inner,h.symm b]
  rw [eq,h.wt_eq]
  apply le_ciInf
  intro y
  apply le_trans (b:=exp (-⟪b,B b⟫)*exp (-t*⟪b,move B R d v b⟫))
  · linarith only [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-t*⟪b,move B R d v b⟫))
      (exp_pos (-⟪b,B b⟫)).le]
  rw [←exp_add,exp_le_exp,shrink,sub_apply,smul_apply,
    inner_sub_right,real_inner_smul_right]
  have he := shrink_est h d v y b ht
  rw [map_sub,inner_sub_left,inner_sub_right,inner_sub_right,h.symm b y,
    real_inner_comm (B b) y] at he
  linarith only [he]
omit [Fintype ι] in
theorem decays.diff (hg : decays G) (h : Nice R B) (d : ℕ) (v : E) :
    Summable (fun i => diffSum B R d v (G i)) :=
  summable_sum (fun _ _ => (hg.var_bound h _).1)
omit [Fintype ι] in
theorem total_lower (hg : decays G) (h : Nice R B) (hp : preserves G R)
    {d : ℕ} (hd : R^d=1) (v : E) {t : ℝ} (ht : 0<t) :
    total G B-t*(d*((moment G B v-total G B)/2)) ≤ total G (shrink B R d v t) := by
  have hs := (hg.wt h).sub ((hg.diff h d v).mul_left t)
  apply le_trans _ (hs.tsum_le_tsum (fun i => shrink_lower h d v (G i) ht)
    (hg.wt (h.shrunk hd v ht)))
  rw [(hg.wt h).tsum_sub ((hg.diff h d v).mul_left t),tsum_mul_left,←total]
  apply sub_le_sub_left
  apply mul_le_mul_of_nonneg_left _ ht.le
  simp only [diffSum]
  rw [Summable.tsum_finsetSum (f:=fun i j => variance B ((R^i) v) (G j))
    (fun _ _ => (hg.var_bound h _).1)]
  apply le_trans (sum_le_sum (s:=range d) (fun i _ => (hg.var_bound h ((R^i) v)).2))
  simp only [moment_rot hp h,sum_const,card_range,nsmul_eq_mul,le_refl]

theorem scalar_test (A D H Z : ℝ) (hA : 0 ≤ A) (hD : 0 < D) (hZ : 0 ≤ Z)
    (h : ∀ t : ℝ, 0 < t → exp (t/(1+t*D)*A)*(Z-t*H) ≤ Z) :
    A*Z ≤ H := by
  have e (t : ℝ) (ht : 0 < t) : A*Z ≤ H+t*(D+A)*H := by
    have h₁ : 0 < 1+t*D := by positivity
    have h₂ : 0 ≤ t/(1+t*D)*A := by positivity
    by_cases hh : 0 ≤ Z-t*H
    · have h₃ := (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) hh).trans (h t ht)
      apply le_of_mul_le_mul_left _ ht
      have h₄ := mul_le_mul_of_nonneg_left h₃ h₁.le
      field_simp at h₄
      linarith only [h₄]
    · have hh' : 0 < H := by
        by_contra! hx
        exact hh (sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos ht.le hx).trans hZ))
      linarith [mul_le_mul_of_nonneg_left (not_le.mp hh).le hA,mul_nonneg (mul_nonneg ht.le hD.le) hh'.le]
  have ht : Tendsto (fun t : ℝ => H+t*(D+A)*H) (𝓝[>] 0) (𝓝 H) := by
    have hf : Continuous (fun t : ℝ => H+t*(D+A)*H) := by fun_prop
    simpa using (hf.continuousWithinAt (x:=(0:ℝ)) (s:=Set.Ioi 0)).tendsto
  exact ge_of_tendsto ht (eventually_mem_nhdsWithin.mono e)

omit [Fintype ι] in
theorem opt_tilt (hg : decays G) (h : Nice R B) (hp : preserves G R) {d : ℕ}
    (hd : R^d=1) (hn : 0<d) (hmax : ∀ A, Nice R A → score G A ≤ score G B) (v : E) :
    total G B*(1+π*‖B v‖^2) ≤ moment G B v := by
  let A := π/2*d*‖B v‖^2
  let H := (d:ℝ)*((moment G B v-total G B)/2)
  have hs : A*total G B ≤ H := by
    apply scalar_test A (rate B d v) H _ (by unfold A;positivity) (rate_pos h _ _) (by linarith [hg.pos h])
    intro t ht
    apply (mul_le_mul_of_nonneg_left (total_lower hg h hp hd v ht) (exp_pos _).le).trans
    apply le_of_mul_le_mul_left _ (exp_pos (-(π/2)*massTr B))
    have he := hmax _ (h.shrunk hd v ht)
    rw [score_eq,score_eq] at he
    apply le_trans _ he
    rw [←mul_assoc,←exp_add,show massTr (shrink B R d v t)=
      massTr B-t/(1+t*rate B d v)*d*‖B v‖^2 from trace_move h _ _ _]
    exact le_of_eq (by unfold A;ring_nf)
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<d by positivity)
  unfold A H at hs
  linarith only [hs]

def bump (x : E) := exp (-π*‖x‖^2)
def lump (G : Point ι →+ E) (B : Op E) (y : E) :=
  ∑' i, wt B (G i-y)
omit [Fintype ι] in
theorem lump_eq (G : Point ι →+ E) (h : Nice R B) (v : E) :
    lump G B (B v)=wt B (B v)*moment G B v := by
  rw [lump,moment,←tsum_mul_left]
  exact tsum_congr fun i => by rw [h.wt_shift,tilt];ring
omit [Fintype ι] in
theorem lump_sum (hg : decays G) (h : Nice R B) (v : E) :
    Summable (fun i => wt B (G i-B v)) := by
  have e (i : Point ι) : wt B (G i-B v)=wt B (B v)*tilt B v (G i) := by
    rw [h.wt_shift,tilt];ring
  simp_rw [e];exact (hg.tilt h v).mul_left _
omit [FiniteDimensional ℝ E] [Fintype ι] in
theorem lump_invar (G : Point ι →+ E) (B : Op E) (i : Point ι) (y : E) :
    lump G B (y-G i)=lump G B y := by
  unfold lump
  rw [←Equiv.tsum_eq (Equiv.addRight i) (fun j => wt B (G j-y))]
  apply tsum_congr;intro j
  change wt B _=wt B (G (j+i)-y)
  rw [map_add];congr 1;abel
omit [Fintype ι] in
theorem lump_point (h : Nice R B)
    (he : ∀ v, total G B*exp (π*‖B v‖^2) ≤ moment G B v) (v : E) (i : Point ι) :
    total G B*wt B (G i-B v) ≤ lump G B (B v)*bump (G i-B v) := by
  by_cases ht : wt B (G i-B v)=0
  · rw [ht,mul_zero]
    exact mul_nonneg (tsum_nonneg (fun _ => wt_nn _ _)) (exp_pos _).le
  obtain ⟨u,hu⟩ := h.repr ht
  rw [←hu,←lump_invar G B i (B v),←neg_sub (G i),←hu,←map_neg,lump_eq G h,
    map_neg,h.wt_neg,bump,neg_mul]
  have hn := he (-u)
  rw [map_neg,norm_neg] at hn
  rw [exp_neg,←div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
  linarith only [mul_le_mul_of_nonneg_left hn (wt_nn B (B u))]

def thick (G : Point ι →+ E) (W : Submodule ℝ E) (c : ℝ) :=
  ∀ y ∈ W, ∃ l : Finset (Point ι), (∀ i ∈ l, G i ∈ W) ∧ c ≤ ∑ i ∈ l,bump (G i-y)
omit [Fintype ι] in
theorem thick_of (hg : decays G) (h : Nice R B)
    (he : ∀ v, total G B*exp (π*‖B v‖^2) ≤ moment G B v) {c : ℝ} (hc : c < total G B) :
    thick G (LinearMap.range B.toLinearMap) c := by
  rintro _ ⟨v,rfl⟩
  change ∃ l : Finset (Point ι), (∀ i ∈ l,G i ∈ LinearMap.range B.toLinearMap) ∧
    c ≤ ∑ i ∈ l,bump (G i-B v)
  have hp : 0 < lump G B (B v) := by
    rw [lump_eq G h,h.wt_eq]
    exact mul_pos (exp_pos _) (moment_pos hg h _)
  have hs : Tendsto (fun l : Finset (Point ι) =>
      ∑ i ∈ l, total G B*wt B (G i-B v)) atTop (𝓝 (total G B*lump G B (B v))) :=
    (lump_sum hg h v).hasSum.mul_left _
  obtain ⟨l,hl⟩ := (hs.eventually (lt_mem_nhds (mul_lt_mul_of_pos_right hc hp))).exists
  let p (i : Point ι) := wt B (G i-B v) ≠ 0
  refine ⟨l.filter p,?_,?_⟩
  · intro i hi
    obtain ⟨w,hw⟩ := h.repr (mem_filter.mp hi).2
    exact ⟨w+v,by change B (w+v)=_;rw [map_add,hw,sub_add_cancel]⟩
  apply le_of_mul_le_mul_right _ hp
  apply le_trans hl.le
  rw [mul_comm (∑ _ ∈ _,_),mul_sum]
  apply le_trans _ (sum_le_sum (s:=l.filter p) (fun i _ => lump_point h he v i))
  apply le_of_eq
  symm
  apply sum_subset (filter_subset _ _)
  intro i hi hnot
  have hv : ¬ p i := fun ha => hnot (mem_filter.mpr ⟨hi,ha⟩)
  simp [show wt B (G i-B v)=0 by simpa [p] using hv]

def normal (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Op E :=
  π⁻¹ • ContinuousLinearMap.id ℝ E
omit [FiniteDimensional ℝ E] in
theorem normal_nice (R : Rigid E) : Nice R (normal E) := by
  constructor
  · intro v
    simp [normal,real_inner_smul_right]
    positivity
  · intro v w;simp [normal,real_inner_smul_right,real_inner_smul_left]
  · intro x;simp [normal]
theorem trace_normal : massTr (normal E)=π⁻¹*Module.finrank ℝ E := by
  rw [trace_basis]
  simp [normal,real_inner_smul_right,OrthonormalBasis.norm_eq_one,mul_comm]
omit [FiniteDimensional ℝ E] in
theorem wt_normal (x : E) : wt (normal E) x=bump x := by
  have he : normal E (π • x)=x := inv_smul_smul₀ Real.pi_pos.ne' x
  have hv := (normal_nice (LinearIsometryEquiv.refl ℝ E)).wt_eq (π • x)
  rw [he,real_inner_smul_left,real_inner_self_eq_norm_sq,←neg_mul] at hv
  exact hv

def mass (G : Point ι →+ E) := ∑' i,bump (G i)
omit [Fintype ι] in
theorem decays.mass (hg : decays G) : Summable (fun i => bump (G i)) := by
  simp_rw [←wt_normal]
  exact hg.wt (normal_nice (LinearIsometryEquiv.refl ℝ E))

theorem reverse (hg : decays G) (hp : preserves G R)
    {d : ℕ} (hd : R^d=1) (hn : 0<d)
    (hm : exp ((Module.finrank ℝ E:ℝ)/2) < mass G) :
    ∃ (W : Submodule ℝ E) (c : ℝ), 1<c ∧ (∀ x ∈ W, R x ∈ W) ∧ thick G W c := by
  obtain ⟨B,h,hmax⟩ := score_max hg R
  have he : 1 < score G (normal E) := by
    rw [score_eq,trace_normal,show -(π/2)*(π⁻¹*(Module.finrank ℝ E:ℝ))=
      -((Module.finrank ℝ E:ℝ)/2) by field_simp,Real.exp_neg,inv_mul_eq_div,
      one_lt_div (by positivity)]
    simpa only [total,wt_normal,mass] using hm
  have hk := he.trans_le (hmax _ (normal_nice R))
  have hu : 1 < total G B := by
    rw [score_eq] at hk
    exact lt_of_lt_of_le hk (mul_le_of_le_one_left (by linarith [hg.pos h])
      (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by have := pi_pos;linarith) h.tr)))
  obtain ⟨c,hc,hc'⟩ := exists_between hu
  refine ⟨_,c,hc,?_,thick_of hg h (boosted hg h (opt_tilt hg h hp hd hn hmax)) hc'⟩
  rintro _ ⟨x,rfl⟩
  exact ⟨R x,h.comm x⟩
end SmallMass
end
