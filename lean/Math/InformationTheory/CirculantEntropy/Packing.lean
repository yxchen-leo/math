module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.InformationTheory.CirculantEntropy.Gaussian

-- Adapted and reorganized for Lean 4.35.0. See NOTICE for attribution.

@[expose] public section

-- Unfold Gaussian sums on a fundamental cube using finite approximations.
noncomputable section
namespace Pack
open MeasureTheory Finset Real SmallMass
open scoped Classical BigOperators RealInnerProductSpace
variable {ι κ : Type} [Fintype ι]
abbrev V (ι : Type) := ι → ℝ
abbrev H (ι : Type) := EuclideanSpace ℝ ι
def coord : Point ι →+ V ι where
  toFun a i := (a i:ℝ)
  map_zero' := by ext;simp
  map_add' := by intros;ext;simp

omit [Fintype ι] in
theorem coord_val (i : ι) (a : Point ι) : coord a i=(a i:ℝ) := rfl
omit [Fintype ι] in
theorem coord_inj : Function.Injective (coord (ι:=ι)) := by
  intro a b he
  ext i
  simpa [coord_val] using congrFun he i

def cube (ι : Type) := Set.univ.pi (fun _ : ι => Set.Ico (0:ℝ) 1)
omit [Fintype ι] in
theorem cube_sub : cube ι ⊆ Set.Icc (0 : V ι) 1 := by
  intro x hx
  have h := Set.mem_univ_pi.mp hx
  exact ⟨fun i => (h i).1,fun i => (h i).2.le⟩
theorem cube_meas : MeasurableSet (cube ι) := MeasurableSet.univ_pi fun _ => measurableSet_Ico
theorem cube_vol : volume (cube ι)=1 := by
  rw [volume_pi,cube,Measure.pi_pi]
  simp [Real.volume_Ico]
theorem cube_const (c : ℝ) : (∫ _ : V ι in cube ι,c)=c := by
  rw [setIntegral_const,Measure.real,cube_vol,ENNReal.toReal_one,one_smul]
theorem cube_int {A : Type} [NormedAddCommGroup A] {f : V ι → A} (hf : Continuous f) :
    IntegrableOn f (cube ι) volume :=
  (hf.continuousOn.integrableOn_compact (K:=Set.Icc 0 1) isCompact_Icc).mono_set cube_sub

omit [Fintype ι] in
theorem separate {x : V ι} {a b : Point ι} (ha : x-coord a ∈ cube ι) (hb : x-coord b ∈ cube ι) :
    a=b := by
  funext i
  have h₁ := Set.mem_univ_pi.mp ha i
  have h₂ := Set.mem_univ_pi.mp hb i
  simp only [Set.mem_Ico,Pi.sub_apply,coord_val] at h₁ h₂
  rcases lt_trichotomy (a i) (b i) with hab|hab|hab
  · have hh : (a i:ℝ)+1 ≤ (b i:ℝ) := by exact_mod_cast hab
    linarith
  · exact hab
  · have hh : (b i:ℝ)+1 ≤ (a i:ℝ) := by exact_mod_cast hab
    linarith

theorem integral_pieces {f : V ι → ℝ} (hi : Integrable f volume) (hn : ∀ x, 0 ≤ f x)
    (l : Finset (Point ι)) :
    (∑ a ∈ l, ∫ x in cube ι, f (x+coord a)) ≤ ∫ x,f x := by
  let g (a : Point ι) := (cube ι).indicator (fun x => f (x+coord a))
  let h (a : Point ι) (x : V ι) := g a (x-coord a)
  have hg (a : Point ι) : Integrable (h a) volume := by
    simp only [h,sub_eq_add_neg]
    exact ((hi.comp_add_right _).indicator cube_meas).comp_add_right _
  have he (a : Point ι) : (∫ x in cube ι,f (x+coord a))=∫ x,h a x := by
    simp only [h,sub_eq_add_neg,integral_add_right_eq_self]
    exact (integral_indicator cube_meas).symm
  simp_rw [he]
  rw [←integral_finsetSum l (f:=h) (fun a _ => hg a)]
  apply integral_mono (integrable_finsetSum _ (fun a _ => hg a)) hi
  intro x
  dsimp only
  by_cases ha : ∃ a ∈ l, x-coord a ∈ cube ι
  · obtain ⟨a,hal,hc⟩ := ha
    rw [sum_eq_single_of_mem a hal]
    · simp only [h,g,Set.indicator_of_mem hc,sub_add_cancel,le_refl]
    intro b _ hb
    exact Set.indicator_of_notMem (fun hb' => hb (separate hb' hc)) _
  push Not at ha
  rw [sum_eq_zero (f:=fun i => h i x) (fun a hal => Set.indicator_of_notMem (ha a hal) (fun x => f (x+coord a)))]
  exact hn _

theorem compact_sums {X : Type} [TopologicalSpace X] {K : Set X} (hk : IsCompact K)
    {f : κ → X → ℝ} (hf : ∀ i, Continuous (f i)) (hn : ∀ i x, 0 ≤ f i x)
    {g : X → ℝ} (hg : Continuous g)
    (h : ∀ x ∈ K, ∃ l : Finset κ, g x < ∑ i ∈ l,f i x) :
    ∃ l : Finset κ, ∀ x ∈ K, g x < ∑ i ∈ l,f i x := by
  let U (l : Finset κ) := {x | g x < ∑ i ∈ l,f i x}
  have ho (l : Finset κ) : IsOpen (U l) :=
    isOpen_lt hg (continuous_finsetSum _ (fun i _ => hf i))
  obtain ⟨t,ht⟩ := hk.elim_finite_subcover U ho (fun x hx => Set.mem_iUnion.mpr (h x hx))
  refine ⟨t.biUnion id,fun x hx => ?_⟩
  obtain ⟨l,hl,hx⟩ := Set.mem_iUnion₂.mp (ht hx)
  exact lt_of_lt_of_le hx (sum_le_sum_of_subset_of_nonneg
    (fun i hi => mem_biUnion.mpr ⟨l,hl,hi⟩) (fun i _ _ => hn _ _))

theorem periodic_lower {f : V ι → ℝ} (hf : Continuous f)
    (hi : Integrable f volume) (hn : ∀ x, 0 ≤ f x)
    {a : ℝ} (h : ∀ x, ∃ l : Finset (Point ι), a ≤ ∑ i ∈ l, f (x+coord i)) :
    a ≤ ∫ x,f x := by
  by_contra! hh
  obtain ⟨c,hc,hc'⟩ := exists_between hh
  obtain ⟨l,hl⟩ := compact_sums (isCompact_Icc (a:=(0:V ι)) (b:=1))
    (f:=fun i x => f (x+coord i)) (fun i => by fun_prop) (fun i x => hn _) (g:=fun _ => c)
    continuous_const (fun x _ => by obtain ⟨l,e⟩ := h x;exact ⟨l,hc'.trans_le e⟩)
  apply hc.not_ge
  apply le_trans _ (integral_pieces hi hn l)
  rw [←integral_finsetSum l (f:=fun i x => f (x+coord i)) (fun a _ => (hi.comp_add_right _).integrableOn),
    ←cube_const (ι:=ι) c]
  exact setIntegral_mono_on (cube_int continuous_const) (cube_int (by fun_prop)) cube_meas
    (fun x hx => (hl x (cube_sub hx)).le)

def sqn (x : V ι) := ∑ i,x i^2
def gauss (s : ℝ) (x : V ι) := exp (-π*s^2*sqn x)

theorem gauss_nn (s : ℝ) (x : V ι) : 0 ≤ gauss s x := (exp_pos _).le
theorem gauss_ct (s : ℝ) : Continuous (gauss s (ι:=ι)) := by unfold gauss sqn;fun_prop
theorem gauss_prod (s : ℝ) (x : V ι) :
    gauss s x=∏ i,exp (-(π*s^2)*x i^2) := by
  rw [gauss,sqn,mul_sum,←Real.exp_sum,neg_mul]

theorem gauss_int {s : ℝ} (hs : 0<s) : Integrable (gauss s (ι:=ι)) volume := by
  change Integrable (fun x : V ι => gauss s x) _
  simp_rw [gauss_prod]
  rw [volume_pi]
  exact Integrable.fintype_prod (f:=fun _ x => exp (-(π*s^2)*x^2))
    (fun _ => integrable_exp_neg_mul_sq (by positivity))

theorem integral_gauss {s : ℝ} (hs : 0<s) : (∫ x : V ι,gauss s x)=s⁻¹^Fintype.card ι := by
  simp_rw [gauss_prod]
  rw [volume_pi,integral_fintype_prod_eq_prod (fun _ x => exp (-(π*s^2)*x^2))]
  simp_rw [integral_gaussian, show π/(π*s^2)=s⁻¹^2 by field_simp,Real.sqrt_sq (by positivity : 0 ≤ s⁻¹)]
  simp

abbrev Lin (ι : Type) := V ι →ₗ[ℝ] V ι
theorem unit_det {T : Lin ι} (h : |LinearMap.det T|=1) :
    MeasurePreserving T volume volume := by
  have hn : LinearMap.det T≠0 := by intro e;simp [e] at h
  refine ⟨T.continuous_of_finiteDimensional.measurable,?_⟩
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hn,abs_inv,h]
  simp
theorem integral_comp {T : Lin ι} (h : |LinearMap.det T|=1) {f : V ι → ℝ} (hf : Continuous f) :
    (∫ x,f (T x))=∫ x,f x := by
  rw [←integral_map (unit_det h).measurable.aemeasurable hf.aestronglyMeasurable,(unit_det h).map_eq]

theorem sum_pi {k : Type} [RCLike k] {f : ι → ℤ → k} {c : ι → k}
    (h : ∀ i,HasSum (f i) (c i)) : HasSum (fun x : Point ι => ∏ i,f i (x i)) (∏ i,c i) := by
  have eq : Measure.pi (fun _ : ι => Measure.count (α:=ℤ))=Measure.count := by
    apply Measure.ext_of_singleton
    intro x
    simp [Measure.pi_singleton]
  have hi i := integrable_count_iff.mpr (h i).summable.norm
  have hp := Integrable.fintype_prod hi
  have he := integral_fintype_prod_eq_prod (μ:=fun _ => Measure.count) f
  rw [eq] at hp he
  simp_rw [integral_countable hp,integral_countable (hi _),Measure.real,
    Measure.count_singleton,ENNReal.toReal_one,one_smul,(h _).tsum_eq] at he
  rw [←he]
  exact (integrable_count_iff.mp hp).of_norm.hasSum

theorem geom_sum {s : ℝ} (hs : 0<s) :
    Summable (fun x : ℤ => exp (-s*|(x:ℝ)|)) := by
  have h := summable_geometric_of_lt_one (exp_pos (-s)).le (exp_lt_one_iff.mpr (by linarith))
  simp_rw [←exp_nat_mul] at h
  apply Summable.of_nat_of_neg <;> simpa [mul_comm] using h

def lat (U : V ι ≃ₗ[ℝ] H ι) : Point ι →+ H ι := U.toLinearMap.toAddMonoidHom.comp coord
omit [Fintype ι] in
theorem lat_val (U : V ι ≃ₗ[ℝ] H ι) (i : Point ι) : lat U i=U (coord i) := rfl
omit [Fintype ι] in
theorem lat_inj (U : V ι ≃ₗ[ℝ] H ι) : Function.Injective (lat U) :=
  U.injective.comp coord_inj

theorem lat_decay (U : V ι ≃ₗ[ℝ] H ι) : decays (lat U) := by
  let A := U.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let C := (Fintype.card ι:ℝ)*‖A‖+1
  have hc : 0<C := by unfold C;positivity
  have hs := (sum_pi (ι:=ι) (fun _ => (geom_sum (inv_pos.mpr hc)).hasSum)).summable
  refine Summable.of_nonneg_of_le (fun _ => (exp_pos _).le) ?_ hs
  intro x
  simp only [←exp_sum,←mul_sum,exp_le_exp]
  have h : ∑ i,|(x i:ℝ)| ≤ C*‖lat U x‖ := by
    have ha : A (lat U x)=coord x := U.symm_apply_apply _
    calc
      _ ≤ ∑ _i : ι,‖A‖*‖lat U x‖ := by
        apply sum_le_sum
        intro i _
        have he := A.le_opNorm (lat U x)
        rw [ha] at he
        exact (norm_le_pi_norm (coord x) i).trans he
      _ ≤ _ := by simp only [sum_const,card_univ,nsmul_eq_mul,C];nlinarith [norm_nonneg (lat U x)]
  rw [neg_mul,neg_mul,inv_mul_eq_div]
  linarith [(div_le_iff₀ hc).mpr (h.trans_eq (mul_comm _ _)),norm_nonneg (lat U x)]

abbrev D (ι : Type) := ι ⊕ ι
def fst {A : Type} (x : D ι → A) (i : ι) := x (.inl i)
def snd {A : Type} (x : D ι → A) (i : ι) := x (.inr i)
def pair {A : Type} (x y : ι → A) : D ι → A := Sum.elim x y
omit [Fintype ι] in
@[simp] theorem fst_pair {A : Type} (x y : ι → A) : fst (pair x y)=x := rfl
omit [Fintype ι] in
@[simp] theorem snd_pair {A : Type} (x y : ι → A) : snd (pair x y)=y := rfl
omit [Fintype ι] in
@[simp] theorem pair_eta {A : Type} (x : D ι → A) : pair (fst x) (snd x)=x := by
  funext i;cases i <;> rfl

def block (T : Lin ι) : Lin (D ι) where
  toFun x := pair ((128:ℝ)⁻¹ • fst x) ((128:ℝ) • (snd x-T (fst x)))
  map_add' x y := by
    have hl : fst (x+y)=fst x+fst y := rfl
    have hr : snd (x+y)=snd x+snd y := rfl
    rw [hl,hr,map_add,add_sub_add_comm,smul_add,smul_add]
    ext i;cases i <;> rfl
  map_smul' a x := by
    have hl : fst (a • x)=a • fst x := rfl
    have hr : snd (a • x)=a • snd x := rfl
    rw [hl,hr,map_smul,←smul_sub,smul_comm _ a,smul_comm (128:ℝ) a]
    ext i;cases i <;> rfl

theorem block_det (T : Lin ι) : |LinearMap.det (block T)|=1 := by
  have he : LinearMap.toMatrix' (block T)=Matrix.fromBlocks
      ((128:ℝ)⁻¹ • (1:Matrix ι ι ℝ)) 0 ((-128:ℝ) • LinearMap.toMatrix' T)
      ((128:ℝ) • (1:Matrix ι ι ℝ)) := by
    have hl (j : ι) : fst (Pi.single (Sum.inl j) (1:ℝ) : V (D ι))=Pi.single j 1 := by
      ext i;simp [fst,Pi.single_apply]
    have hr (j : ι) : fst (Pi.single (Sum.inr j) (1:ℝ) : V (D ι))=0 := by
      ext i;simp [fst]
    ext i j
    cases i <;> cases j <;>
      simp [LinearMap.toMatrix'_apply,block,pair,hl,hr,snd,Pi.single_apply, Matrix.one_apply]
  rw [←LinearMap.det_toMatrix',he,Matrix.det_fromBlocks_zero₁₂, Matrix.det_smul,Matrix.det_smul]
  simp

def embed (T : Lin ι) : V (D ι) ≃ₗ[ℝ] H (D ι) :=
  ((block T).equivOfDetNeZero (by
    intro h;have := block_det T;simp [h] at this)).trans
    (WithLp.linearEquiv 2 ℝ (V (D ι))).symm

theorem embed_bump (T : Lin ι) (x : V (D ι)) :
    bump (embed T x)=gauss 1 (block T x) := by
  change exp (-π*‖(WithLp.toLp 2 (block T x) : H (D ι))‖^2)=_
  rw [PiLp.norm_sq_eq_of_L2]
  simp [gauss,sqn,Real.norm_eq_abs]

def kernel (T : Lin ι) (x : V ι) := gauss 128⁻¹ x*gauss 128 (T x)
theorem embed_pair (T : Lin ι) (x y : V ι) :
    bump (embed T (pair x y))=gauss 128⁻¹ x*gauss 128 (y-T x) := by
  rw [embed_bump,gauss,gauss,gauss,←exp_add]
  congr 1
  simp only [sqn,Fintype.sum_sum_type,block,LinearMap.coe_mk,AddHom.coe_mk,pair,Sum.elim_inl,
    Sum.elim_inr,Pi.smul_apply,smul_eq_mul,mul_pow,←mul_sum, fst]
  change -π*1^2*(_+128^2*∑ i,(y-T x) i ^2)=_
  ring

theorem kernel_int (T : Lin ι) : Integrable (kernel T) volume := by
  have ht := T.continuous_of_finiteDimensional
  apply (gauss_int (by norm_num : (0:ℝ)<128⁻¹)).mono'
    ((gauss_ct _).mul ((gauss_ct _).comp ht)).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro x
  dsimp [Function.comp]
  rw [abs_of_nonneg (mul_nonneg (gauss_nn _ _) (gauss_nn _ _))]
  apply mul_le_of_le_one_right (gauss_nn _ _)
  exact exp_le_one_iff.mpr (by rw [neg_mul,neg_mul]; unfold sqn;exact neg_nonpos.mpr (by positivity))

def J (T : Lin ι) := ∫ x,kernel T x
theorem kernel_ct (T : Lin ι) : Continuous (kernel T) :=
  (gauss_ct _).mul ((gauss_ct _).comp T.continuous_of_finiteDimensional)
theorem kernel_nn (T : Lin ι) (x : V ι) : 0 ≤ kernel T x := mul_nonneg (gauss_nn _ _) (gauss_nn _ _)

variable [Fintype κ]
theorem slice {U : V ι ≃ₗ[ℝ] H ι} {W : Submodule ℝ (H ι)} {c : ℝ}
    (h : thick (lat U) W c)
    (L : V κ →ₗ[ℝ] H ι) (hL : ∀ x,L x ∈ W)
    (p : Point ι → Point κ) (hp : ∀ i,lat U i ∈ W → lat U i=L (coord (p i)))
    (t : Finset (Point κ))
    (ht : ∀ a ∈ t,∀ b ∈ t, ∀ i,lat U i ∈ W → ∀ j,lat U j ∈ W → a+p i=b+p j → a=b)
    {f : V κ → ℝ} (hf : ∀ x,bump (L x)=f x)
    (hi : Integrable f volume) (hc : Continuous f) (hn : ∀ x,0 ≤ f x) :
    t.card*c ≤ ∫ x,f x := by
  apply periodic_lower hc hi hn
  intro x
  choose u hu hv using fun a : Point κ => h _ (W.neg_mem (hL (x+coord a)))
  let g (z : (a : Point κ) × Point ι) := z.1+p z.2
  have hj : Set.InjOn g ↑(t.sigma u) := by
    rintro ⟨a,i⟩ ha ⟨b,j⟩ hb he
    obtain ⟨ha,hi⟩ := mem_sigma.mp ha
    obtain ⟨hb,hj⟩ := mem_sigma.mp hb
    have mi := hu a i hi
    have mj := hu b j hj
    have hab := ht a ha b hb i mi j mj he
    subst b
    have hij := add_left_cancel (show a+p i=a+p j from he)
    have : i=j := lat_inj U (by rw [hp i mi,hp j mj,hij])
    subst j;rfl
  refine ⟨(t.sigma u).image g,?_⟩
  have he : (∑ k ∈ (t.sigma u).image g,f (x+coord k))=
      ∑ a ∈ t,∑ i ∈ u a,bump (lat U i - -L (x+coord a)) := by
    rw [sum_image hj,sum_sigma]
    refine sum_congr rfl fun a _ => sum_congr rfl fun i hi => ?_
    dsimp [g]
    rw [map_add,←hf,←add_assoc,map_add,hp i (hu a i hi),sub_neg_eq_add,add_comm]
  exact (show (t.card:ℝ)*c ≤ ∑ k ∈ (t.sigma u).image g,f (x+coord k) by
    rw [he]
    simpa using sum_le_sum (s:=t) (fun a _ => hv a))

def line (A B : Lin ι) : V ι →ₗ[ℝ] V (D ι) where
  toFun x := pair (A x) (B x)
  map_add' x y := by rw [map_add,map_add];ext i;cases i <;> rfl
  map_smul' a x := by rw [map_smul,map_smul];ext i;cases i <;> rfl

omit [Fintype ι] in
theorem coord_pair (a b : Point ι) : coord (pair a b)=pair (coord a) (coord b) := by
  ext i;cases i <;> rfl
omit [Fintype ι] in
theorem split_coord (i : Point (D ι)) : coord i=pair (coord (fst i)) (coord (snd i)) := by
  rw [←coord_pair,pair_eta]

variable {T : Lin ι} {W : Submodule ℝ (H (D ι))} {c : ℝ}
theorem not_full (h : thick (lat (embed T)) W c) (hc : 1<c) :
    ¬∀ x,embed T x ∈ W := by
  intro he
  have hi := ((unit_det (block_det T)).integrable_comp
    (gauss_ct 1).aestronglyMeasurable).2 (gauss_int zero_lt_one)
  have h₁ := slice h (embed T).toLinearMap he id (fun _ _ => rfl)
    {0} (by simp) (embed_bump T) hi ((gauss_ct _).comp (block T).continuous_of_finiteDimensional)
    (fun x => gauss_nn _ _)
  rw [integral_comp (block_det T) (gauss_ct _),integral_gauss zero_lt_one] at h₁
  exact hc.not_ge (by simpa using h₁)

theorem not_vertical (h : thick (lat (embed T)) W c) (hc : 1<c)
    (he : ∀ x,embed T (pair 0 x) ∈ W) :
    ∃ i : Point (D ι),lat (embed T) i ∈ W ∧ fst i≠0 := by
  by_contra! hh
  let L := (embed T).toLinearMap.comp (line 0 LinearMap.id)
  have hl x : bump (L x)=gauss 128 x := by
    change bump (embed T (pair 0 x))=_
    rw [embed_pair,map_zero,sub_zero]
    simp [gauss,sqn]
  have hm (i) (hi : lat (embed T) i ∈ W) : lat (embed T) i=L (coord (snd i)) := by
    rw [lat_val,split_coord,hh i hi,map_zero]
    rfl
  have h₁ := slice h L he snd hm {0} (by simp) hl (gauss_int (by norm_num)) (gauss_ct _) (gauss_nn _)
  rw [integral_gauss (by norm_num)] at h₁
  exact hc.not_ge (le_trans (by simpa using h₁)
    (pow_le_one₀ (by norm_num : (0:ℝ) ≤ 128⁻¹) (by norm_num)))

theorem nonzero_vec (h : thick (lat (embed T)) W c) (hc : 1<c) :
    ∃ i : Point (D ι),lat (embed T) i ∈ W ∧ i≠0 := by
  by_contra! hh
  obtain ⟨l,hl,hs⟩ := h _ W.zero_mem
  have he := sum_le_sum_of_subset_of_nonneg (s:=l) (t:={0})
    (fun i hi => mem_singleton.mpr (hh i (hl i hi)))
    (f:=fun i => bump (lat (embed T) i-0)) (fun i _ _ => (exp_pos _).le)
  exact hc.not_ge (by simpa [bump] using hs.trans he)

theorem graph_bound (h : thick (lat (embed T)) W c) (hc : 1<c)
    (A : Lin ι) (he : ∀ x,embed T (pair x (A x)) ∈ W)
    (hp : ∀ i,lat (embed T) i ∈ W → coord (snd i)=A (coord (fst i)))
    (t : Finset (Point ι)) (htn : t.Nonempty)
    (ht : ∀ a ∈ t,∀ b ∈ t, ∀ i,lat (embed T) i ∈ W → ∀ j,lat (embed T) j ∈ W →
      a+fst i=b+fst j → a=b) :
    (t.card:ℝ)<J (T-A) := by
  let L := (embed T).toLinearMap.comp (line LinearMap.id A)
  have hl x : bump (L x)=kernel (T-A) x := by
    change bump (embed T (pair x (A x)))=_
    rw [embed_pair,kernel,LinearMap.sub_apply,←neg_sub (A x)]
    simp [gauss,sqn,sub_sq_comm]
  have hm (i) (hi : lat (embed T) i ∈ W) : lat (embed T) i=L (coord (fst i)) := by
    rw [lat_val,split_coord,hp i hi]
    rfl
  exact lt_of_lt_of_le (lt_mul_of_one_lt_right (by exact_mod_cast card_pos.mpr htn) hc)
    (slice h L he fst hm t ht hl (kernel_int _) (kernel_ct _) (kernel_nn _))

-- Negacyclic convolution, real Fourier coordinates, and an integrable majorant.
end Pack
end
