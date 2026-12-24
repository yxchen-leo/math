module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.InformationTheory.CirculantEntropy.Exceptional

-- Adapted and reorganized for Lean 4.35.0. See NOTICE for attribution.

@[expose] public section

-- Gaussian summation and a norm estimate for a block of six binary digits.
noncomputable section
namespace Osc
open Pack SmallMass Negacyclic Real Finset MeasureTheory
open scoped Classical BigOperators ComplexConjugate
variable {ι : Type} [Fintype ι]
def chi (x : ℝ) := Complex.exp ((2*π*x:ℝ)*Complex.I)
theorem chi_cont : Continuous chi := by unfold chi;fun_prop
@[simp] theorem chi_zero : chi 0=1 := by simp [chi]
@[simp] theorem chi_norm (x : ℝ) : ‖chi x‖=1 := Complex.norm_exp_ofReal_mul_I _
theorem chi_add (x y : ℝ) : chi (x+y)=chi x*chi y := by
  rw [chi,chi,chi,mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]
theorem chi_neg (x : ℝ) : chi (-x)=conj (chi x) := by
  rw [chi,chi,←Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,mul_neg,mul_neg,
    Complex.ofReal_neg,neg_mul]
theorem chi_sub (x y : ℝ) : chi (x-y)=chi x*conj (chi y) := by rw [sub_eq_add_neg,chi_add,chi_neg]
def g (s x : ℝ) := exp (-(π*s^2)*x^2)
theorem g_pos (s x : ℝ) : 0<g s x := exp_pos _
theorem g_sum {s : ℝ} (hs : 0<s) (t : ℝ) : Summable (fun n : ℤ => g s (n-t)) := by
  have hp : 0 < π*s^2 := by positivity
  have he := (geom_sum hp).mul_left (exp (π*s^2*(t^2+1)))
  apply Summable.of_nonneg_of_le (fun n => (g_pos _ _).le) _ he
  intro n
  rw [g,←exp_add,exp_le_exp]
  have hh : |(n:ℝ)| ≤ ((n:ℝ)-t)^2+(t^2+1) := by
    have hx := sq_nonneg (|(n:ℝ)|-1)
    nlinarith [sq_abs (n:ℝ),sq_nonneg ((n:ℝ)-2*t)]
  linarith [mul_le_mul_of_nonneg_left hh hp.le]

def win (s u : ℝ) := ∑' n : ℤ,g s (n-u)
theorem win_nn (s u : ℝ) : 0 ≤ win s u := tsum_nonneg fun _ => (g_pos _ _).le
theorem phase_sum (u : ℝ) : Summable (fun n : ℤ => (g 128⁻¹ n:ℂ)*chi (n*u)) := by
  apply Summable.of_norm
  simp only [norm_mul,chi_norm,mul_one,Complex.norm_real,
    Real.norm_of_nonneg (g_pos _ _).le]
  simpa using g_sum (by norm_num : (0:ℝ)<128⁻¹) 0

theorem one_dim (u : ℝ) :
    HasSum (fun n : ℤ => (g 128⁻¹ n:ℂ)*chi (n*u)) (128*(win 128 u:ℂ)) := by
  let a := (128:ℝ)⁻¹^2
  have hh : (a:ℂ)^((1:ℂ)/2)=128⁻¹ := by
    rw [show (1:ℂ)/2=↑((1:ℝ)/2) by norm_num,←Complex.ofReal_cpow (by unfold a;positivity),
      ←Real.sqrt_eq_rpow,Real.sqrt_sq (by norm_num : (0:ℝ)≤128⁻¹)]
    norm_num
  have h := Complex.tsum_exp_neg_quadratic (a:=(a:ℂ)) (by rw [Complex.ofReal_re];unfold a;positivity)
    (Complex.I*u)
  rw [hh,one_div,inv_inv] at h
  rw [(phase_sum u).hasSum_iff]
  rw [win,Complex.ofReal_tsum]
  refine Eq.trans ?_ (h.trans ?_)
  · apply tsum_congr
    intro n
    rw [g,Complex.ofReal_exp,chi,←Complex.exp_add]
    congr 1
    unfold a;push_cast;ring
  congr 1
  apply tsum_congr
  intro n
  rw [g,Complex.ofReal_exp,←mul_assoc Complex.I Complex.I,Complex.I_mul_I]
  congr 1
  unfold a;push_cast;ring

theorem chi_sum {κ : Type} (s : Finset κ) (f : κ → ℝ) :
    chi (∑ i ∈ s,f i)=∏ i ∈ s,chi (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [sum_insert hi,prod_insert hi,chi_add,ih]

def lump (x : V ι) := ∏ i,win 128 (x i)
theorem lump_nn (x : V ι) : 0 ≤ lump x := prod_nonneg fun _ _ => win_nn _ _
theorem lump_sum (x : V ι) :
    HasSum (fun a : Point ι => gauss 128 (coord a-x)) (lump x) := by
  apply (sum_pi (fun i => (g_sum (by norm_num : (0:ℝ)<128) (x i)).hasSum)).congr_fun
  intro a
  rw [gauss_prod];rfl

def dot (a : Point ι) (u : V ι) := ∑ i,coord a i*u i
theorem dot_sub (a : Point ι) (u v : V ι) : dot a (u-v)=dot a u-dot a v := by
  simp [dot,mul_sub,sum_sub_distrib]
theorem dot_add (a b : Point ι) (u : V ι) : dot (a+b) u=dot a u+dot b u := by
  simp [dot,add_mul,sum_add_distrib]
def rho (a : Point ι) := gauss 128⁻¹ (coord a)
theorem rho_pos (a : Point ι) : 0<rho a := exp_pos _

theorem poisson (u : V ι) :
    HasSum (fun a : Point ι => (rho a:ℂ)*chi (dot a u)) ((128:ℂ)^Fintype.card ι*lump u) := by
  have h := sum_pi (fun i => one_dim (u i))
  rw [prod_mul_distrib,prod_const,card_univ,←Complex.ofReal_prod] at h
  refine h.congr_fun fun a => ?_
  rw [rho,gauss_prod,dot,chi_sum,Complex.ofReal_prod,prod_mul_distrib]
  rfl

def pp : Point ι × Point ι ≃ Point (D ι) where
  toFun p := pair p.1 p.2
  invFun a := (fst a,snd a)
  left_inv _ := rfl
  right_inv a := pair_eta a
theorem mass_sum (U : Lin ι) : HasSum (fun a : Point ι => rho a*lump (U (coord a)))
    (mass (lat (embed U))) := by
  have h := (Equiv.hasSum_iff pp).2 (lat_decay (embed U)).mass.hasSum
  refine h.prod_fiberwise ?_
  intro a
  refine ((lump_sum (U (coord a))).mul_left (rho a)).congr_fun ?_
  intro b
  change bump (lat (embed U) (pair a b))=_
  rw [lat_val,coord_pair,embed_pair]
  rfl

def amp (U : Lin ι) (f : Point ι → ℂ) (s : Finset (Point ι)) (a : Point ι) :=
  ∑ b ∈ s,f b*chi (dot a (U (coord b)))
theorem amp_sq (U : Lin ι) (f : Point ι → ℂ) (s : Finset (Point ι)) (a : Point ι) :
    (↑(‖amp U f s a‖^2):ℂ) =
      ∑ b ∈ s,∑ c ∈ s,f b*conj (f c)*chi (dot a (U (coord (b-c)))) := by
  rw [←Complex.normSq_eq_norm_sq,←Complex.mul_conj,amp,map_sum,sum_mul]
  apply sum_congr rfl
  intro b _
  rw [mul_sum]
  apply sum_congr rfl
  intro c _
  rw [map_mul,map_sub,map_sub,dot_sub,chi_sub]
  ring

theorem osc_sum (U : Lin ι) (f : Point ι → ℂ) (s : Finset (Point ι)) :
    HasSum (fun a => (↑(rho a*‖amp U f s a‖^2):ℂ))
      (∑ b ∈ s,∑ c ∈ s,f b*conj (f c)*(128^Fintype.card ι*lump (U (coord (b-c))))) := by
  have h := hasSum_sum (s:=s) fun b _ => hasSum_sum (s:=s) fun c _ =>
    (poisson (U (coord (b-c)))).mul_left (f b*conj (f c))
  refine h.congr_fun ?_
  intro a
  rw [Complex.ofReal_mul,amp_sq,mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_sum]
  apply sum_congr rfl;intros;ring

theorem osc_upper (U : Lin ι) (f : Point ι → ℂ) (s t : Finset (Point ι))
    (hf : ∀ b ∈ s,‖f b‖=1) :
    ∑ a ∈ t,rho a*‖amp U f s a‖^2 ≤
      128^Fintype.card ι*∑ b ∈ s,∑ c ∈ s,lump (U (coord (b-c))) := by
  have h := Complex.reCLM.hasSum (osc_sum U f s)
  simp only [Complex.reCLM_apply,Complex.ofReal_re] at h
  apply le_trans ((h.summable.sum_le_tsum t (fun i _ => mul_nonneg (rho_pos _).le (sq_nonneg _))).trans_eq
    h.tsum_eq)
  rw [Complex.re_sum,mul_sum]
  refine sum_le_sum fun b hb => ?_
  rw [Complex.re_sum,mul_sum]
  refine sum_le_sum fun c hc => (Complex.re_le_norm _).trans ?_
  simp [hf b hb,hf c hc,norm_pow,Real.norm_of_nonneg (lump_nn _)]

def box (ι : Type) [Fintype ι] : Finset (Point ι) :=
  Fintype.piFinset (fun _ => Ico (0:ℤ) 64)
theorem mem_box (x : Point ι) : x ∈ box ι ↔ ∀ i,0 ≤ x i ∧ x i < 64 := by
  simp [box,Fintype.mem_piFinset]
theorem box_card : (box ι).card=64^Fintype.card ι := by
  simp [box,Fintype.card_piFinset,Int.card_Ico]

theorem diff_card (d : Point ι) :
    ((box ι).filter (fun x => x-d ∈ box ι)).card =
      ∏ i,(64-|d i|).toNat := by
  let h i := Ico (max 0 (d i)) (min 64 (64+d i))
  have he : (box ι).filter (fun x => x-d ∈ box ι)=Fintype.piFinset h := by
    ext x
    simp only [mem_filter,mem_box,Fintype.mem_piFinset,h,mem_Ico,Pi.sub_apply]
    constructor
    · rintro ⟨h,g⟩ i;have := h i;have := g i;omega
    intro h;constructor <;> intro i <;> have := h i <;> omega
  rw [he,Fintype.card_piFinset]
  apply prod_congr rfl
  intro i _
  rw [show h i=Ico _ _ from rfl,Int.card_Ico]
  rcases le_total 0 (d i) with h|h
  · rw [abs_of_nonneg h];omega
  rw [abs_of_nonpos h];omega

theorem one_card (d : ℤ) : ((64-|d|).toNat:ℝ) ≤ 64*g 128⁻¹ d := by
  by_cases h : 64 ≤ |d|
  · rw [Int.toNat_of_nonpos (by omega : 64-|d| ≤ 0),Nat.cast_zero]
    exact mul_nonneg (by norm_num) (g_pos _ _).le
  have hu : |(d:ℝ)| ≤ 64 := by exact_mod_cast (not_le.mp h).le
  rw [←Int.cast_natCast,Int.toNat_of_nonneg (by omega : 0 ≤ 64-|d|),Int.cast_sub,Int.cast_abs]
  norm_num only [Int.cast_ofNat]
  unfold g
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by norm_num))
  have he : (d:ℝ)^2 ≤ 64*|(d:ℝ)| := by
    rw [←sq_abs,sq];exact mul_le_mul_of_nonneg_right hu (abs_nonneg _)
  nlinarith only [mul_le_mul_of_nonneg_right pi_lt_four.le (sq_nonneg (d:ℝ)),he]

theorem diff_upper (d : Point ι) :
    (((box ι).filter (fun x => x-d ∈ box ι)).card:ℝ) ≤ 64^Fintype.card ι*rho d := by
  rw [diff_card,Nat.cast_prod,rho,gauss_prod,←card_univ,←prod_const,←prod_mul_distrib]
  exact prod_le_prod₀ (fun i _ => by positivity) fun i _ => one_card _

theorem pair_expansion (s : Finset (Point ι)) (f : Point ι → ℝ) :
    (∑ b ∈ s,∑ c ∈ s,f (b-c))=
    ∑ d ∈ (s ×ˢ s).image (fun p => p.1-p.2),((s.filter (fun x => x-d ∈ s)).card:ℝ)*f d := by
  rw [←sum_product' s s (fun b c => f (b-c))]
  let g (p : Point ι × Point ι) := p.1-p.2
  rw [←sum_fiberwise_of_maps_to' (g:=g) (t:=(s ×ˢ s).image g)
    (fun i hi => mem_image_of_mem _ hi) f]
  apply sum_congr rfl
  intro d _
  rw [sum_const,nsmul_eq_mul]
  congr 2
  apply card_bij' (fun p _ => p.1) (fun b _ => (b,b-d))
  · rintro ⟨b,c⟩ h
    simp [g] at h
    simp [h.1.1,←h.2,h.1.2]
  · intro b hb;simp [g,(mem_filter.mp hb).1,(mem_filter.mp hb).2]
  · rintro ⟨b,c⟩ h
    simp [g] at h
    simp [←h.2]
  · intros;rfl

theorem collision (U : Lin ι) :
    (∑ b ∈ box ι,∑ c ∈ box ι,lump (U (coord (b-c)))) ≤
      64^Fintype.card ι*mass (lat (embed U)) := by
  let s := box ι
  let t := (s ×ˢ s).image (fun p => p.1-p.2)
  rw [pair_expansion s (fun d => lump (U (coord d)))]
  have h := mass_sum U
  apply le_trans _ (mul_le_mul_of_nonneg_left
    ((h.summable.sum_le_tsum t (fun i _ => mul_nonneg (rho_pos _).le (lump_nn _))).trans_eq
      h.tsum_eq) (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro d _
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (diff_upper d) (lump_nn _)

def centre (ι : Type) : Point ι := fun _ => 32
theorem centre_rho {x : Point ι} (h : x ∈ box ι) :
    1 ≤ (exp (1/4))^Fintype.card ι*rho (x-centre ι) := by
  rw [rho,gauss_prod,←card_univ,←prod_const,←prod_mul_distrib]
  apply one_le_prod₀
  intro i _
  obtain ⟨hi,hj⟩ := (mem_box x).mp h i
  have hs : (coord (x-centre ι) i)^2 ≤ 1024 := by
    have hu : (x i:ℝ) ≤ 64 := by exact_mod_cast hj.le
    have hl : 0 ≤ (x i:ℝ) := by exact_mod_cast hi
    simp only [coord_val,Pi.sub_apply,centre,Int.cast_sub,Int.cast_ofNat]
    nlinarith
  rw [←exp_add,Real.one_le_exp_iff]
  nlinarith only [mul_le_mul_of_nonneg_right pi_lt_four.le (sq_nonneg (coord (x-centre ι) i)),hs]

theorem base_bound (U : Lin ι) (f : Point ι → ℂ) (hf : ∀ b ∈ box ι,‖f b‖=1) :
    (∑ a ∈ box ι,‖amp U f (box ι) a‖^2) ≤
      exp (1/4)^Fintype.card ι*(128^Fintype.card ι*(64^Fintype.card ι*mass (lat (embed U)))) := by
  let s := box ι
  let c := centre ι
  let w b := f b*chi (dot c (U (coord b)))
  have hw b (hb : b ∈ s) : ‖w b‖=1 := by rw [show w b=_ from rfl,norm_mul,hf b hb,chi_norm,one_mul]
  have he a : amp U w s (a-c)=amp U f s a := by
    conv => rhs;arg 4;rw [←sub_add_cancel a c]
    apply sum_congr rfl
    intro b _
    rw [dot_add,chi_add]
    dsimp [w];ring
  let t := s.image (·-c)
  apply le_trans _ (mul_le_mul_of_nonneg_left ((osc_upper U w s t hw).trans
    (mul_le_mul_of_nonneg_left (collision U) (by positivity))) (by positivity))
  rw [show t=s.image (·-c) from rfl,sum_image (fun _ _ _ _ h => sub_left_inj.mp h),mul_sum]
  apply sum_le_sum
  intro a ha
  rw [he,←mul_assoc]
  exact le_mul_of_one_le_left (sq_nonneg _) (centre_rho ha)

theorem num_bound : exp (1/4)*128*64*exp 1 ≤ exp (-2)*64^3 := by
  have hh : exp (13/4) ≤ 32 := by
    apply le_of_pow_le_pow_left₀ (n:=4) (by norm_num) (by norm_num)
    rw [←exp_nat_mul,show (4:ℕ)*(13/4:ℝ)=(13:ℕ)*(1:ℝ) by norm_num,exp_nat_mul]
    exact le_trans (pow_le_pow_left₀ (exp_pos _).le
      (show exp 1 ≤ 11/4 by linarith [exp_one_lt_d9]) _) (by norm_num)
  rw [exp_neg]
  field_simp
  rw [show exp (13/4)=exp (1/4)*exp 1*exp 2 by rw [←exp_add,←exp_add];congr 1;ring] at hh
  linarith only [hh]

theorem group_bound (U : Lin ι) (hm : mass (lat (embed U)) ≤ exp (Fintype.card ι:ℝ))
    (f : Point ι → ℂ) (hf : ∀ b ∈ box ι,‖f b‖=1) :
    (∑ a ∈ box ι,‖amp U f (box ι) a‖^2) ≤
      exp (-2)^Fintype.card ι*(64^Fintype.card ι)^3 := by
  apply (base_bound U f hf).trans
  rw [←mul_assoc,←mul_assoc,←mul_pow,←mul_pow]
  apply (mul_le_mul_of_nonneg_left hm (by positivity :
    (0:ℝ) ≤ (exp (1/4)*128*64)^Fintype.card ι)).trans
  rw [show (Fintype.card ι:ℝ)=(Fintype.card ι:ℝ)*1 by ring,exp_nat_mul,←mul_pow,
    ←pow_mul,mul_comm (Fintype.card ι),pow_mul,←mul_pow]
  exact pow_le_pow_left₀ (by positivity) num_bound _

-- Fourier orthogonality gives an upper bound for the collision probability.
theorem one_orth (d : ℤ) : (∫ x in Set.Ico (0:ℝ) 1,chi (d*x))=if d=0 then 1 else 0 := by
  split_ifs with h
  · simp [h,Measure.real,Real.volume_Ico]
  let c : ℂ := d*(2*π*Complex.I)
  have hc : c≠0 := by
    unfold c;exact mul_ne_zero (by exact_mod_cast h)
      (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr pi_pos.ne')) Complex.I_ne_zero)
  have he (x : ℝ) : chi (d*x)=Complex.exp (c*x) := by
    unfold chi c;congr 1;push_cast;ring
  simp_rw [he]
  rw [integral_Ico_eq_integral_Ioc,←intervalIntegral.integral_of_le zero_le_one,
    integral_exp_mul_complex hc]
  simp [c,Complex.exp_int_mul_two_pi_mul_I]

theorem orth (a : Point ι) :
    (∫ u in cube ι,chi (dot a u))=if a=0 then 1 else 0 := by
  simp_rw [dot,chi_sum,coord_val]
  rw [cube,volume_pi,Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod (fun i x => chi ((a i:ℝ)*x))]
  simp_rw [one_orth]
  split_ifs with h
  · simp [h]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

theorem dot_diff (a b : Point ι) (u : V ι) : dot (a-b) u=dot a u-dot b u := by
  simp [dot,sub_mul,sum_sub_distrib]
theorem chi_integrable (a : Point ι) :
    IntegrableOn (fun u => chi (dot a u)) (cube ι) volume :=
  cube_int (chi_cont.comp (show Continuous (dot a) by unfold dot;fun_prop))
theorem orth_re (a b : Point ι) :
    (∫ u in cube ι,(chi (dot (a-b) u)).re)=if a=b then 1 else 0 := by
  have he := integral_re (chi_integrable (a-b))
  simp only [orth,sub_eq_zero] at he
  split_ifs at he ⊢ <;> simpa using he

variable {Ω : Type} [Fintype Ω]
theorem full_energy (z : Ω → Point ι) (u : V ι) :
    ‖∑ w,chi (dot (z w) u)‖^2=∑ x,∑ y,(chi (dot (z x-z y) u)).re := by
  have h := Complex.mul_conj (∑ w,chi (dot (z w) u))
  rw [Complex.normSq_eq_norm_sq,map_sum,sum_mul] at h
  rw [←Complex.ofReal_re (‖_‖^2),←h,Complex.re_sum]
  apply sum_congr rfl;intro x _
  rw [mul_sum,Complex.re_sum]
  simp_rw [dot_diff,chi_sub]

open OMA.S_mo_176987
theorem project {Y : Type} [DecidableEq Y] (f : Ω → Y) (z : Ω → Point ι)
    (hz : ∀ x y,f x=f y → z x=z y) :
    (∑ w,(fibre f (f w):ℝ)) ≤ ∫ u in cube ι, ‖∑ w,chi (dot (z w) u)‖^2 := by
  let g x y u := (chi (dot (z x-z y) u)).re
  have hi x y : IntegrableOn (g x y) (cube ι) volume := (chi_integrable _).re
  simp_rw [full_energy]
  rw [integral_finsetSum _ (f:=fun x u => ∑ y,g x y u)
    (fun x _ => integrable_finsetSum _ (fun y _ => hi x y))]
  apply sum_le_sum
  intro x _
  rw [integral_finsetSum _ (f:=g x) (fun y _ => hi x y)]
  simp only [g,orth_re,fibre,card_filter,Nat.cast_sum]
  apply sum_le_sum
  intro y _
  split_ifs with h h' <;> norm_num
  exact (h' (hz x y h.symm)).elim

def piece (t : ℝ) := (‖1+chi t‖/2)^2
theorem piece_ct : Continuous piece := ((continuous_const.add chi_cont).norm.div_const _).pow _
theorem piece_nn (t : ℝ) : 0 ≤ piece t := sq_nonneg _
theorem piece_le (t : ℝ) : piece t ≤ 1 := by
  apply pow_le_one₀ (by positivity)
  apply (div_le_one (by norm_num : (0:ℝ)<2)).mpr
  exact (norm_add_le _ _).trans (by simp;norm_num)

abbrev bn (b : Bool) : ℝ := (bit b:ℝ)
variable [DecidableEq ι]
theorem factor (t : ι → ℝ) :
    ‖∑ a : ι → Bool,chi (∑ i,bn (a i)*t i)‖^2=
      (2^Fintype.card ι:ℝ)^2 * ∏ i,piece (t i) := by
  simp_rw [chi_sum]
  rw [←Fintype.prod_sum (κ:=fun _ : ι => Bool) (fun i b => chi (bn b*t i)),norm_prod]
  simp only [Fintype.sum_bool,bn,bit,ite_true,Bool.false_eq_true,ite_false,
    Int.cast_one,Int.cast_zero,one_mul,zero_mul,chi_zero]
  simp only [piece,prod_pow,prod_div_distrib,prod_const,card_univ,add_comm (1:ℂ)]
  field_simp

def code {k : ℕ} (a : Fin k → Bool) : ℤ := ∑ i,2^i.val*bit (a i)
theorem code_eq {k : ℕ} (a : Fin (k+1) → Bool) :
    code a=bit (a 0)+2*code (fun i : Fin k => a i.succ) := by
  unfold code
  rw [Fin.sum_univ_succ]
  simp [pow_succ',mul_sum,mul_assoc]
theorem code_range {k : ℕ} (a : Fin k → Bool) : 0 ≤ code a ∧ code a < 2^k := by
  induction k with
  | zero => simp [code]
  | succ k ih =>
    rw [code_eq,pow_succ]
    have := ih (fun i => a i.succ)
    unfold bit at *
    split <;> omega
theorem code_inj {k : ℕ} : Function.Injective (code (k:=k)) := by
  induction k with
  | zero => intro x y _;funext i;exact Fin.elim0 i
  | succ k ih =>
    intro x y h
    rw [code_eq,code_eq] at h
    have e : x 0=y 0 := by
      unfold bit at h
      split_ifs at h <;> first | omega | simp_all
    rw [e] at h
    have he : (fun i : Fin k => x i.succ)=(fun i => y i.succ) := ih (by omega)
    funext i
    cases i using Fin.cases with
    | zero => exact e
    | succ i => exact congrFun he i

abbrev Ix (ι : Type) := ι × Fin 6
abbrev Wd (ι : Type) := Ix ι → Bool
def encode (a : Wd ι) (j : ι) := code (fun i => a (j,i))
omit [Fintype ι] [DecidableEq ι] in
theorem encode_val (a : Wd ι) (j : ι) :
    coord (encode a) j=∑ i : Fin 6,(2:ℝ)^i.val*bn (a (j,i)) := by
  simp [encode,code,coord_val,bn]
omit [Fintype ι] [DecidableEq ι] in
theorem encode_inj : Function.Injective (encode (ι:=ι)) := by
  intro x y h
  funext ⟨j,i⟩
  exact congrFun (code_inj (show code (fun u => x (j,u))=code (fun u => y (j,u)) from congrFun h j)) i
theorem wd_card : Fintype.card (Wd ι)=64^Fintype.card ι := by
  simp [Wd,Ix,mul_comm (Fintype.card ι),pow_mul]
theorem cover : univ.image encode=box ι := by
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    exact (mem_box _).mpr fun i => code_range (fun j => a (i,j))
  rw [card_image_of_injective _ encode_inj,card_univ,wd_card,box_card]

theorem block_bound (U : Lin ι) (hm : mass (lat (embed U)) ≤ exp (Fintype.card ι:ℝ))
    (t : Wd ι → Ix ι → ℝ) (q : Wd ι → ℝ)
    (ht : ∀ a b : Wd ι, (∑ i,bn (a i)*t b i)=q a+dot (encode b) (U (coord (encode a)))) :
    (∑ b : Wd ι,∏ i,piece (t b i)) ≤ exp (-2)^Fintype.card ι*Fintype.card (Wd ι) := by
  let f : Point ι → ℂ := fun a => chi (q (Function.invFun encode a))
  have hf : ∀ b ∈ box ι,‖f b‖=1 := fun _ _ => chi_norm _
  have he (b : Wd ι) : amp U f (box ι) (encode b)=∑ a : Wd ι,chi (∑ i,bn (a i)*t b i) := by
    rw [amp,←cover,sum_image encode_inj.injOn]
    apply sum_congr rfl
    intro a _
    rw [ht,chi_add]
    dsimp [f]
    rw [Function.leftInverse_invFun encode_inj a]
  have hh := group_bound U hm f hf
  conv_lhs at hh => rw [←cover,sum_image encode_inj.injOn]
  simp_rw [cover,he,factor,←mul_sum] at hh
  rw [wd_card,Nat.cast_pow,Nat.cast_ofNat]
  have hN : (2:ℝ)^Fintype.card (Ix ι)=64^Fintype.card ι := by
    simpa only [Wd,Fintype.card_fun,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat] using
      congrArg (fun n : ℕ => (n:ℝ)) (wd_card (ι:=ι))
  rw [hN] at hh
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < ((64:ℝ)^Fintype.card ι)^2)).mp
  exact hh.trans_eq (by ring)

variable {κ : Type} [Fintype κ] [DecidableEq κ]
def patch (p : ι → κ) (v : κ → Bool) (a : ι → Bool) (k : κ) :=
  if h : ∃ i,p i=k then a h.choose else v k
omit [DecidableEq ι] [Fintype κ] in
theorem patch_hit {p : ι → κ} (hp : Function.Injective p) (v : κ → Bool) (a : ι → Bool) (i : ι) :
    patch p v a (p i)=a i := by
  have h : ∃ j,p j=p i := ⟨i,rfl⟩
  rw [patch,dite_eq_left h,hp h.choose_spec]

theorem patch_sum {p : ι → κ} (hp : Function.Injective p) (f : (κ → Bool) → ℝ) :
    (∑ v,∑ a,f (patch p v a))=Fintype.card (ι → Bool)*∑ v,f v := by
  let g (x : (κ → Bool) × (ι → Bool)) := (patch p x.1 x.2,x.1 ∘ p)
  have he : Function.Involutive g := by
    rintro ⟨v,a⟩
    apply Prod.ext
    · change patch p (patch p v a) (v ∘ p)=v
      ext k;unfold patch
      split_ifs with h
      · simp [h.choose_spec]
      rfl
    · funext i;exact patch_hit hp v a i
  have hh := Equiv.sum_comp (Equiv.ofBijective g he.bijective) (fun z => f z.1)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at hh
  simpa only [Equiv.ofBijective_apply,g,sum_const,card_univ,nsmul_eq_mul,←mul_sum] using hh

def lin (w : κ → ℝ) (v : κ → Bool) := ∑ k,w k*bn (v k)
omit [DecidableEq ι] in
theorem patch_diff {p : ι → κ} (hp : Function.Injective p)
    (w : κ → ℝ) (v : κ → Bool) (a : ι → Bool) :
    lin w (patch p v a)-lin w v=∑ i,w (p i)*(bn (a i)-bn (v (p i))) := by
  rw [lin,lin,←sum_sub_distrib]
  rw [←sum_subset (subset_univ (univ.image p)) (by
    intro k _ hk
    have hn : ¬∃ i,p i=k := by simpa using hk
    rw [patch,dite_eq_right hn,sub_self]),sum_image hp.injOn]
  simp_rw [patch_hit hp,mul_sub]

omit [DecidableEq ι] in
theorem patch_lin {p : ι → κ} (hp : Function.Injective p)
    (w : κ → ℝ) (v : κ → Bool) (a : ι → Bool) :
    lin w (patch p v a)=lin w (patch p v (fun _ => false))+∑ i,w (p i)*bn (a i) := by
  have h := patch_diff hp w v a
  have hh := patch_diff hp w v (fun _ => false)
  simp only [mul_sub,sum_sub_distrib,bn,bit,Bool.false_eq_true,ite_false,Int.cast_zero,mul_zero,sum_const_zero] at *
  linarith

variable {r : ℕ}
theorem contract (p : Fin r → ι → κ) (hp : ∀ i,Function.Injective (p i))
    (P : Fin r → (κ → Bool) → ℝ) (hn : ∀ i v,0 ≤ P i v)
    {b : ℝ} (hb : 0 ≤ b)
    (ha : ∀ i v,(∑ a,P i (patch (p i) v a)) ≤ b*Fintype.card (ι → Bool))
    (he : ∀ i j,i < j → ∀ v a,P j (patch (p i) v a)=P j v)
    (s : Finset (Fin r)) :
    (∑ v,∏ i ∈ s,P i v) ≤ b^s.card*Fintype.card (κ → Bool) := by
  induction s using Finset.strongInductionOn
  case _ s ih =>
    rcases s.eq_empty_or_nonempty with h|h
    · simp [h]
    let i := s.min' h
    have hi := s.min'_mem h
    have ht := ih (s.erase i) (erase_ssubset hi)
    rw [←card_erase_add_one hi,pow_succ',mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left ht hb)
    have hq : (0:ℝ) < Fintype.card (ι → Bool) := by positivity
    apply (mul_le_mul_iff_right₀ hq).mp
    rw [←patch_sum (hp i) (fun v => ∏ k ∈ s,P k v),mul_sum,mul_sum]
    apply sum_le_sum
    intro v _
    let q := ∏ j ∈ s.erase i,P j v
    have hu (a) : (∏ k ∈ s,P k (patch (p i) v a))=P i (patch (p i) v a)*q := by
      rw [←mul_prod_erase _ _ hi]
      congr 1
      apply prod_congr rfl
      intro j hj
      obtain ⟨hji,hj⟩ := mem_erase.mp hj
      exact he _ _ (lt_of_le_of_ne (s.min'_le _ hj) (Ne.symm hji)) _ _
    simp_rw [hu,←sum_mul]
    exact (mul_le_mul_of_nonneg_right (ha i v)
      (show 0 ≤ q from prod_nonneg fun j _ => hn j v)).trans_eq (by unfold q;ring)

variable {m : ℕ} [NeZero m]
abbrev Digit (m : ℕ) := Ix (Fin m)
def cross (y : Vec m) (a b : Digit m) : ℝ :=
  (if a.1≤b.1 then y (b.1-a.1) else -y (b.1-a.1))*2^a.2.val*2^b.2.val

omit [NeZero m] in
theorem cross_eq (y : Vec m) (a b : Wd (Fin m)) :
    (∑ i,bn (a i)*∑ j,cross y i j*bn (b j))=dot (encode b) (T y (coord (encode a))) := by
  simp_rw [mul_sum]
  rw [sum_comm,Fintype.sum_prod_type,dot]
  apply sum_congr rfl
  intro k _
  rw [encode_val,sum_mul]
  apply sum_congr rfl
  intro l _
  rw [T_val,Fintype.sum_prod_type,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [encode_val,mul_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  dsimp [cross]
  ring

omit [NeZero m] in
theorem once (y : Vec m) (hm : mass (lat (embed (T y))) ≤ exp (m:ℝ))
    (w : Digit m → κ → ℝ) {p : Digit m → κ} (hp : Function.Injective p)
    (hw : ∀ i j,w i (p j)=cross y i j) (v : κ → Bool) :
    (∑ b,∏ i,piece (lin (w i) (patch p v b))) ≤ exp (-2)^m*Fintype.card (Wd (Fin m)) := by
  let q (a : Wd (Fin m)) := ∑ i : Digit m,bn (a i)*lin (w i) (patch p v (fun _ => false))
  have hm' : mass (lat (embed (T y))) ≤ exp (Fintype.card (Fin m):ℝ) := by simpa using hm
  have he (a b : Wd (Fin m)) : (∑ i,bn (a i)*lin (w i) (patch p v b))=
      q a+dot (encode b) (T y (coord (encode a))) := by
    simp_rw [patch_lin hp _ v b,hw,mul_add,sum_add_distrib,cross_eq]
    rfl
  simpa only [Fintype.card_fin] using block_bound (T y) hm'
    (fun b i => lin (w i) (patch p v b)) q he

def contraction (w : κ → κ → ℝ) :=
  (∑ v : κ → Bool,∏ j,piece (lin (w j) v))/(Fintype.card (κ → Bool):ℝ)
theorem contraction_le (w : κ → κ → ℝ) : contraction w ≤ 1 := by
  apply (div_le_one (by positivity : (0:ℝ) < Fintype.card (κ → Bool))).mpr
  have h (v : κ → Bool) : (∏ j,piece (lin (w j) v)) ≤ 1 :=
    prod_le_one₀ (fun _ _ => piece_nn _) (fun _ _ => piece_le _)
  simpa using sum_le_sum (s:=univ) (fun v _ => h v)

omit [NeZero m] in
theorem many (y : Vec m) (hm : mass (lat (embed (T y))) ≤ exp (m:ℝ))
    (w : κ → κ → ℝ) (X V : Fin r → Digit m → κ)
    (hx : Function.Injective (fun z : Fin r × Digit m => X z.1 z.2))
    (hv : ∀ i,Function.Injective (V i))
    (hw : ∀ g i j,w (X g i) (V g j)=cross y i j)
    (hz : ∀ g h,g < h → ∀ i j,w (X h i) (V g j)=0) :
    contraction w ≤ (exp (-2)^m)^r := by
  let P (g : Fin r) (v : κ → Bool) := ∏ i,piece (lin (w (X g i)) v)
  have hn g v : 0 ≤ P g v := prod_nonneg fun _ _ => piece_nn _
  have he (g h : Fin r) (gh : g < h) (v : κ → Bool) (a : Wd (Fin m)) :
      P h (patch (V g) v a)=P h v := by
    apply prod_congr rfl
    intro i _
    have hh := patch_diff (hv g) (w (X h i)) v a
    simp only [hz g h gh,zero_mul,sum_const_zero,sub_eq_zero] at hh
    rw [hh]
  have hu := contract V hv P hn (by positivity : 0 ≤ exp (-2)^m)
    (fun i v => once y hm (fun j => w (X i j)) (hv i) (hw i) v) he univ
  rw [card_univ,Fintype.card_fin] at hu
  apply (div_le_iff₀ (by positivity : (0:ℝ)<Fintype.card (κ → Bool))).mpr
  apply le_trans _ hu
  apply sum_le_sum
  intro v _
  have hh := prod_le_prod_of_subset_of_le_one₀ (f:=fun j => piece (lin (w j) v))
    (subset_univ (univ.image (fun z : Fin r × Digit m => X z.1 z.2)))
    (fun _ _ => piece_nn _) (fun _ _ _ => piece_le _)
  rw [prod_image hx.injOn,Fintype.prod_prod_type] at hh
  exact hh

-- Select disjoint blocks with a triangular pattern of dependence.
abbrev Tag := Fin 11 × Bool
abbrev Slot (m : ℕ) := Fin m × Tag
def idx (p : Slot m) := 2*m*p.2.1.val+(if p.2.2 then m else 0)+p.1.val
def coeff (u : Tag) : ℤ := if u.2 then 2^u.1.val else -(2^u.1.val)
omit [NeZero m] in
theorem idx_window (p : Slot m) :
    2*m*p.2.1.val ≤ idx p ∧ idx p < 2*m*(p.2.1.val+1) := by
  rw [idx,mul_add,mul_one]
  split <;> omega
omit [NeZero m] in
theorem idx_lt (p : Slot m) : idx p < 22*m := by
  apply (idx_window p).2.trans_le
  rw [show 22*m=2*m*11 by ring]
  exact Nat.mul_le_mul_left _ p.2.1.isLt
theorem window_eq {a b c k : ℕ}
    (ha : k*a ≤ c ∧ c < k*(a+1)) (hb : k*b ≤ c ∧ c < k*(b+1)) : a=b := by
  rcases lt_trichotomy a b with h|h|h
  · exact (not_lt_of_ge ((Nat.mul_le_mul_left k h).trans hb.1) ha.2).elim
  · exact h
  exact (not_lt_of_ge ((Nat.mul_le_mul_left k h).trans ha.1) hb.2).elim
omit [NeZero m] in
theorem idx_inj : Function.Injective (idx (m:=m)) := by
  rintro ⟨i,d,f⟩ ⟨j,g,h⟩ he
  have hd : d=g := Fin.ext (window_eq (idx_window (i,d,f))
    (show 2*m*g.val ≤ idx (i,d,f) ∧ idx (i,d,f) < 2*m*(g.val+1) by rw [he];exact idx_window (j,g,h)))
  subst g
  cases f <;> cases h <;> simp [idx] at he ⊢ <;> omega

variable {n : ℕ}
theorem shift_eq (hn : 0 < n) {d : ℕ} (hd : d < n) (j k : Fin n) :
    shiftIdx n hn d k=j ↔ k.val=j.val+d ∨ k.val+n=j.val+d := by
  rw [Fin.ext_iff,shiftIdx,Fin.val_mk,Nat.mod_eq_of_lt hd]
  by_cases h : d ≤ k.val
  · rw [show k.val+n-d=k.val-d+n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    omega
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

def origin (m : ℕ) (g : Fin r) := 24*m*g.val
omit [NeZero m] in
theorem orig_lt (h : 24*m*r ≤ n) (g : Fin r) : origin m g+24*m ≤ n := by
  have hh := Nat.mul_le_mul_left (24*m) g.isLt
  rw [Nat.mul_succ] at hh
  exact hh.trans h

def xo (i : Digit m) := 2*m*(5-i.2.val)+i.1.val
def vo (i : Digit m) := 2*m*(5+i.2.val)+m+i.1.val
omit [NeZero m] in
theorem xo_lt (i : Digit m) : xo i < 11*m := by
  have h := Nat.mul_le_mul_left (2*m) (show 5-i.2.val ≤ 5 by omega)
  unfold xo;omega
omit [NeZero m] in
theorem vo_lt (i : Digit m) : 11*m ≤ vo i ∧ vo i < 22*m := by
  have h := Nat.mul_le_mul_left (2*m) (show 5+i.2.val ≤ 10 by omega)
  have h' := Nat.mul_le_mul_left (2*m) (show 5 ≤ 5+i.2.val by omega)
  unfold vo;omega

omit [NeZero m] in
theorem xo_inj : Function.Injective (xo (m:=m)) := by
  have he (i : Digit m) : 2*m*(5-i.2.val) ≤ xo (m:=m) i ∧ xo i < 2*m*((5-i.2.val)+1) := by
    rw [xo,mul_add,mul_one];omega
  rintro ⟨j,i⟩ ⟨k,l⟩ h
  have hh := he (j,i);rw [h] at hh
  have := window_eq hh (he (k,l))
  simp [xo] at h
  simp at this ⊢
  have hil : i=l := by omega
  subst l;omega

omit [NeZero m] in
theorem vo_inj : Function.Injective (vo (m:=m)) := by
  have he (i : Digit m) : 2*m*(5+i.2.val) ≤ vo i ∧ vo i < 2*m*((5+i.2.val)+1) := by
    rw [show 2*m*(5+i.2.val+1)=2*m*(5+i.2.val)+2*m by ring,vo];omega
  rintro ⟨j,i⟩ ⟨k,l⟩ h
  have hh := he (j,i);rw [h] at hh
  have := window_eq hh (he (k,l))
  simp [vo] at h
  simp at this ⊢
  have hil : i=l := Fin.ext this
  subst l;omega

section
variable (fit : 24*m*r ≤ n)
def X (fit : 24*m*r ≤ n) (g : Fin r) (i : Digit m) : Fin n :=
  ⟨origin m g+xo i,by have := orig_lt fit g;have := xo_lt i;omega⟩
def Vp (fit : 24*m*r ≤ n) (g : Fin r) (i : Digit m) : Fin n :=
  ⟨origin m g+vo i,by have := orig_lt fit g;have := vo_lt i;omega⟩

omit [NeZero m] in
theorem X_inj : Function.Injective (fun z : Fin r × Digit m => X fit z.1 z.2) := by
  have he (g : Fin r) (i : Digit m) : 24*m*g.val ≤ (X fit g i).val ∧ (X fit g i).val < 24*m*(g.val+1) := by
    rw [Nat.mul_succ];simp only [X,origin];have := xo_lt i;omega
  rintro ⟨g,i⟩ ⟨h,j⟩ hh
  change X fit g i=X fit h j at hh
  have hv := he g i;rw [hh] at hv
  have hgh : g=h := Fin.ext (window_eq hv (he h j))
  subst h
  have hij := xo_inj (Nat.add_left_cancel (congrArg Fin.val hh))
  rw [hij]
omit [NeZero m] in
theorem Vp_inj (g : Fin r) : Function.Injective (Vp fit g) := by
  intro i j h
  exact vo_inj (Nat.add_left_cancel (congrArg Fin.val h))
end

def slot (i j : Digit m) : Slot m :=
  (j.1-i.1,⟨i.2.val+j.2.val,by omega⟩,decide (i.1≤j.1))

omit [NeZero m] in
theorem offset (i j : Digit m) : vo j=xo i+idx (slot i j) := by
  have hh : 2*m*(5+j.2.val)=2*m*(5-i.2.val)+2*m*(i.2.val+j.2.val) := by
    rw [←mul_add];congr 1;omega
  rw [vo,xo,idx,hh]
  simp only [slot,Fin.val_sub,decide_eq_true_eq,Fin.le_def]
  split
  · rw [show m-i.1.val+j.1.val=j.1.val-i.1.val+m by omega,
      Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    omega
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

def w (hn : 0 < n) (y : Vec m) (j k : Fin n) :=
  ∑ a : Slot m,if shiftIdx n hn (idx a) k=j then (coeff a.2:ℝ)*y a.1 else 0

omit [NeZero m] in
theorem w_ct (hn : 0 < n) (j k : Fin n) : Continuous (fun y : Vec m => w hn y j k) := by
  unfold w
  apply continuous_finsetSum
  intro a _
  by_cases h : shiftIdx n hn (idx a) k=j <;> simp [h] <;> fun_prop

variable (fit : 24*m*r ≤ n)
omit [NeZero m] in
theorem w_same (hn : 0 < n) (y : Vec m) (g : Fin r) (i j : Digit m) :
    w hn y (X fit g i) (Vp fit g j)=cross y i j := by
  have hh := orig_lt fit g
  have hd (p : Slot m) : idx p < n := by have := idx_lt p;omega
  have hv : (Vp fit g j).val=(X fit g i).val+idx (slot i j) := by
    simp only [Vp,X,offset i j,add_assoc]
  rw [w,sum_eq_single (slot i j)]
  · rw [ite_eq_left ((shift_eq hn (hd _) _ _).mpr (.inl hv))]
    simp only [slot,coeff,decide_eq_true_eq,cross]
    split <;> push_cast <;> rw [pow_add] <;> ring
  · intro p _ hne
    apply ite_eq_right
    intro h
    rw [shift_eq hn (hd _)] at h
    have := hd p
    exact hne (idx_inj (by omega))
  simp

omit [NeZero m] in
theorem w_later (hn : 0 < n) (y : Vec m) (g h : Fin r) (gh : g < h) (i j : Digit m) :
    w hn y (X fit h i) (Vp fit g j)=0 := by
  have hh := orig_lt fit h
  have hv : origin m g+24*m ≤ origin m h := by
    rw [origin,origin,←Nat.mul_succ]
    exact Nat.mul_le_mul_left _ gh
  apply sum_eq_zero
  intro p _
  apply ite_eq_right
  have hp := idx_lt p
  have hj := vo_lt j
  have hi := xo_lt i
  rw [shift_eq hn (by omega)]
  simp only [Vp,X]
  omega

include fit in
omit [NeZero m] in
theorem good (hn : 0 < n) (y : Vec m) (hm : mass (lat (embed (T y))) ≤ exp (m:ℝ)) :
    contraction (w hn y) ≤ (exp (-2)^m)^r := by
  exact many y hm _ (X fit) (Vp fit) (X_inj fit) (Vp_inj fit) (w_same fit hn y) (w_later fit hn y)

omit [NeZero m] in
theorem contraction_ct (hn : 0 < n) :
    Continuous (fun y : Vec m => contraction (w hn y)) := by
  unfold contraction lin
  apply Continuous.div_const
  apply continuous_finsetSum;intro v _
  apply continuous_finsetProd;intro j _
  apply piece_ct.comp
  apply continuous_finsetSum;intro k _
  exact (w_ct _ _ _).mul continuous_const

include fit in
theorem averaged (hn : 0 < n) (k : ℕ) (hk : m=2^k) {l : ℕ} (e : m=l+l) :
    (∫ y in cube (Fin m), contraction (w hn y)) ≤ (exp (-2)^m)^r + (exp 18/√m)^m := by
  exact (cyclo k hk).exceptional e (contraction_ct hn) (fun _ => contraction_le _)
    (by positivity) (good fit hn)

abbrev Bit (n : ℕ) := Fin n → Bool
def proj (m : ℕ) [NeZero m] (hn : 0 < n) (v x : Bit n) : ZV m := fun j =>
  ∑ d : Tag,coeff d * ∑ k,bit (x (shiftIdx n hn (idx (j,d)) k))*bit (v k)
theorem proj_eq (hn : 0 < n) {s : ℕ} (hs : 22*m ≤ s) (v x z : Bit n)
    (h : circ n s hn (bit ∘ x) (bit ∘ v)=circ n s hn (bit ∘ z) (bit ∘ v)) :
    proj m hn v x=proj m hn v z := by
  funext j
  apply sum_congr rfl
  intro d _
  exact congrArg (coeff d*·) (congrFun h ⟨idx (j,d),(idx_lt _).trans_le hs⟩)

theorem proj_dot (hn : 0 < n) (y : Vec m) (v x : Bit n) :
    dot (proj m hn v x) y=∑ j,bn (x j)*lin (w hn y j) v := by
  have he : dot (proj m hn v x) y=
      ∑ a : Slot m,∑ k,(coeff a.2:ℝ)*y a.1*bn (x (shiftIdx n hn (idx a) k))*bn (v k) := by
    rw [dot,Fintype.sum_prod_type]
    apply sum_congr rfl
    intro j _
    rw [coord_val,proj,Int.cast_sum,sum_mul]
    apply sum_congr rfl
    intro d _
    rw [Int.cast_mul,Int.cast_sum,mul_sum,sum_mul]
    apply sum_congr rfl
    intro k _
    rw [Int.cast_mul]
    dsimp [bn];ring
  rw [he,sum_comm]
  conv_rhs =>
    simp only [lin,mul_sum]
    rw [sum_comm]
  apply sum_congr rfl
  intro k _
  conv_rhs =>
    simp only [w,sum_mul,mul_sum]
    rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_eq_single (shiftIdx n hn (idx a) k)]
  · rw [ite_eq_left rfl];ring
  · intro b _ hb;rw [ite_eq_right (Ne.symm hb),zero_mul,mul_zero]
  · simp

theorem proj_energy (hn : 0 < n) (y : Vec m) (v : Bit n) :
    ‖∑ x,chi (dot (proj m hn v x) y)‖^2=
      ((2:ℝ)^n)^2 * ∏ i,piece (lin (w hn y i) v) := by
  simp_rw [proj_dot]
  simpa only [Fintype.card_fin] using factor (fun i => lin (w hn y i) v)

theorem proj_integrable (hn : 0 < n) (v : Bit n) :
    IntegrableOn (fun y : Vec m => ‖∑ x,chi (dot (proj m hn v x) y)‖^2) (cube (Fin m)) volume := by
  apply cube_int
  apply Continuous.pow
  apply Continuous.norm
  apply continuous_finsetSum;intro i _
  apply chi_cont.comp
  unfold dot
  fun_prop

include fit in
theorem pair_bound (hn : 0 < n) (k : ℕ) (hk : m=2^k) {l : ℕ} (e : m=l+l)
    {Y : Type} [DecidableEq Y] (f : Bit n → Bit n → Y)
    (hf : ∀ v x z,f v x=f v z → proj m hn v x=proj m hn v z) :
    (∑ v,∑ x,(fibre (f v) (f v x):ℝ)) ≤
      (2:ℝ)^(3*n)*((exp (-2)^m)^r+(exp 18/√m)^m) := by
  have he (y : Vec m) :
      (∑ v, ‖∑ x,chi (dot (proj m hn v x) y)‖^2)=(2:ℝ)^(3*n)*contraction (w hn y) := by
    simp_rw [proj_energy,←mul_sum]
    rw [contraction,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat,
      mul_comm 3,pow_mul]
    field_simp
  apply (sum_le_sum (s:=univ) (fun v _ => project (f v) (proj m hn v) (hf v))).trans
  rw [←integral_finsetSum _ (f:=fun v y => ‖∑ x,chi (dot (proj m hn v x) y)‖^2)
    (fun v _ => proj_integrable hn v)]
  simp_rw [he]
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (averaged fit hn k hk e) (by positivity)

end Osc
end
