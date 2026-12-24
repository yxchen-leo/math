module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.InformationTheory.CirculantEntropy.Packing

-- Adapted and reorganized for Lean 4.35.0. See NOTICE for attribution.

@[expose] public section

noncomputable section
namespace Negacyclic
open Pack SmallMass Real Finset MeasureTheory
open scoped Classical BigOperators ComplexConjugate
variable {m l : ℕ} [NeZero m]
abbrev Vec (m : ℕ) := V (Fin m)
abbrev ZV (m : ℕ) := Point (Fin m)
def T (a : Vec m) : Lin (Fin m) where
  toFun x j := ∑ k,(if k≤j then a (j-k) else -a (j-k))*x k
  map_add' x y := by ext;simp [mul_add,sum_add_distrib]
  map_smul' b x := by ext;simp [mul_sum,mul_left_comm]

omit [NeZero m] in
theorem T_val (a x : Vec m) (j : Fin m) :
    T a x j=∑ k,(if k≤j then a (j-k) else -a (j-k))*x k := rfl
omit [NeZero m] in
theorem T_sub (a b : Vec m) : T (a-b)=T a-T b := by
  apply LinearMap.ext;intro x; funext i
  simp only [T_val,LinearMap.sub_apply,Pi.sub_apply,←sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  split <;> ring

def ev (z : ℂ) (x : Vec m) := ∑ i,(x i:ℂ)*z^i.val

theorem ev_mul {z : ℂ} (hz : z^m= -1) (a x : Vec m) :
    ev z (T a x)=ev z a*ev z x := by
  rw [show ev z a*ev z x=∑ k,(x k:ℂ)*z^k.val*ev z a by rw [mul_comm];simp only [ev,sum_mul]]
  simp only [ev,T_val,Complex.ofReal_sum,Complex.ofReal_mul,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [←Equiv.sum_comp (Equiv.addRight k),mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [Equiv.coe_addRight,add_sub_cancel_right]
  by_cases h : i.val+k.val < m
  · have he := Fin.val_add_eq_of_add_lt h
    rw [ite_eq_left (show k ≤ i+k by rw [Fin.le_def,he];omega),he,pow_add]
    ring
  have he : (i+k).val+m=i.val+k.val := by rw [Fin.val_add_eq_ite,ite_eq_left (by omega)];omega
  rw [ite_eq_right (show ¬k ≤ i+k by rw [Fin.le_def];omega),Complex.ofReal_neg]
  have hh : z^i.val*z^k.val= -(z^(i+k).val) := by
    rw [←pow_add,←he,pow_add,hz,mul_neg_one]
  linear_combination - (a i:ℂ)*(x k:ℂ) * hh

theorem half_neg {A : Type} [CommRing A] [IsDomain A] {z : A}
    (h : IsPrimitiveRoot z (2*m)) : z^m= -1 := by
  have hm := NeZero.pos m
  have he : (z^m)^2=1 := by rw [←pow_mul,mul_comm];exact h.pow_eq_one
  exact (sq_eq_one_iff.mp he).resolve_left (h.pow_ne_one_of_pos_of_lt hm.ne' (by omega))

def base (m : ℕ) := Complex.exp (2*(π:ℂ)*Complex.I/↑(2*m))
def root (m k : ℕ) := base m^(2*k+1)
theorem prim : IsPrimitiveRoot (base m) (2*m) := Complex.isPrimitiveRoot_exp _ (by have := NeZero.pos m;omega)
theorem root_pow (k : ℕ) : root m k ^ m= -1 := by
  rw [root,←pow_mul,mul_comm,pow_mul,half_neg prim,pow_add,pow_mul,neg_one_sq,one_pow,one_mul,pow_one]
theorem root_norm (k : ℕ) : ‖root m k‖=1 := by
  rw [root,norm_pow,prim.norm'_eq_one (by have := NeZero.pos m;omega),one_pow]
theorem root_nz (k : ℕ) : root m k≠0 :=
  pow_ne_zero _ (prim.ne_zero (by have := NeZero.pos m;omega))
theorem root_flip {k : ℕ} (hk : k < m) : root m (m-1-k)=conj (root m k) := by
  rw [←Complex.inv_eq_conj (root_norm _),]
  apply eq_inv_of_mul_eq_one_left
  rw [root,root,←pow_add,
    show 2*(m-1-k)+1+(2*k+1)=2*m by omega]
  exact prim.pow_eq_one

theorem root_sum {d : ℕ} (hd : d≠0) (hm : d < m) :
    ∑ k ∈ range m,root m k^d=0 := by
  have he : (base m^(2*d))^m=1 := by
    rw [←pow_mul,show 2*d*m=2*m*d by ring,pow_mul,prim.pow_eq_one,one_pow]
  have hz := geom_sum_mul (base m^(2*d)) m
  rw [he,sub_self] at hz
  have hh := (mul_eq_zero.mp hz).resolve_right
    (sub_ne_zero.mpr (prim.pow_ne_one_of_pos_of_lt (by omega) (by omega)))
  rw [←zero_mul (base m^d),←hh,sum_mul]
  apply sum_congr rfl
  intro k _
  rw [root,←pow_mul,←pow_mul,←pow_add]
  congr 1;ring

variable (e : m=l+l)
include e in
theorem half_sum {d : ℕ} (hd : d≠0) (hm : d < m) :
    ∑ k : Fin l,(root m k.val^d).re=0 := by
  have hu : ∑ k ∈ range m,(root m k^d).re=0 := by rw [←Complex.re_sum,root_sum hd hm,Complex.zero_re]
  have hh : ∑ k ∈ range l,(root m (l+k)^d).re=∑ k ∈ range l,(root m k^d).re := by
    rw [←sum_range_reflect (fun k => (root m (l+k)^d).re)]
    apply sum_congr rfl
    intro k hk
    have hk' := mem_range.mp hk
    rw [show l+(l-1-k)=m-1-k by omega,root_flip (by omega),←map_pow,Complex.conj_re]
  rw [show range m=range (l+l) by rw [e],sum_range_add,hh] at hu
  rw [Fin.sum_univ_eq_sum_range (fun k => (root m k^d).re)]
  linarith

def col (l m i j : ℕ) := ∑ k : Fin l,
  ((root m k.val^i).re*(root m k.val^j).re+(root m k.val^i).im*(root m k.val^j).im)
include e in
theorem col_zero {i j : ℕ} (hi : i < m) (hj : j < i) : col l m i j=0 := by
  rw [←half_sum e (d:=i-j) (by omega) (by omega)]
  apply sum_congr rfl
  intro k _
  rw [pow_sub₀ _ (root_nz _) hj.le,←inv_pow,Complex.inv_eq_conj (root_norm _),
    ←map_pow,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

include e in
theorem col_eq (i j : Fin m) : col l m i.val j.val=if i=j then (l:ℝ) else 0 := by
  split_ifs with h
  · subst j
    unfold col
    simp_rw [←Complex.normSq_apply,Complex.normSq_eq_norm_sq,norm_pow,root_norm,one_pow]
    simp
  · rcases lt_or_gt_of_ne h with h|h
    · rw [show col l m i.val j.val=col l m j.val i.val by
        apply sum_congr rfl;intros;ring]
      exact col_zero e j.isLt h
    exact col_zero e i.isLt h

open Matrix
def pos : D (Fin l) ≃ Fin m := finSumFinEquiv.trans (finCongr e.symm)
def rr (k : Fin l) := pos e (.inl k)
def ii (k : Fin l) := pos e (.inr k)
def mat : Matrix (Fin m) (Fin m) ℝ := Matrix.of (fun i j =>
  Sum.elim (fun k => (root m k.val^j.val).re/√l)
    (fun k => (root m k.val^j.val).im/√l) ((pos e).symm i))

omit [NeZero m] in
theorem mat_re (k : Fin l) (j : Fin m) : mat e (rr e k) j=(root m k.val^j.val).re/√l := by
  simp [mat,rr]
omit [NeZero m] in
theorem mat_im (k : Fin l) (j : Fin m) : mat e (ii e k) j=(root m k.val^j.val).im/√l := by
  simp [mat,ii]
include e in
theorem lpos : 0 < l := by have := NeZero.pos m;omega
theorem ortho : (mat e)ᵀ*mat e=1 := by
  ext i j
  rw [Matrix.mul_apply,←Equiv.sum_comp (pos e),Fintype.sum_sum_type]
  change (∑ k, mat e (rr e k) i*mat e (rr e k) j)+(∑ k,mat e (ii e k) i*mat e (ii e k) j)=_
  simp_rw [mat_re,mat_im,div_mul_div_comm,Real.mul_self_sqrt (Nat.cast_nonneg _),←sum_div]
  rw [←add_div,←sum_add_distrib]
  change col l m i.val j.val/(l:ℝ)=_
  rw [col_eq e,Matrix.one_apply]
  split
  · exact div_self (by have := lpos e;positivity)
  · exact zero_div _

def F := Matrix.toLin' (mat e)
theorem F_det : |LinearMap.det (F e)|=1 := by
  rw [F,LinearMap.det_toLin']
  have h := congrArg Matrix.det (ortho e)
  rw [Matrix.det_mul,Matrix.det_transpose,Matrix.det_one,←sq,sq_eq_one_iff] at h
  rcases h with h|h <;> simp [h]

theorem F_sqn (x : Vec m) : sqn (F e x)=sqn x := by
  have he (a : Vec m) : sqn a=a ⬝ᵥ a := by simp [sqn,dotProduct,sq]
  rw [he,he,F,Matrix.toLin'_apply,Matrix.dotProduct_mulVec,←Matrix.mulVec_transpose,
    Matrix.mulVec_mulVec,ortho,Matrix.one_mulVec]

omit [NeZero m] in
theorem F_re (x : Vec m) (k : Fin l) :
    F e x (rr e k)=(ev (root m k.val) x).re/√l := by
  simp only [F,Matrix.toLin'_apply,mulVec,dotProduct,mat_re,ev,Complex.re_sum,
    Complex.re_ofReal_mul,sum_div]
  apply sum_congr rfl;intros;ring
omit [NeZero m] in
theorem F_im (x : Vec m) (k : Fin l) :
    F e x (ii e k)=(ev (root m k.val) x).im/√l := by
  simp only [F,Matrix.toLin'_apply,mulVec,dotProduct,mat_im,ev,Complex.im_sum,
    Complex.im_ofReal_mul,sum_div]
  apply sum_congr rfl;intros;ring

include e in
theorem ev_ext {x y : Vec m} (h : ∀ k : Fin l,ev (root m k.val) x=ev (root m k.val) y) :
    x=y := by
  have hn : LinearMap.det (F e)≠0 := by intro h;have := F_det e;simp [h] at this
  apply ((F e).equivOfDetNeZero hn).injective
  change F e x=F e y
  funext i
  obtain ⟨k,rfl⟩ := (pos e).surjective i
  cases k with
  | inl k => change F e x (rr e k)=_;rw [F_re,h,←F_re];rfl
  | inr k => change F e x (ii e k)=_;rw [F_im,h,←F_im];rfl

omit [NeZero m] in
theorem F_pair (x : Vec m) (k : Fin l) :
    F e x (rr e k)^2+F e x (ii e k)^2=‖ev (root m k.val) x‖^2/l := by
  rw [F_re,F_im,div_pow,div_pow,Real.sq_sqrt (by positivity),←add_div,
    ←Complex.normSq_eq_norm_sq,Complex.normSq_apply,sq,sq]
include e in
theorem parseval (x : Vec m) : sqn x=∑ k : Fin l, ‖ev (root m k.val) x‖^2/l := by
  rw [←F_sqn e,sqn,←Equiv.sum_comp (pos e),Fintype.sum_sum_type,←sum_add_distrib]
  exact sum_congr rfl fun k _ => F_pair e x k

include e in
theorem T_comm (x y : Vec m) : T x y=T y x := by
  apply ev_ext e
  intro k;rw [ev_mul (root_pow _),ev_mul (root_pow _),mul_comm]
include e in
theorem T_assoc (x y z : Vec m) : T (T x y) z=T x (T y z) := by
  apply ev_ext e
  intro k;simp_rw [ev_mul (root_pow _),mul_assoc]

theorem spec_lower (a x : Vec m) :
    ∑ i : Fin m,(√l*F e a i)^2*(F e x i)^2 ≤ sqn (T a x) := by
  rw [parseval e (T a x),←Equiv.sum_comp (pos e),Fintype.sum_sum_type,←sum_add_distrib]
  apply sum_le_sum
  intro k _
  change (√l*F e a (rr e k))^2*F e x (rr e k)^2+
    (√l*F e a (ii e k))^2*F e x (ii e k)^2 ≤ _
  rw [ev_mul (root_pow _),norm_mul,mul_pow ‖_‖ ‖_‖,mul_div_assoc,←F_pair e x k]
  have hs : (√l*F e a (rr e k))^2+(√l*F e a (ii e k))^2=‖ev (root m k.val) a‖^2 := by
    have hl : (l:ℝ)≠0 := by have := lpos e;positivity
    rw [mul_pow,mul_pow,←mul_add,F_pair,Real.sq_sqrt (by positivity),mul_div_cancel₀ _ hl]
  rw [←hs]
  nlinarith only [mul_nonneg (sq_nonneg (√l*F e a (rr e k))) (sq_nonneg (F e x (ii e k))),
    mul_nonneg (sq_nonneg (√l*F e a (ii e k))) (sq_nonneg (F e x (rr e k)))]

def rad (l : ℕ) (x : ℝ) := √(128⁻¹^2+128^2*(√l*x)^2)
theorem rad_pos (l : ℕ) (x : ℝ) : 0<rad l x := by unfold rad;positivity
def sep (s : Vec m) (x : Vec m) := ∏ i,exp (-(π*(s i)^2)*(x i)^2)
omit [NeZero m] in
theorem sep_ct (s : Vec m) : Continuous (sep s) := by unfold sep;fun_prop
omit [NeZero m] in
theorem sep_int (s : Vec m) (hs : ∀ i,0<s i) : Integrable (sep s) volume := by
  rw [volume_pi]
  exact Integrable.fintype_prod (f:=fun i x => exp (-(π*(s i)^2)*x^2))
    (fun i => integrable_exp_neg_mul_sq (by have := hs i;positivity))
omit [NeZero m] in
theorem sep_eval (s : Vec m) (hs : ∀ i,0<s i) : (∫ x,sep s x)=∏ i,(s i)⁻¹ := by
  rw [volume_pi]
  unfold sep
  rw [integral_fintype_prod_eq_prod (fun i x => exp (-(π*(s i)^2)*x^2))]
  apply prod_congr rfl
  intro i _
  have := hs i
  rw [integral_gaussian,show π/(π*s i^2)=(s i)⁻¹^2 by field_simp,Real.sqrt_sq (by positivity)]

include e in
theorem boundJ (a : Vec m) : J (T a) ≤ ∏ i,(rad l (F e a i))⁻¹ := by
  let s i := rad l (F e a i)
  have hs : ∀ i,0<s i := fun i => rad_pos _ _
  rw [←sep_eval s hs,←Pack.integral_comp (F_det e) (sep_ct _)]
  apply integral_mono (kernel_int _) (((unit_det (F_det e)).integrable_comp
    (sep_ct s).aestronglyMeasurable).mpr (sep_int s hs))
  intro x
  simp only [Function.comp_apply,kernel,sep,gauss,←exp_add,←exp_sum,exp_le_exp]
  have he : ∑ i,-(π*s i ^2)*F e x i ^2=
      -π*128⁻¹^2*sqn x+-π*128^2*∑ i,(√l*F e a i)^2*F e x i ^2 := by
    rw [←F_sqn e x,sqn,mul_sum,mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    dsimp [s,rad]
    rw [Real.sq_sqrt (by positivity)]
    ring
  rw [he]
  exact add_le_add_right (mul_le_mul_of_nonpos_left (spec_lower e a x)
    (by rw [neg_mul];exact neg_nonpos.mpr (by positivity))) _

def tail (l : ℕ) (x : ℝ) := 128^4*(1+(128^2*√l*x)^2)⁻¹
theorem tail_pos (l : ℕ) (x : ℝ) : 0<tail l x := by unfold tail;positivity
theorem tail_ct (l : ℕ) : Continuous (tail l) := by unfold tail;fun_prop (disch:=intros;positivity)
theorem rad_le (l : ℕ) (x : ℝ) : (rad l x)⁻¹^4 ≤ tail l x := by
  rw [inv_pow,show (4:ℕ)=2*2 by decide,pow_mul,rad,Real.sq_sqrt (by positivity),tail]
  have hv := sq_nonneg (√l*x)
  field_simp
  nlinarith only [hv,sq_nonneg ((√l*x)^2)]

include e in
theorem tail_int : Integrable (tail l) volume := by
  have := lpos e
  exact ((integrable_comp_mul_left_iff (fun x : ℝ => (1+x^2)⁻¹)
    (show (128:ℝ)^2*√l≠0 by positivity)).mpr integrable_inv_one_add_sq).const_mul _

include e in
theorem tail_upper : (∫ x, tail l x) ≤ exp 14/√m := by
  have := lpos e
  unfold tail
  rw [integral_const_mul,Measure.integral_comp_mul_left (fun x => (1+x^2)⁻¹),
    integral_univ_inv_one_add_sq,smul_eq_mul,abs_of_pos (by positivity)]
  have hl : √(m:ℝ) ≤ 2*√l := by
    rw [Real.sqrt_le_left (by positivity),mul_pow,Real.sq_sqrt (by positivity),e,Nat.cast_add]
    linarith [Nat.cast_nonneg (α:=ℝ) l]
  have hb : 131072 ≤ exp 14 := by
    rw [show (14:ℝ)=(14:ℕ)*1 by norm_num,exp_nat_mul]
    exact le_trans (by norm_num : (131072:ℝ) ≤ (5/2)^14)
      (pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _)
  have hm := NeZero.pos m
  apply le_trans _ (div_le_div₀ (by positivity) hb (by positivity) hl)
  field_simp
  linarith [pi_lt_four]

def env (a : Vec m) := ∏ i,tail l (F e a i)
omit [NeZero m] in
theorem env_ct : Continuous (env e) := by
  have ht := (F e).continuous_of_finiteDimensional
  exact continuous_finsetProd _ fun i _ => (tail_ct _).comp ((continuous_apply i).comp ht)
omit [NeZero m] in
theorem env_nn (a : Vec m) : 0 ≤ env e a := prod_nonneg fun _ _ => (tail_pos _ _).le
theorem env_J (a : Vec m) : J (T a)^4 ≤ env e a := by
  have hn : 0 ≤ J (T a) := integral_nonneg (kernel_nn _)
  apply (pow_le_pow_left₀ hn (boundJ e a) 4).trans
  rw [←prod_pow]
  exact prod_le_prod₀ (fun _ _ => pow_nonneg (inv_nonneg.mpr (rad_pos _ _).le) _)
    (fun _ _ => rad_le _ _)

theorem env_int : Integrable (env e) volume ∧ (∫ x,env e x) ≤ (exp 14/√m)^m := by
  let g := fun x : Vec m => ∏ i,tail l (x i)
  have hc : Continuous g := continuous_finsetProd _ fun i _ => (tail_ct _).comp (continuous_apply i)
  have hi : Integrable g volume := by
    rw [volume_pi];exact Integrable.fintype_prod (f:=fun _ => tail l) (fun _ => tail_int e)
  refine ⟨((unit_det (F_det e)).integrable_comp hc.aestronglyMeasurable).2 hi,?_⟩
  change (∫ x,g (F e x)) ≤ _
  rw [Pack.integral_comp (F_det e) hc,volume_pi]
  dsimp [g]
  rw [integral_fintype_prod_eq_prod (fun _ => tail l),prod_const,card_univ,Fintype.card_fin]
  exact pow_le_pow_left₀ (integral_nonneg (fun x => (tail_pos _ _).le)) (tail_upper e) _

-- A finite sum over ideals and a bound on residue classes of fractions.
end Negacyclic
end
