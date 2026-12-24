module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.InformationTheory.CirculantEntropy.SignedShift
public import Math.InformationTheory.CirculantEntropy.Ideals

-- Adapted and reorganized for Lean 4.35.0. See NOTICE for attribution.

@[expose] public section

noncomputable section
namespace Negacyclic
open Pack SmallMass Real Finset MeasureTheory CountIdeals
open scoped Classical BigOperators
variable {m l : ℕ} [NeZero m]
variable {O : Type} [CommRing O] [IsDedekindDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] [CharZero O]

structure Frame (O : Type) (m : ℕ) [CommRing O] where
  z : O
  b : Module.Basis (Fin m) ℤ O
  hz : z^m= -1
  hb : ∀ i : Fin m,b i=z^i.val

open NumberField
abbrev CF (m : ℕ) := CyclotomicField (2*m) ℚ
def cyclo (k : ℕ) (h : m=2^k) : Frame (𝓞 (CF m)) m := by
  letI : IsCyclotomicExtension {2*m} ℚ (CF m) := CyclotomicField.isCyclotomicExtension _ _
  have hr := IsCyclotomicExtension.zeta_spec (2*m) ℚ (CF m)
  let p := hr.integralPowerBasis
  have hd : p.dim=m := by
    rw [show p.dim=(2*m).totient from hr.integralPowerBasis_dim,h,mul_comm,←pow_succ,
      Nat.totient_prime_pow_succ Nat.prime_two]
    simp
  refine ⟨hr.toInteger,p.basis.reindex (finCongr hd),half_neg hr.toInteger_isPrimitiveRoot,?_⟩
  intro i
  rw [Module.Basis.reindex_apply,p.basis_eq_pow,show p.gen=hr.toInteger from hr.integralPowerBasis_gen]
  rfl

namespace Frame
variable (A : Frame O m)
abbrev enc := A.b.equivFun
def vec : O →+ Vec m := coord.comp A.enc.toLinearMap.toAddMonoidHom
omit [NeZero m] [IsDedekindDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] [CharZero O] in
theorem vec_val (a : O) : A.vec a=coord (A.enc a) := rfl
omit [NeZero m] [IsDedekindDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] [CharZero O] in
theorem vec_inj : Function.Injective A.vec := coord_inj.comp A.enc.injective
include A in
omit [NeZero m] [IsDedekindDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] [CharZero O] in
theorem finrank : Module.finrank ℤ O=m :=
  (Module.finrank_eq_card_basis A.b).trans (Fintype.card_fin _)
omit [NeZero m] [IsDedekindDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] [CharZero O] in
theorem vec_pow (i : Fin m) (j : Fin m) :
    A.vec (A.z^i.val) j=if i=j then 1 else 0 := by
  rw [←A.hb,vec_val,coord_val,enc,Module.Basis.equivFun_self]
  simp
omit [NeZero m] [IsDedekindDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] [CharZero O] in
theorem ev_pow (w : ℂ) (i : Fin m) : ev w (A.vec (A.z^i.val))=w^i.val := by
  simp [ev,A.vec_pow,apply_ite,ite_mul]
omit [IsDedekindDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] [CharZero O] in
theorem ev_unit (w : ℂ) : ev w (A.vec 1)=1 := by
  simpa using A.ev_pow w 0

omit [IsDedekindDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] [CharZero O] in
theorem ev_power {w : ℂ} (hw : w^m= -1) (n : ℕ) : ev w (A.vec (A.z^n))=w^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hk : n < m
    · exact A.ev_pow w ⟨n,hk⟩
    have hm := NeZero.pos m
    have h' := ih (n-m) (by omega)
    rw [←Nat.sub_add_cancel (by omega : m ≤ n),pow_add,A.hz,mul_neg_one,pow_add,hw,mul_neg_one]
    rw [map_neg,←h']
    simp [ev]

variable (e : m=l+l)
include e in
omit [IsDedekindDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] [CharZero O] in
theorem vec_one (x : Vec m) : T (A.vec 1) x=x := by
  apply ev_ext e
  intro k;rw [ev_mul (root_pow _),A.ev_unit,one_mul]

include e in
omit [IsDedekindDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] [CharZero O] in
theorem vec_prod_pow (i j : Fin m) :
    T (A.vec (A.b i)) (A.vec (A.b j))=A.vec (A.b i*A.b j) := by
  apply ev_ext e
  intro k
  rw [ev_mul (root_pow _),A.hb,A.hb,A.ev_pow,A.ev_pow,←pow_add,←pow_add,A.ev_power (root_pow _)]

omit [NeZero m] [IsDedekindDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] [CharZero O] in
theorem extend (L : Lin (Fin m)) (a : O)
    (h : ∀ i,L (A.vec (A.b i))=A.vec (a*A.b i)) (x : O) :
    L (A.vec x)=A.vec (a*x) := by
  have he : L (A.vec (∑ i,A.enc x i • A.b i))=A.vec (a*(∑ i,A.enc x i • A.b i)) := by
    simp_rw [mul_sum,mul_smul_comm,map_sum,map_zsmul,h]
  rw [enc,A.b.sum_equivFun] at he
  exact he

include e in
omit [IsDedekindDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] [CharZero O] in
theorem vec_prod (a b : O) : T (A.vec a) (A.vec b)=A.vec (a*b) := by
  refine A.extend _ _ (fun i => ?_) b
  rw [T_comm e,mul_comm]
  exact A.extend _ _ (A.vec_prod_pow e i) a

include e in
omit [IsDedekindDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] [CharZero O] in
theorem vec_nat (n : ℕ) (x : Vec m) : T (A.vec (n:O)) x=(n:ℝ) • x := by
  rw [T_comm e,←nsmul_one,map_nsmul,map_nsmul,T_comm e,A.vec_one e,Nat.cast_smul_eq_nsmul]

include e in
theorem regular {a : O} (ha : a≠0) : Function.Injective (T (A.vec a)) := by
  let I := Ideal.span {a}
  have hn : I≠0 := by simpa [I,Ideal.zero_eq_bot] using ha
  have hd : (Ideal.absNorm I:ℝ)≠0 := by exact_mod_cast (CountIdeals.norm_pos hn).ne'
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp (Ideal.absNorm_mem I)
  have he (x : Vec m) : T (A.vec b) (T (A.vec a) x)=(Ideal.absNorm I:ℝ) • x := by
    rw [←T_assoc e,A.vec_prod e,mul_comm,←hb,A.vec_nat e]
  intro x y h
  have hw := congrArg (T (A.vec b)) h
  rw [he,he] at hw
  exact smul_right_injective _ hd hw

def den (e : m=l+l) (x : Vec m) : Ideal O where
  carrier := {a | ∃ b : O,T (A.vec a) x=A.vec b}
  zero_mem' := ⟨0,by rw [T_comm e,map_zero,map_zero]⟩
  add_mem' := by
    rintro a b ⟨c,hc⟩ ⟨d,hd⟩
    exact ⟨c+d,by rw [T_comm e,map_add,map_add,T_comm e x,T_comm e x,hc,hd,map_add]⟩
  smul_mem' := by
    rintro a b ⟨c,hc⟩
    exact ⟨a*c,by rw [smul_eq_mul,←A.vec_prod e, T_assoc e,hc,A.vec_prod e]⟩

omit [IsDedekindDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] [CharZero O] in
theorem den_iff (x : Vec m) (a : O) : a ∈ A.den e x ↔ ∃ b : O,T (A.vec a) x=A.vec b := Iff.rfl

include e in
theorem class_bound (s : Finset (Vec m)) {I : Ideal O} (hi : I≠0)
    (hs : ∀ x ∈ s,A.den e x=I)
    (hp : ∀ x ∈ s,∀ y ∈ s,∀ a : O,x-y=A.vec a → x=y) : s.card ≤ Ideal.absNorm I := by
  let d : O := ↑(Ideal.absNorm I)
  have hdn : d≠0 := by unfold d;exact_mod_cast (CountIdeals.norm_pos hi).ne'
  let f (x : Vec m) := Function.invFun A.vec (T (A.vec d) x)
  have he (x : Vec m) (hx : x ∈ s) : T (A.vec d) x=A.vec (f x) := by
    obtain ⟨b,hb⟩ := (A.den_iff e x d).mp (by rw [hs x hx];exact I.absNorm_mem)
    unfold f
    rw [hb,Function.leftInverse_invFun A.vec_inj b]
  refine denom_count s hi I.absNorm_mem hdn f ?_ ?_
  · intro x hx a ha
    obtain ⟨b,hb⟩ := (A.den_iff e x a).mp (by rw [hs x hx];exact ha)
    refine ⟨b,A.vec_inj ?_⟩
    rw [mul_comm,←A.vec_prod e,←he x hx,←T_assoc e,A.vec_prod e,mul_comm,
      ←A.vec_prod e d a,T_assoc e,hb,A.vec_prod e]
  rintro x hx y hy ⟨a,ha⟩
  apply hp x hx y hy a
  apply A.regular e hdn
  rw [map_sub,he x hx,he y hy,←map_sub,ha,A.vec_prod e]

omit [IsDedekindDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] [CharZero O] in
theorem den_sub_vec (x : Vec m) (a : O) : A.den e (x-A.vec a)=A.den e x := by
  ext z
  rw [den_iff,den_iff,map_sub,A.vec_prod e]
  constructor
  · rintro ⟨b,h⟩;exact ⟨b+z*a,by rw [map_add,←h,sub_add_cancel]⟩
  · rintro ⟨b,h⟩;exact ⟨b-z*a,by rw [map_sub,h]⟩

def weight (I : Ideal O) : ℝ := (Ideal.absNorm I:ℝ)⁻¹^4
omit [Module.Free ℤ O] [Module.Finite ℤ O] in
theorem weight_nn (I : Ideal O) : 0 ≤ weight I := by unfold weight;positivity
theorem small_sum (s : Finset (Vec m)) (hs : ∀ x ∈ s,x ∈ cube (Fin m)) :
    ∑ x ∈ s,weight (A.den e x) ≤ exp (2*(m:ℝ)) := by
  let t := s.image (A.den e)
  rw [←sum_fiberwise_of_maps_to (g:=A.den e) (t:=t) (fun i hi => mem_image_of_mem _ hi)]
  have hc : ∑ I ∈ t,cost I ≤ exp (2*(m:ℝ)) := by
    have hh := CountIdeals.bound (t.erase 0) (fun _ hi => (mem_erase.mp hi).1)
    rw [A.finrank] at hh
    by_cases hi : 0 ∈ t
    · rw [←sum_erase_add t cost hi,show cost (0:Ideal O)=0 by simp [cost],add_zero]
      exact hh
    rw [erase_eq_of_notMem hi] at hh;exact hh
  apply le_trans _ hc
  apply sum_le_sum
  intro I _
  let u := s.filter (fun x => A.den e x=I)
  have he (x : Vec m) (hx : x ∈ u) := (mem_filter.mp hx).2
  rw [sum_congr rfl (show ∀ x ∈ u, weight (A.den e x)=weight I from
    fun x hx => congrArg weight (he x hx)),sum_const,nsmul_eq_mul]
  by_cases h : I=0
  · simp [h,cost,weight]
  have hp : u.card ≤ Ideal.absNorm I := by
    apply A.class_bound e u h he
    intro x hx y hy a ha
    rw [vec_val] at ha
    have hb := separate (x:=x) (a:=0) (b:=A.enc a)
      (by rw [map_zero,sub_zero];exact hs x (mem_filter.mp hx).1)
      (by rw [←ha,sub_sub_cancel];exact hs y (mem_filter.mp hy).1)
    rw [←hb,map_zero] at ha
    exact sub_eq_zero.mp ha
  have hn : (Ideal.absNorm I:ℝ)≠0 := by exact_mod_cast (CountIdeals.norm_pos h).ne'
  apply le_trans (mul_le_mul_of_nonneg_right (show (u.card:ℝ) ≤ Ideal.absNorm I by exact_mod_cast hp)
    (weight_nn I))
  unfold weight cost;field_simp;exact le_rfl

def fl (x : Vec m) : ZV m := fun i => ⌊x i⌋
def rem (x : Vec m) := x-coord (fl x)
omit [NeZero m] in
theorem rem_mem (x : Vec m) : rem x ∈ cube (Fin m) := by
  apply Set.mem_univ_pi.mpr
  intro i
  change x i-↑⌊x i⌋ ∈ Set.Ico (0:ℝ) 1
  exact ⟨sub_nonneg.mpr (Int.floor_le _),by linarith [Int.lt_floor_add_one (x i)]⟩
omit [IsDedekindDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] [CharZero O] in
theorem den_rem (x : Vec m) : A.den e (rem x)=A.den e x := by
  simpa only [vec_val,rem,LinearEquiv.apply_symm_apply] using A.den_sub_vec e x (A.enc.symm (fl x))

def major (x y : Vec m) := weight (A.den e x)*env e (y-x)
omit [Module.Free ℤ O] [Module.Finite ℤ O] in
theorem major_ct (x : Vec m) : Continuous (A.major e x) :=
  continuous_const.mul ((env_ct e).comp (continuous_id.sub continuous_const))
omit [Module.Free ℤ O] [Module.Finite ℤ O] in
theorem major_nn (x y : Vec m) : 0 ≤ A.major e x y :=
  mul_nonneg (weight_nn _) (env_nn _ _)

omit [Module.Free ℤ O] [Module.Finite ℤ O] in
theorem local_sum (t : Finset (Vec m)) (z : Vec m) (ht : ∀ x ∈ t,rem x=z) :
    (∑ x ∈ t,∫ y in cube (Fin m),A.major e x y) ≤ weight (A.den e z)*(exp 14/√m)^m := by
  let f y := env e (y-z)
  let g (x : Vec m) := -fl x
  have hi : Integrable f volume := by
    simp only [f,sub_eq_add_neg]; exact (env_int e).1.comp_add_right _
  have hj : Set.InjOn g ↑t := by
    intro x hx y hy h
    have he := (ht x hx).trans (ht y hy).symm
    unfold rem at he
    rw [neg_injective (show -fl x= -fl y from h)] at he
    exact sub_left_inj.mp he
  have he (x) (hx : x ∈ t) : (∫ y in cube (Fin m),A.major e x y)=
      weight (A.den e z)*∫ y in cube (Fin m),f (y+coord (g x)) := by
    rw [←ht x hx,den_rem,←integral_const_mul]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro y
    dsimp [major,f,g]
    rw [map_neg,←ht x hx,rem,←sub_eq_add_neg,sub_sub_sub_cancel_right]
  rw [sum_congr rfl he,←mul_sum,←sum_image hj (f:=fun a => ∫ y in cube (Fin m),f (y+coord a))]
  apply mul_le_mul_of_nonneg_left _ (weight_nn _)
  apply (integral_pieces hi (fun y => env_nn _ _) _).trans
  simp only [f,sub_eq_add_neg,integral_add_right_eq_self]
  exact (env_int e).2

theorem all_sum (s : Finset (Vec m)) :
    (∑ x ∈ s,∫ y in cube (Fin m),A.major e x y) ≤ (exp 18/√m)^m := by
  let t := s.image rem
  have ht : ∀ x ∈ t,x ∈ cube (Fin m) := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    exact rem_mem _
  rw [←sum_fiberwise_of_maps_to (g:=rem) (t:=t) (fun i hi => mem_image_of_mem _ hi)]
  apply (sum_le_sum (s:=t) (fun z _ =>
    A.local_sum e (s.filter (fun x => rem x=z)) z (fun x hx => (mem_filter.mp hx).2))).trans
  rw [←sum_mul]
  apply (mul_le_mul_of_nonneg_right (A.small_sum e t ht) (by positivity :
    (0:ℝ) ≤ (exp 14/√m)^m)).trans
  rw [mul_comm 2,exp_nat_mul,←mul_pow,←mul_div_assoc,←exp_add]
  exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right
    (Real.exp_le_exp.mpr (by norm_num)) (by positivity)) _

theorem dominates {x y : Vec m} (hi : A.den e x≠0)
    (h : (Ideal.absNorm (A.den e x):ℝ)<J (T y-T x)) : 1 < A.major e x y := by
  have hp : (0:ℝ)<Ideal.absNorm (A.den e x) := by exact_mod_cast CountIdeals.norm_pos hi
  rw [←T_sub] at h
  rw [major,weight,inv_pow,inv_mul_eq_div,one_lt_div (by positivity)]
  exact (pow_lt_pow_left₀ h hp.le (by decide : 4≠0)).trans_le (env_J e _)

include e in
omit [IsDedekindDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] [CharZero O] in
theorem z_isometry (x : Vec m) : sqn (T (A.vec A.z) x)=sqn x := by
  rw [parseval e,parseval e x]
  apply sum_congr rfl
  intro k _
  have hv : ev (root m k.val) (A.vec A.z)=root m k.val := by
    simpa using A.ev_power (root_pow (m:=m) k.val) 1
  rw [ev_mul (root_pow _),hv,norm_mul,root_norm,one_mul]

abbrev Space (m : ℕ) := H (D (Fin m))
def both (U : Lin (Fin m)) : Lin (D (Fin m)) where
  toFun x := pair (U (fst x)) (U (snd x))
  map_add' x y := by
    rw [show fst (x+y)=fst x+fst y from rfl,show snd (x+y)=snd x+snd y from rfl,map_add,map_add]
    ext i;cases i <;> rfl
  map_smul' a x := by
    rw [show fst (a • x)=a • fst x from rfl,show snd (a • x)=a • snd x from rfl,map_smul,map_smul]
    ext i;cases i <;> rfl

variable (y : Vec m)
def rot0 := (embed (T y)).toLinearMap.comp
  ((both (T (A.vec A.z))).comp (embed (T y)).symm.toLinearMap)
omit [NeZero m] [IsDedekindDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] [CharZero O] in
theorem rot0_pair (a b : Vec m) :
    A.rot0 y (embed (T y) (pair a b))=embed (T y) (pair (T (A.vec A.z) a) (T (A.vec A.z) b)) := by
  simp only [rot0,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
  rfl

include e in
omit [IsDedekindDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] [CharZero O] in
theorem rot0_norm (v : Space m) : ‖A.rot0 y v‖=‖v‖ := by
  obtain ⟨w,rfl⟩ := (embed (T y)).surjective v
  rw [←pair_eta w]
  have he (a b : Vec m) : bump (A.rot0 y (embed (T y) (pair a b)))=bump (embed (T y) (pair a b)) := by
    rw [rot0_pair,embed_pair,embed_pair,←T_assoc e y, T_comm e y (A.vec A.z),T_assoc e,
      ←map_sub]
    simp only [gauss,A.z_isometry e]
  have hh := he (fst w) (snd w)
  rw [bump,bump,Real.exp_injective.eq_iff] at hh
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (mul_left_cancel₀ (neg_ne_zero.mpr pi_pos.ne') hh)

def rot (e : m=l+l) (y : Vec m) : Rigid (Space m) :=
  LinearIsometry.toLinearIsometryEquiv
    (⟨A.rot0 y,A.rot0_norm e y⟩ : Space m →ₗᵢ[ℝ] Space m) rfl

omit [IsDedekindDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] [CharZero O] in
theorem rot_power (a b : Vec m) (n : ℕ) :
    (A.rot e y^n) (embed (T y) (pair a b))=
    embed (T y) (pair (T (A.vec (A.z^n)) a) (T (A.vec (A.z^n)) b)) := by
  induction n with
  | zero => rw [pow_zero,pow_zero,A.vec_one e,A.vec_one e];rfl
  | succ n ih =>
    rw [pow_succ',pow_succ']
    change A.rot0 y ((A.rot e y^n) _) = _
    rw [ih,rot0_pair,←A.vec_prod e,T_assoc e,T_assoc e]

omit [IsDedekindDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] [CharZero O] in
theorem rot_period : A.rot e y^(2*m)=1 := by
  have hh : A.z^(2*m)=1 := by rw [mul_comm,pow_mul,A.hz,neg_one_sq]
  apply LinearIsometryEquiv.ext
  intro x
  obtain ⟨w,rfl⟩ := (embed (T y)).surjective x
  rw [←pair_eta w,rot_power,hh,A.vec_one e,A.vec_one e];rfl

def decode (x : ZV m) := A.enc.symm x
omit [NeZero m] [IsDedekindDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] [CharZero O] in
theorem vec_decode (x : ZV m) : A.vec (A.decode x)=coord x := by
  rw [decode,vec_val,LinearEquiv.apply_symm_apply]
omit [NeZero m] [IsDedekindDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] [CharZero O] in
theorem lat_pair (i : Point (D (Fin m))) :
    lat (embed (T y)) i=embed (T y) (pair (A.vec (A.decode (fst i))) (A.vec (A.decode (snd i)))) := by
  rw [A.vec_decode,A.vec_decode,lat_val,split_coord]

omit [IsDedekindDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] [CharZero O] in
theorem rot_preserves : preserves (lat (embed (T y))) (A.rot e y) := by
  let f := lat (embed (T y))
  have he (i) (n : ℕ) : ∃ j,f j=(A.rot e y^n) (f i) := by
    refine ⟨pair (A.enc (A.z^n*A.decode (fst i))) (A.enc (A.z^n*A.decode (snd i))),?_⟩
    unfold f
    rw [A.lat_pair y i,rot_power,A.vec_prod e,A.vec_prod e,lat_val,coord_pair]
    rfl
  choose t ht using fun i => he i 1
  simp only [pow_one] at ht
  have hj : Function.Bijective t := by
    constructor
    · intro i j h
      exact lat_inj _ ((A.rot e y).injective (by rw [←ht,←ht,h]))
    intro i
    obtain ⟨j,hj⟩ := he i (2*m-1)
    refine ⟨j,lat_inj (embed (T y)) ?_⟩
    change f (t j)=f i
    rw [ht,hj]
    change (A.rot e y*A.rot e y^(2*m-1)) (f i)=_
    rw [←pow_succ',Nat.sub_add_cancel (by have := NeZero.pos m;omega),A.rot_period]
    rfl
  exact ⟨Equiv.ofBijective t hj,ht⟩

omit [NeZero m] [IsDedekindDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] [CharZero O] in
theorem vec_sum (x : Vec m) : ∑ i : Fin m,x i • A.vec (A.z^i.val)=x := by
  funext j
  simp [Finset.sum_apply,A.vec_pow]

variable {y : Vec m} {W : Submodule ℝ (Space m)} {c : ℝ}
def inside (y : Vec m) (W : Submodule ℝ (Space m)) (a b : Vec m) :=
  embed (T y) (pair a b) ∈ W

omit [NeZero m] in
theorem inside_sub {a b f g : Vec m} (h : inside y W a b) (k : inside y W f g) :
    inside y W (a-f) (b-g) := by
  have he : pair (a-f) (b-g)=pair a b-pair f g := by ext i;cases i <;> rfl
  unfold inside;rw [he,map_sub];exact W.sub_mem h k
omit [NeZero m] in
theorem inside_sum {a b f g : Vec m} (h : inside y W a b) (k : inside y W f g) :
    inside y W (a+f) (b+g) := by
  have he : pair (a+f) (b+g)=pair a b+pair f g := by ext i;cases i <;> rfl
  unfold inside;rw [he,map_add];exact W.add_mem h k

omit [IsDedekindDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] [CharZero O] in
theorem line_span (hr : ∀ v ∈ W, A.rot e y v ∈ W)
    {a b : Vec m} (h : inside y W a b) (x : Vec m) :
    inside y W (T a x) (T b x) := by
  have he n : (A.rot e y^n) (embed (T y) (pair a b)) ∈ W := by
    induction n with
    | zero => rw [pow_zero];exact h
    | succ n ih => rw [pow_succ'];exact hr _ ih
  let L := (embed (T y)).toLinearMap.comp (line (T a) (T b))
  change L x ∈ W
  rw [←A.vec_sum x,map_sum]
  apply W.sum_mem
  intro i _
  rw [map_smul]
  apply W.smul_mem
  have hh := he i.val
  rw [rot_power,T_comm e _ a,T_comm e _ b] at hh
  exact hh

theorem vert (hr : ∀ v ∈ W,A.rot e y v ∈ W)
    {a : O} (ha : a≠0) (h : inside y W 0 (A.vec a)) (x : Vec m) :
    inside y W 0 x := by
  obtain ⟨t,rfl⟩ := LinearMap.surjective_of_injective (A.regular e ha) x
  have hh := A.line_span e hr h t
  rw [T_comm e 0,map_zero] at hh
  exact hh

theorem no_vertical (hr : ∀ v ∈ W,A.rot e y v ∈ W)
    (h : thick (lat (embed (T y))) W c) (hc : 1<c)
    {a : O} (ha : inside y W 0 (A.vec a)) : a=0 := by
  by_contra hn
  have hv := A.vert e hr hn ha
  obtain ⟨i,hi,hf⟩ := Pack.not_vertical h hc hv
  have hz : A.decode (fst i)≠0 := by
    intro he
    apply hf
    exact coord_inj (by rw [←A.vec_decode,he,map_zero,map_zero])
  rw [A.lat_pair] at hi
  apply Pack.not_full h hc
  intro v
  obtain ⟨x,hx⟩ := LinearMap.surjective_of_injective (A.regular e hz) (fst v)
  have hh := A.line_span e hr (a:=A.vec (A.decode (fst i))) (b:=A.vec (A.decode (snd i))) hi x
  have hs := inside_sum hh (hv (snd v - T (A.vec (A.decode (snd i))) x))
  rw [hx,add_zero,add_sub_cancel,inside,pair_eta] at hs
  exact hs

theorem graph (hr : ∀ v ∈ W,A.rot e y v ∈ W)
    (h : thick (lat (embed (T y))) W c) (hc : 1<c) :
    ∃ x : Vec m, A.den e x≠0 ∧ (∀ v,inside y W v (T x v)) ∧
      ∀ i,lat (embed (T y)) i ∈ W → coord (snd i)=T x (coord (fst i)) := by
  obtain ⟨i,hi,hn⟩ := nonzero_vec h hc
  rw [A.lat_pair] at hi
  let a := A.decode (fst i)
  let b := A.decode (snd i)
  change inside y W (A.vec a) (A.vec b) at hi
  have ha : a≠0 := by
    intro h0
    rw [h0,map_zero] at hi
    have hb := A.no_vertical e hr h hc hi
    apply hn
    apply coord_inj
    rw [split_coord,←A.vec_decode,←A.vec_decode]
    change pair (A.vec a) (A.vec b)=_
    rw [h0,hb,map_zero,map_zero]
    ext j;cases j <;> rfl
  obtain ⟨x,hx⟩ := LinearMap.surjective_of_injective (A.regular e ha) (A.vec b)
  refine ⟨x,?_,?_,?_⟩
  · have hh : a ∈ A.den e x := ⟨b,hx⟩
    intro he;rw [he] at hh;exact ha hh
  · intro v
    obtain ⟨r,rfl⟩ := LinearMap.surjective_of_injective (A.regular e ha) v
    rw [←T_assoc e,T_comm e x,hx]
    exact A.line_span e hr hi r
  intro j hj
  rw [A.lat_pair] at hj
  let u := A.decode (fst j)
  let v := A.decode (snd j)
  change inside y W (A.vec u) (A.vec v) at hj
  have hh := inside_sub (A.line_span e hr hj (A.vec a)) (A.line_span e hr hi (A.vec u))
  simp only [A.vec_prod e] at hh
  rw [mul_comm u a,sub_self,←map_sub] at hh
  have he := sub_eq_zero.mp (A.no_vertical e hr h hc hh)
  apply A.regular e ha
  rw [←A.vec_decode,←A.vec_decode,←T_assoc e,hx,A.vec_prod e,A.vec_prod e,mul_comm a,he]

theorem large (hm : exp (m:ℝ) < mass (lat (embed (T y)))) :
    ∃ x : Vec m,1 < A.major e x y := by
  have hdim : (Module.finrank ℝ (Space m):ℝ)/2=m := by
    simp [Space,Pack.H,Pack.D]
  have hn := NeZero.pos m
  obtain ⟨W,c,hc,hr,h⟩ := SmallMass.reverse (lat_decay _) (A.rot_preserves e y)
    (A.rot_period e y) (by omega) (hdim.symm ▸ hm)
  obtain ⟨x,hx,he,hp⟩ := A.graph e hr h hc
  refine ⟨x,A.dominates e hx ?_⟩
  let I := A.den e x
  let := finite_q hx
  let := Fintype.ofFinite (O ⧸ I)
  let f : O ⧸ I → ZV m := fun u => A.enc (rep I u)
  let q : ZV m →+ (O ⧸ I) := (Ideal.Quotient.mk I).toAddMonoidHom.comp A.enc.symm.toAddMonoidHom
  have hq u : q (f u)=u := by
    change Ideal.Quotient.mk I (A.enc.symm (A.enc _))=_
    rw [LinearEquiv.symm_apply_apply,rep_mk]
  have hq' i (hi : lat (embed (T y)) i ∈ W) : q (fst i)=0 := by
    change Ideal.Quotient.mk I (A.decode (fst i))=0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact ⟨A.decode (snd i),by rw [A.vec_decode,A.vec_decode,T_comm e,hp i hi]⟩
  let t := univ.image f
  have ht : t.card=Ideal.absNorm I := by
    rw [show t=univ.image f from rfl,card_image_of_injective _
      (Function.LeftInverse.injective (show Function.LeftInverse q f from hq)),card_univ,
      ←Nat.card_eq_fintype_card]
    rfl
  rw [←show t.card=Ideal.absNorm (A.den e x) from ht]
  apply graph_bound h hc (T x) he hp t (Finset.univ_nonempty.image f)
  intro a ha b hb i hi j hj hab
  obtain ⟨u,_,rfl⟩ := mem_image.mp ha
  obtain ⟨v,_,rfl⟩ := mem_image.mp hb
  have hh := congrArg q hab
  rw [map_add,map_add,hq,hq,hq' i hi,hq' j hj,add_zero,add_zero] at hh
  rw [hh]

include A e in
theorem exceptional {f : Vec m → ℝ} (hf : Continuous f) (hf₁ : ∀ x,f x ≤ 1)
    {b : ℝ} (hb : 0 ≤ b)
    (hg : ∀ y,mass (lat (embed (T y))) ≤ exp (m:ℝ) → f y ≤ b) :
    (∫ y in cube (Fin m),f y) ≤ b+(exp 18/√m)^m := by
  by_contra! hn
  obtain ⟨d,hd,hd'⟩ := exists_between (show b < (∫ y in cube (Fin m),f y) - (exp 18/√m)^m by linarith)
  obtain ⟨s,hs⟩ := compact_sums (isCompact_Icc (a:=(0:Vec m)) (b:=1))
    (A.major_ct e) (A.major_nn e) (hf.sub (continuous_const (y:=d))) (by
      intro y _
      by_cases hh : mass (lat (embed (T y))) ≤ exp (m:ℝ)
      · exact ⟨∅,by simp;linarith [hg y hh]⟩
      obtain ⟨x,hx⟩ := A.large e (not_le.mp hh)
      exact ⟨{x},by rw [sum_singleton,Pi.sub_apply];linarith [hf₁ y]⟩)
  have hu := A.all_sum e s
  rw [←integral_finsetSum s (f:=A.major e) (fun i _ => cube_int (A.major_ct e i))] at hu
  have hl := setIntegral_mono_on (cube_int (hf.sub (continuous_const (y:=d))))
    (cube_int (continuous_finsetSum _ (fun i _ => A.major_ct e i))) cube_meas
    (fun y hy => (hs y (cube_sub hy)).le)
  simp only [Pi.sub_apply] at hl
  rw [integral_sub (cube_int hf) (cube_int continuous_const),cube_const] at hl
  linarith

end Frame
end Negacyclic
end
