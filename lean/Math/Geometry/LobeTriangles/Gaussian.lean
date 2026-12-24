module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.LobeTriangles.Arithmetic

-- Reorganized for Lean 4.35.0. See NOTICE for sources and credits.

@[expose] public section

noncomputable section
namespace Lobe.Dual
open Set Real Polynomial MeasureTheory
open scoped Interval Topology
open intervalIntegral

open intervalIntegral

def pw (i : ℕ) := ∫ x : ℝ in (-1)..1, x^i
def lw (i : ℕ) := ∫ x : ℝ in (-1)..1, x^i*Real.log (1+x)

lemma intLog : IntervalIntegrable (fun x : ℝ => Real.log (1+x)) volume (-1) 1 := by
  convert! (intervalIntegrable_log' (a:=0) (b:=2)).comp_add_left 1 using 1 <;> norm_num

lemma intLw (i : ℕ) : IntervalIntegrable (fun x : ℝ => x^i*Real.log (1+x)) volume (-1) 1 :=
  intLog.continuousOn_mul (by fun_prop)

lemma logprim {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt (fun t : ℝ => (1+t)*Real.log (1+t)) (Real.log (1+x)+1) x := by
  have ht := (Real.hasDerivAt_mul_log (by linarith [hx.1] : 1+x ≠ 0)).comp x
      ((hasDerivAt_id' x).const_add 1)
  simpa [Function.comp_def] using ht

lemma lw_zero : lw 0 = 2*Real.log 2-2 := by
  have h := integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (-1:ℝ) ≤ 1)
    (Real.continuous_mul_log.comp (show Continuous (fun x : ℝ => 1+x) by fun_prop)).continuousOn
    (fun _ hx => logprim hx) (intLog.add (intervalIntegrable_const (c:=(1:ℝ))))
  rw [integral_add intLog intervalIntegrable_const,intervalIntegral.integral_const] at h
  simp only [Function.comp_apply,smul_eq_mul,mul_one,show (1:ℝ) - -1 = 2 by norm_num,
    show (1:ℝ)+1=2 by norm_num,add_neg_cancel,zero_mul,sub_zero] at h
  simp only [lw,pow_zero,one_mul]
  linarith

lemma lw_succ (n : ℕ) : lw (n+1) =
    (2*Real.log 2 - ((n:ℝ)+1)*lw n - pw (n+1))/((n:ℝ)+2) := by
  have hu : IntervalIntegrable (fun x : ℝ => x^(n+1)) volume (-1) 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hi : IntervalIntegrable (fun x : ℝ => (n+1:ℝ)*x^n) volume (-1) 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hd : ∀ x ∈ Ioo (-1:ℝ) 1, HasDerivAt (fun t : ℝ => t^(n+1)) ((n+1:ℝ)*x^n) x :=
    fun x _ => by simpa using hasDerivAt_pow (n+1) x
  have hg := integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (show Continuous (fun t : ℝ => t^(n+1)) by fun_prop).continuousOn
    (Real.continuous_mul_log.comp (show Continuous (fun x : ℝ => 1+x) by fun_prop)).continuousOn
    (by norm_num; exact fun x h k => hd x ⟨h,k⟩) (by norm_num; exact fun x h k => logprim ⟨h,k⟩)
    hi (intLog.add (intervalIntegrable_const (c:=(1:ℝ))))
  simp only [Function.comp_apply] at hg
  have eq : (fun x : ℝ => ((n:ℝ)+1)*x^n*((1+x)*Real.log (1+x))) =
      fun x => ((n:ℝ)+1)*(x^n*Real.log (1+x)+x^(n+1)*Real.log (1+x)) := by
    funext x; rw [pow_succ]; ring
  rw [eq,intervalIntegral.integral_const_mul,integral_add (intLw n) (intLw (n+1))] at hg
  simp only [mul_add,mul_one] at hg
  rw [integral_add (intLw (n+1)) hu] at hg
  norm_num only [one_pow,one_mul,add_neg_cancel,zero_mul,mul_zero,sub_zero,
    show (1:ℝ)+1=2 by norm_num] at hg
  rw [eq_div_iff (by positivity)]
  unfold lw pw
  linarith

def pwV (n : ℕ) : V := (1-(-1:V)^(n+1))/(V.num n+1)
def lwV : ℕ → V
 | 0 => 2*V.ln2-2
 | n+1 => (2*V.ln2-(V.num n+1)*lwV n-pwV (n+1))/(V.num n+2)

@[simp] lemma pwV_v (n : ℕ) : (pwV n).v = pw n := by
  simp [pwV,pw,integral_pow]
@[simp] lemma lwV_v (n : ℕ) : (lwV n).v = lw n := by
  have hl : V.ln2.v = Real.log 2 := rfl
  induction n with
  | zero => simp [lwV,hl,lw_zero]
  | succ n ih => simp [lwV,hl,lw_succ,ih]

def psi (m : Bool) (x : ℝ) := if m then Real.log (1+x) else 1
def bas (n : ℕ) (m : Bool) (x : ℝ) := (1-x^2)*x^n*psi m x
def ker (d x : ℝ) := (1-x^2)*Real.exp (-d*x^2)
def raw (d : ℝ) (n : ℕ) (m : Bool) :=
  ∫ x in (-1:ℝ)..1, Real.exp (-d*x^2)*bas n m x

lemma ker_cont (d : ℝ) : Continuous (ker d) := by unfold ker; fun_prop
lemma bas_cont (n : ℕ) (m : Bool) : Continuous (bas n m) := by
  cases m
  · unfold bas psi; simp only [Bool.false_eq_true,ite_false]; fun_prop
  · convert! (show Continuous (fun x : ℝ => (1-x)*x^n) by fun_prop).mul
      (Real.continuous_mul_log.comp (show Continuous (fun x : ℝ => 1+x) by fun_prop)) using 1
    funext x; simp only [bas,psi,ite_true,Pi.mul_apply,Function.comp_apply]; ring

lemma bas_bnd (n : ℕ) (m : Bool) {x : ℝ} (h : |x| ≤ 1) : |bas n m x| ≤ 4 := by
  have hh := abs_le.mp h
  have hpow : |x^n| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) h
  have hz : |(1+x)*psi m x| ≤ 2 := by
    cases m
    · simp only [psi,Bool.false_eq_true,ite_false,mul_one,abs_le]; constructor <;> linarith
    simp only [psi,ite_true]
    rcases (show 0 ≤ 1+x by linarith).eq_or_lt with he|he
    · rw [← he]; norm_num
    have hp := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos he) he.le
    have hm := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.mpr he)) he.le
    rw [Real.log_inv,mul_sub (1+x) (1+x)⁻¹,mul_inv_cancel₀ he.ne'] at hm
    rw [abs_le]; constructor
    · linarith
    · nlinarith [mul_nonneg (show 0 ≤ 1+x by linarith) (sub_nonneg.mpr hh.2)]
  rw [show bas n m x = (1-x)*x^n*((1+x)*psi m x) by unfold bas; ring,abs_mul,abs_mul]
  have h1 : |1-x| ≤ 2 := abs_le.mpr ⟨by linarith,by linarith⟩
  exact (mul_le_mul (mul_le_mul h1 hpow (abs_nonneg _) (by norm_num)) hz (abs_nonneg _)
    (by norm_num)).trans (by norm_num)

def bareV (n : ℕ) (m : Bool) := if m then lwV n else pwV n
lemma bareV_int (n : ℕ) (m : Bool) :
    IntervalIntegrable (fun x : ℝ => x^n*psi m x) volume (-1) 1 := by
  cases m
  · simp [psi]
  exact intLw n
lemma bas_int (n : ℕ) (m : Bool) : (∫ x in (-1:ℝ)..1, bas n m x) =
    (bareV n m).v - (bareV (n+2) m).v := by
  have he : ∀ j, (bareV j m).v = ∫ x : ℝ in (-1)..1, x^j*psi m x := by
    intro j; cases m <;> simp [bareV,lw,pw,psi]
  rw [he,he,← intervalIntegral.integral_sub (bareV_int n m) (bareV_int _ _)]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [bas,pow_add]; ring

def approx (d : V) (n : ℕ) (m : Bool) :=
  V.sum (fun i => ((-d)^i / V.num i.factorial) *
    (bareV (n+2*i) m - bareV (n+2*i+2) m)) 36

lemma approx_eq (d : V) (n : ℕ) (m : Bool) :
    (approx d n m).v = ∫ x in (-1:ℝ)..1,
      (∑ i ∈ Finset.range 36, (-d.v*x^2)^i/(i.factorial:ℝ))*bas n m x := by
  simp only [approx,V.sum_v,V.mul_v,V.pow_v,V.div_v,V.num_v,V.neg_v,V.sub_v,
    ← bas_int,Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum]
  swap
  · intro i _
    apply Continuous.intervalIntegrable
    apply Continuous.mul _ (bas_cont n m)
    fun_prop
  apply Finset.sum_congr rfl
  intro i _
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [bas,pow_add,pow_mul,mul_pow]
  ring

lemma approx_bnd (d : V) (n : ℕ) (m : Bool) (hd : |d.v| ≤ 2) :
    |raw d.v n m - (approx d n m).v| ≤ 8/10^29 := by
  rw [approx_eq,raw,← intervalIntegral.integral_sub]
  case hf => apply Continuous.intervalIntegrable; apply Continuous.mul _ (bas_cont n m); fun_prop
  case hg => apply Continuous.intervalIntegrable; apply Continuous.mul _ (bas_cont n m); fun_prop
  rw [← Real.norm_eq_abs]
  apply le_trans (b := (4/10^29:ℝ)*|(1:ℝ)- -1|)
  · exact intervalIntegral.norm_integral_le_of_norm_le_const (C := 4/10^29) (by
      intro x h
      have hx : |x| ≤ 1 := by
        simp only [uIoc,min_eq_left (by norm_num : (-1:ℝ) ≤ 1),
          max_eq_right (by norm_num : (-1:ℝ) ≤ 1),mem_Ioc] at h
        exact abs_le.mpr ⟨h.1.le,h.2⟩
      have he : |-d.v*x^2| ≤ 2 := by
        rw [abs_mul,abs_neg,abs_pow]
        exact (mul_le_mul hd (pow_le_one₀ (abs_nonneg _) hx) (by positivity)
          (by norm_num)).trans (by norm_num)
      rw [Real.norm_eq_abs,← sub_mul,abs_mul]
      exact (mul_le_mul (V.expB he) (bas_bnd n m hx) (abs_nonneg _)
        (by norm_num)).trans (by norm_num))
  · norm_num

def rawV (d : V) (n : ℕ) (m : Bool) : V :=
 ((approx d n m).restrict ((-2:V).below d && d.below 2)).blur 8000000000000000000000
   (raw d.v n m) (by
     intro h
     simp only [V.restrict,Bool.and_eq_true] at h
     have hd : |d.v| ≤ 2 := abs_le.mpr (by simpa using And.intro (V.le_of h.1.1) (V.le_of h.1.2))
     rw [abs_mul,abs_of_pos unitNpos]
     exact (mul_le_mul_of_nonneg_right (approx_bnd d n m hd) unitNpos.le).trans
       (by norm_num [unitN]))
@[simp] lemma rawV_v (d : V) (n : ℕ) (m : Bool) : (rawV d n m).v = raw d.v n m := rfl

def grid (n : ℕ) : V :=
 ⟨n,0,0,true,(n:ℝ)/unitN,by
   intro; rw [div_mul_cancel₀ _ unitNpos.ne']; simp⟩
def gridSpan (n r : ℕ) (x : ℝ) (h : x ∈ Icc (grid n).v (grid (n+r)).v) : V :=
 ⟨n,0,r,true,x,by
   intro
   change (n:ℝ)/unitN ≤ x ∧ x ≤ ((n+r:ℕ):ℝ)/unitN at h
   rw [div_le_iff₀ unitNpos, le_div_iff₀ unitNpos,Nat.cast_add] at h
   rw [Nat.cast_zero,sub_zero,abs_of_nonneg (sub_nonneg.mpr h.1)]
   linarith⟩
def dN : ℕ := 188021493519788981800000000000000000000000000000000
def dR : ℕ := 100000000000000000000000000000000
def dLo := grid dN
def dHi := grid (dN+dR)

def normJ (d : ℝ) := raw d 0 false
def zed (d : ℝ) := raw d 2 false / normJ d
def xsq (d : ℝ) := 1 - 2*zed d/(1-2*d*zed d)
def cross (d : ℝ) := (1-xsq d)*Real.exp (-d*xsq d)*(zed d+xsq d)-zed d
def normV (d : V) := (rawV d 0 false).tight
def zV (d : V) := (rawV d 2 false / normV d).tight
def xV (d : V) := (1 - 2*zV d/(1-2*d*zV d)).tight
def crossV (d : V) := (1-xV d)*V.exp (-d*xV d)*(zV d+xV d)-zV d
@[simp] lemma normV_v (d : V) : (normV d).v = normJ d.v := rfl
@[simp] lemma zV_v (d : V) : (zV d).v = zed d.v := by simp [zV,zed]
@[simp] lemma xV_v (d : V) : (xV d).v = xsq d.v := by simp [xV,xsq]
@[simp] lemma crossV_v (d : V) : (crossV d).v = cross d.v := by simp [crossV,cross]

def hardest {α : Type} [Nonempty α] (P : α → Prop) : α :=
 Classical.epsilon (fun a => ¬ P a)
lemma all_of_hardest {α : Type} [Nonempty α] (P : α → Prop)
    (h : P (hardest P)) : ∀ a, P a := by
  intro a
  by_contra hn
  exact (Classical.epsilon_spec (p:=fun a => ¬P a) ⟨a,hn⟩) h

lemma dLe : dLo.v ≤ dHi.v := V.le_of (a:=dLo) (b:=dHi) (by decide +kernel)
def Dints := Icc dLo.v dHi.v
instance : Nonempty (↥Dints) := ⟨⟨dLo.v,left_mem_Icc.mpr dLe⟩⟩
def dPick (z : ↥Dints) := gridSpan dN dR z.val z.property

lemma d_bounds : ∀ z : ↥Dints, 0 < normJ z.val ∧ 0 < 1-2*z.val*zed z.val := by
  apply all_of_hardest
  let z := hardest (fun z : ↥Dints => 0 < normJ z.val ∧ 0 < 1-2*z.val*zed z.val)
  have hp := V.pos_spec (a:=1-2*dPick z*zV (dPick z)) (by decide +kernel)
  refine ⟨V.pos_spec (a:=normV (dPick z)) (by decide +kernel),?_⟩
  simpa only [V.sub_v,V.one_v,V.mul_v,V.v2,zV_v,show (dPick z).v=z.val from rfl] using hp

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
lemma cross_cont : ContinuousOn cross (Icc dLo.v dHi.v) := by
  have he : ∀ i : ℕ, Continuous (fun x => raw x i false) := by
    intro i
    unfold raw
    apply continuous_parametric_intervalIntegral_of_continuous'
    simp only [Function.uncurry_def]
    apply Continuous.mul (by fun_prop)
    exact (bas_cont ..).comp continuous_snd
  have hn : ∀ d ∈ Icc dLo.v dHi.v, normJ d ≠ 0 := by
    exact fun d hd => (d_bounds ⟨d,hd⟩).1.ne'
  have hz : ContinuousOn zed (Icc dLo.v dHi.v) :=
    (he 2).continuousOn.div (he 0).continuousOn hn
  have hh : ∀ d ∈ Icc dLo.v dHi.v, 1-2*d*zed d ≠ 0 := by
    exact fun d hd => (d_bounds ⟨d,hd⟩).2.ne'
  have hx : ContinuousOn xsq (Icc dLo.v dHi.v) := by
    unfold xsq
    exact continuousOn_const.sub ((continuousOn_const.mul hz).div
      (continuousOn_const.sub ((continuousOn_const.mul continuousOn_id).mul hz)) hh)
  unfold cross
  fun_prop

/- Fixed enclosures for quantities reused in the finite computation. -/
def capRad : ℕ := 10000000000000000000000000000000000
def capVal (p q : ℕ) := (grid (Nat.mul p 100000000000000000000000000000000)) -
   grid (Nat.mul q 100000000000000000000000000000000)
def capOk (a : V) (p q : ℕ) :=
 ((capVal p q - grid capRad).below a && a.below (capVal p q + grid capRad))

set_option maxRecDepth 4000 in
def pin (a : V) (p q : ℕ) (h : capOk a p q) : V :=
  (capVal p q).blur capRad a.v (by
    intro _
    obtain ⟨h₁,h₂⟩ := (Bool.and_eq_true ..).mp h
    have e := V.le_of h₁
    have f := V.le_of h₂
    have he : (grid capRad).v = (capRad:ℝ)/unitN := rfl
    rw [V.sub_v,he] at e
    rw [V.add_v,he] at f
    rw [abs_mul,abs_of_pos unitNpos,← le_div_iff₀ unitNpos,abs_le]
    constructor <;> linarith)

def upTo (f : ℕ → Bool) : ℕ → Bool
 | 0 => true
 | n+1 => upTo f n && f n
lemma upTo_spec {f : ℕ → Bool} {n : ℕ} (h : upTo f n) {i : ℕ} (hi : i < n) : f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [upTo,Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with e|e
    · exact e.symm ▸ h.2
    exact ih h.1 e

lemma zero_exists : ∃ d ∈ Icc dLo.v dHi.v, cross d = 0 := by
  apply intermediate_value_Icc' dLe cross_cont
  have ha := V.pos_spec (a:=crossV dLo) (by decide +kernel)
  have hb := V.pos_spec (a:= -crossV dHi) (by decide +kernel)
  rw [V.neg_v,crossV_v] at hb
  rw [crossV_v] at ha
  exact ⟨neg_pos.mp hb |>.le,ha.le⟩

def D : V := gridSpan dN dR (Classical.choose zero_exists) (Classical.choose_spec zero_exists).1
lemma D_cross : cross D.v = 0 := (Classical.choose_spec zero_exists).2
def tN : ℕ := 68265369669765000000000000000000000000000000000000
def tR : ℕ := 5000000000000000000000000000000000000

lemma x_bounds : Real.sqrt (xsq D.v) ∈ Icc (grid tN).v (grid (tN+tR)).v := by
  have ha := V.lt_of (a:=(grid tN)^2) (b:=xV D) (by decide +kernel)
  have hb := V.lt_of (a:=xV D) (b:=(grid (tN+tR))^2) (by decide +kernel)
  simp only [xV_v,V.pow_v] at ha hb
  have hd := V.pos_spec (a:=grid tN) (by decide +kernel)
  have he := V.pos_spec (a:=grid (tN+tR)) (by decide +kernel)
  exact ⟨((Real.lt_sqrt hd.le).mpr ha).le,((Real.sqrt_lt' he).mpr hb).le⟩
def T : V := gridSpan tN tR _ x_bounds
def Z := pin (zV D) 133229220322002422 0 (by decide +kernel)
def W := ((T^2 + Z) / T).tight
def J := normV D

lemma sqT : T.v^2 = xsq D.v :=
  Real.sq_sqrt (by simpa only [xV_v] using (V.pos_spec (a:=xV D) (by decide +kernel)).le)
lemma eqW : W.v = (T.v^2+Z.v)/T.v := by simp only [W,V.tight_v,V.div_v,V.pow_v,V.add_v]
lemma d0 : 1.88 ≤ D.v := by
  have h := V.le_of (a:=188/100) (b:=D) (by decide +kernel)
  change (188:ℝ)/(100:ℝ) ≤ D.v at h
  linarith
lemma d1 : D.v ≤ 1.89 := by
  have h := V.le_of (a:=D) (b:=189/100) (by decide +kernel)
  change D.v ≤ (189:ℝ)/(100:ℝ) at h
  linarith
lemma zp : 0 < Z.v := V.pos_spec (a:=Z) (by decide +kernel)
lemma jp : 0 < J.v := V.pos_spec (a:=J) (by decide +kernel)
lemma tp : 0 < T.v := V.pos_spec (a:=T) (by decide +kernel)
lemma tw : T.v < W.v := V.lt_of (a:=T) (b:=W) (by decide +kernel)
lemma w1 : W.v < 1 := by
  simpa only [V.one_v] using V.lt_of (a:=W) (b:=1) (by decide +kernel)
lemma wp : 0 < W.v := tp.trans tw
lemma t1 : T.v < 1 := tw.trans w1
lemma dp : 0 < D.v := lt_of_lt_of_le (by norm_num) d0

lemma tz : (W.v-T.v)*T.v = Z.v := by
  rw [eqW]; field_simp [tp.ne']; ring

lemma sqTlt : 0 < 1-T.v^2 := by nlinarith [tp,t1]

lemma center1 : ker D.v T.v = 1-T.v/W.v := by
  have h := D_cross
  unfold cross at h
  rw [← sqT, ← zV_v] at h
  change (1-T.v^2) * Real.exp (-D.v*T.v^2) * (Z.v+T.v^2)-Z.v=0 at h
  rw [eqW,ker]
  have hp : 0 < T.v^2+Z.v := by have := zp; positivity
  rw [div_div_eq_mul_div]
  field_simp
  rw [neg_mul,mul_comm D.v] at h
  linarith

lemma center2 : 1/(W.v-T.v) = 2*T.v/(1-T.v^2)+2*D.v*T.v := by
  have h := sqT
  rw [xsq,← zV_v] at h
  change T.v^2 = 1 - 2*Z.v/(1-2*D.v*Z.v) at h
  have hb : 0 < 1-2*D.v*Z.v := by
    simpa only [V.sub_v,V.one_v,V.mul_v,V.v2] using
      V.pos_spec (a:=1-2*D*Z) (by decide +kernel)
  rw [eq_sub_iff_add_eq,add_comm,← eq_sub_iff_add_eq,div_eq_iff hb.ne'] at h
  have hs := sqTlt
  have hw := sub_pos.mpr tw
  field_simp
  rw [← tz] at h
  linarith

def sec (x : ℝ) := 1+2*D.v*(1-x^2) -
  D.v*((Real.exp (D.v*x^2)-1)/(D.v*x^2))

lemma sec_T : sec T.v = 0 := by
  have h := center1
  rw [ker,neg_mul,Real.exp_neg] at h
  have h' : Real.exp (D.v*T.v^2) = (1-T.v^2)*W.v/(W.v-T.v) := by
    rw [eq_div_iff (sub_pos.mpr tw).ne']
    have hw := wp
    field_simp at h
    rw [mul_comm D.v]
    exact h.symm
  unfold sec
  rw [h']
  have h2 := center2
  have hs := sqTlt
  have hw := sub_pos.mpr tw
  have ht := tp
  have hd := dp
  field_simp at h2 ⊢
  linear_combination -T.v * h2

lemma sec_anti {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : sec y ≤ sec x := by
  have hy := hx.trans_le hxy
  have hd := dp
  have hh := pow_le_pow_left₀ hx.le hxy 2
  have he := convexOn_exp.secant_mono (a:=0) (x:=D.v*x^2) (y:=D.v*y^2)
    (mem_univ _) (mem_univ _) (mem_univ _) (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hh hd.le)
  rw [Real.exp_zero,sub_zero,sub_zero] at he
  exact sub_le_sub (add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub_left hh _) (by positivity)))
     (mul_le_mul_of_nonneg_left he hd.le)

def lineSlope (x : ℝ) := (1-ker D.v x)/x
def lineDer (x : ℝ) := Real.exp (-D.v*x^2) * sec x

lemma line_hd {x : ℝ} (hx : 0 < x) : HasDerivAt lineSlope (lineDer x) x := by
  have h := hasDerivAt_pow 2 x
  have h₁ := (h.const_sub 1).mul (h.const_mul (-D.v)).exp
  have h₂ := (h₁.const_sub 1).div (hasDerivAt_id' x) hx.ne'
  convert! h₂ using 1
  unfold lineDer sec
  simp only [Pi.mul_apply,Nat.cast_ofNat,show 2-1=(1:ℕ) by rfl,pow_one,neg_mul,Real.exp_neg]
  have := dp
  field_simp
  ring

lemma line_le {x : ℝ} (hx : 0 < x) : lineSlope x ≤ lineSlope T.v := by
  have hc : ∀ a b : ℝ, 0 < a → ContinuousOn lineSlope (Icc a b) :=
    fun _ _ ha _ hh => (line_hd (ha.trans_le hh.1)).continuousAt.continuousWithinAt
  have ht := tp
  rcases le_total x T.v with h|h
  · have hm : MonotoneOn lineSlope (Icc x T.v) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc ..) (hc _ _ hx) (f':=lineDer)
      · exact fun t ht' => (line_hd (hx.trans_le (interior_subset ht').1)).hasDerivWithinAt
      intro t ht'
      have hi := interior_subset ht'
      exact mul_nonneg (Real.exp_pos _).le (sec_T ▸ sec_anti (hx.trans_le hi.1) hi.2)
    exact hm (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h
  have hm : AntitoneOn lineSlope (Icc T.v x) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc ..) (hc _ _ ht) (f':=lineDer)
    · exact fun t ht' => (line_hd (ht.trans_le (interior_subset ht').1)).hasDerivWithinAt
    intro t ht'
    have hi := interior_subset ht'
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ((sec_anti ht hi.1).trans_eq sec_T)
  exact hm (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h

lemma tent_ge (x : ℝ) (hx : 0 ≤ x) : 1-x/W.v ≤ ker D.v x := by
  rcases hx.eq_or_lt with h|h
  · simp [← h,ker]
  have hl := line_le h
  rw [lineSlope,lineSlope,center1,sub_sub_cancel,div_le_div_iff₀ h tp] at hl
  apply le_of_mul_le_mul_right _ tp
  linear_combination hl

lemma normJ_int (d : ℝ) : normJ d = ∫ x in (-1:ℝ)..1, ker d x := by
  unfold normJ raw
  apply intervalIntegral.integral_congr
  intro x _
  simp [bas,psi,ker,mul_comm]

def model : Set ℝ := {r | ∃ (c l u a h : ℝ),
    let f := fun x : ℝ => (1 - x^2) * Real.exp (-c*x^2)
    0 ≤ c ∧ -1 ≤ l ∧ l < u ∧ u ≤ 1 ∧ a ∈ Icc l u ∧ 0 < h ∧
    (∀ t ∈ Icc (0 : ℝ) 1, t*h ≤ f ((1-t)*l+t*a)) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, t*h ≤ f ((1-t)*u+t*a)) ∧
    r = ((u-l)*h/2)/(∫ x in (-1 : ℝ)..1, f x)}

lemma realized : W.v/J.v ∈ model := by
  refine ⟨D.v,-W.v,W.v,0,1,dp.le,neg_le_neg w1.le,by linarith [wp],w1.le,
    ⟨neg_nonpos.mpr wp.le,wp.le⟩,zero_lt_one,?_,?_,?_⟩
  · intro t ht
    have hh := tent_ge ((1-t)*W.v) (mul_nonneg (sub_nonneg.mpr ht.2) wp.le)
    rw [mul_div_cancel_right₀ _ wp.ne',sub_sub_cancel] at hh
    simp only [mul_zero,add_zero,mul_one,mul_neg,neg_sq]
    exact hh
  · intro t ht
    have hh := tent_ge ((1-t)*W.v) (mul_nonneg (sub_nonneg.mpr ht.2) wp.le)
    rw [mul_div_cancel_right₀ _ wp.ne',sub_sub_cancel] at hh
    simpa only [ker,mul_zero,add_zero,mul_one] using hh
  · change W.v/normJ D.v = ((W.v- -W.v)*1/2)/(∫ x in (-1:ℝ)..1, ker D.v x)
    rw [normJ_int]; ring

theorem enclose_value : (895530951208:ℝ)/10^12 < W.v/J.v ∧
    W.v/J.v < (895530951210:ℝ)/10^12 := by
  have ha := V.lt_of (a:=V.num 895530951208/(V.num 10)^12) (b:=W/J) (by decide +kernel)
  have hb := V.lt_of (b:=V.num 895530951210/(V.num 10)^12) (a:=W/J) (by decide +kernel)
  simpa only [V.div_v,V.pow_v,V.num_v,Nat.cast_ofNat] using And.intro ha hb

end Lobe.Dual
end
