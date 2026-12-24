module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.LobeTriangles.Gaussian

-- Reorganized for Lean 4.35.0. See NOTICE for sources and credits.

@[expose] public section

noncomputable section
namespace Lobe.Dual
open Set Real Polynomial MeasureTheory
open scoped Interval Topology
open intervalIntegral

/-! The logarithm test. Each slope contributes the same scalar inequality.
Use a chord for the integrated remainder and a supporting line for each node. -/

def remL (z : ℝ) (n : ℕ) := ∫ r : ℝ in 0..1, r^n/(1+z*r)

lemma aff_pos {z r : ℝ} (hz : -1 < z) (hr : r ∈ Icc (0:ℝ) 1) : 0 < 1+z*r := by
  rcases hr.1.eq_or_lt with h|h
  · simp [← h]
  linarith [mul_lt_mul_of_pos_right hz h,hr.2]

lemma rem_int {z : ℝ} (hz : -1 < z) (n : ℕ) :
    IntervalIntegrable (fun r => r^n/(1+z*r)) volume (0:ℝ) 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le zero_le_one]
  exact ContinuousOn.div (by fun_prop) (by fun_prop) (fun r hr => (aff_pos hz hr).ne')

lemma rem_zero {z : ℝ} (hz : -1 < z) : Real.log (1+z) = z * remL z 0 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun r : ℝ => Real.log (1+z*r)) (by
      rw [uIcc_of_le zero_le_one]
      intro r hr
      simpa [div_eq_mul_inv] using
        (((hasDerivAt_id' r).const_mul z).const_add 1).log (aff_pos hz hr).ne')
    ((rem_int hz 0).const_mul z)
  rw [intervalIntegral.integral_const_mul] at h
  simpa [remL] using h.symm

lemma rem_step {z : ℝ} (hz : -1 < z) (n : ℕ) :
    remL z n = 1/((n:ℝ)+1)-z*remL z (n+1) := by
  have he : (∫ r : ℝ in 0..1, r^n) = 1/((n:ℝ)+1) := by simp [integral_pow]
  rw [← he,remL,remL,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (by exact Continuous.intervalIntegrable (by fun_prop) _ _)
      ((rem_int hz _).const_mul z)]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro r hr
  dsimp
  have hp := aff_pos hz hr
  rw [pow_succ]
  field_simp
  ring

def first7 (z : ℝ) := z-z^2/2+z^3/3-z^4/4+z^5/5-z^6/6+z^7/7

lemma log7 {z : ℝ} (hz : -1 < z) :
    Real.log (1+z) = first7 z - z^8 * remL z 7 := by
  rw [rem_zero hz,rem_step hz 0,rem_step hz 1,rem_step hz 2,rem_step hz 3,rem_step hz 4,
    rem_step hz 5,rem_step hz 6,first7]
  push_cast
  ring

lemma scale_gt {z t : ℝ} (hz : -1 < z) (ht : t ∈ Icc (0:ℝ) 1) :
    -1 < t*z := by linarith [aff_pos hz ht]

lemma rem_chord {z t : ℝ} (hz : -1 < z) (ht : t ∈ Icc (0:ℝ) 1) :
    remL (t*z) 7 ≤ (1-t)/8 + t*remL z 7 := by
  have he : (∫ r : ℝ in 0..1, r^7) = 1/8 := by norm_num [integral_pow]
  have hp : IntervalIntegrable (fun r : ℝ => r^7) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [div_eq_mul_one_div (1-t), ← he, remL,remL,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      (hp.const_mul (1-t)) ((rem_int hz _).const_mul t)]
  apply intervalIntegral.integral_mono_on zero_le_one (rem_int (scale_gt hz ht) 7)
    ((hp.const_mul (1-t)).add ((rem_int hz _).const_mul t))
  intro r hr
  have h1 := aff_pos hz hr
  have h2 := aff_pos (scale_gt hz ht) hr
  have h3 := hr.1
  have h4 := ht.1
  have h5 := sub_nonneg.mpr ht.2

  rw [← mul_div_assoc,add_div' _ _ _ h1.ne',div_le_div_iff₀ h2 h1]
  nlinarith only [show 0 ≤ t*(1-t)*z^2*r^9 by positivity]

lemma rem_tan {z a : ℝ} (hz : -1 < z) (ha : -1 < a) :
    ((1+2*a)/8-z/9)/(1+a)^2 ≤ remL z 7 := by
  have he : (∫ r : ℝ in 0..1, r^7) = 1/8 := by norm_num [integral_pow]
  have hf : (∫ r : ℝ in 0..1, r^8) = 1/9 := by norm_num [integral_pow]
  have hp (n : ℕ) : IntervalIntegrable (fun r : ℝ => r^n) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hm := intervalIntegral.integral_mono_on zero_le_one
    (((hp 7).const_mul (1+2*a)).sub ((hp 8).const_mul z))
    ((rem_int hz 7).mul_const ((1+a)^2)) (by
      intro r hr
      have h1 := aff_pos hz hr
      have h2 := hr.1

      rw [div_mul_eq_mul_div,le_div_iff₀ h1]
      nlinarith only [mul_nonneg (pow_nonneg h2 7) (sq_nonneg (z*r-a))])
  rw [intervalIntegral.integral_sub ((hp 7).const_mul _) ((hp 8).const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_mul_const,he,hf] at hm
  rw [div_le_iff₀ (sq_pos_of_pos (by linarith))]
  unfold remL
  linarith

def lowLog (t z : ℝ) := first7 (t*z) - (t*z)^8/8 +
  t^9 * (Real.log (1+z) - first7 z + z^8/8)
def topLog (t z : ℝ) := first7 (t*z) -
   (t*z)^8 * (((1+2*(3*z/4))/8-t*z/9)/(1+3*z/4)^2)

lemma lowLog_le {z t : ℝ} (hz : -1 < z) (ht : t ∈ Icc (0:ℝ) 1) :
    lowLog t z ≤ Real.log (1+t*z) := by
  rw [lowLog,log7 hz,log7 (scale_gt hz ht)]
  linear_combination (t*z)^8 * rem_chord hz ht

lemma le_topLog {z t : ℝ} (hz : -1 < z) (ht : t ∈ Icc (0:ℝ) 1) :
    Real.log (1+t*z) ≤ topLog t z := by
  rw [topLog,log7 (scale_gt hz ht)]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left
    (rem_tan (scale_gt hz ht) (by linarith)) (by positivity)) _

/-! We extend integration linearly to simplify algebraic expansions. Every use
of an order inequality is on integrable functions, on which the extension is
the ordinary integral. -/
def spaceI : Submodule ℝ (ℝ → ℝ) where
  carrier := {f | IntervalIntegrable f volume (-1:ℝ) 1}
  zero_mem' := intervalIntegrable_const
  add_mem' := fun hf hg => IntervalIntegrable.add hf hg
  smul_mem' := fun r _ hf => IntervalIntegrable.smul hf r

def onI : spaceI →ₗ[ℝ] ℝ where
  toFun f := ∫ x in (-1:ℝ)..1, f.val x
  map_add' f g := intervalIntegral.integral_add f.property g.property
  map_smul' r f := intervalIntegral.integral_const_mul r f.val

def linI := Classical.choose (LinearMap.exists_extend onI)
lemma linI_eq {f : ℝ → ℝ} (hf : IntervalIntegrable f volume (-1) 1) :
    linI f = ∫ x in (-1:ℝ)..1, f x :=
  DFunLike.congr_fun (Classical.choose_spec (LinearMap.exists_extend onI)) (⟨f,hf⟩ : spaceI)

lemma linI_mono {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume (-1) 1)
    (hg : IntervalIntegrable g volume (-1) 1) (h : ∀ x ∈ Ioo (-1:ℝ) 1, f x ≤ g x) :
    linI f ≤ linI g := by
  rw [linI_eq hf,linI_eq hg]
  exact intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num) hf hg h

def av (f : ℝ → ℝ) := linI (fun x => ker D.v x * f x) / J.v
lemma av_add (f g : ℝ → ℝ) : av (fun x => f x + g x) = av f + av g := by
  have e : (fun x => ker D.v x * (f x + g x)) =
      (fun x => ker D.v x*f x) + (fun x => ker D.v x*g x) := by ext; simp [mul_add]
  rw [av,av,av,e,map_add,add_div]

lemma av_sub (f g : ℝ → ℝ) : av (fun x => f x - g x) = av f - av g := by
  have e : (fun x => ker D.v x * (f x - g x)) =
      (fun x => ker D.v x*f x) - (fun x => ker D.v x*g x) := by ext; simp [mul_sub]
  rw [av,av,av,e,map_sub,sub_div]

lemma av_mul (a : ℝ) (f : ℝ → ℝ) : av (fun x => a*f x) = a*av f := by
  have e : (fun x => ker D.v x * (a*f x)) =
      a • (fun x => ker D.v x*f x) := by ext; simp [mul_left_comm]
  rw [av,av,e,map_smul,smul_eq_mul,mul_div_assoc]

lemma av_one : av (fun _ => 1) = 1 := by
  simp only [av,mul_one]
  rw [linI_eq ((ker_cont _).intervalIntegrable _ _),← normJ_int]
  exact div_self jp.ne'

lemma av_const (c : ℝ) : av (fun _ => c) = c := by
  simpa only [mul_one,av_one] using av_mul c (fun _ => 1)

lemma av_mono {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume (-1) 1)
    (hg : IntervalIntegrable g volume (-1) 1)
    (h : ∀ x ∈ Ioo (-1:ℝ) 1, f x ≤ g x) : av f ≤ av g := by
  apply div_le_div_of_nonneg_right _ jp.le
  apply linI_mono (hf.continuousOn_mul (ker_cont D.v).continuousOn)
    (hg.continuousOn_mul (ker_cont D.v).continuousOn)
  intro x hx
  apply mul_le_mul_of_nonneg_left (h x hx)
  exact mul_nonneg (by nlinarith [hx.1,hx.2]) (Real.exp_pos _).le

def lg (t x : ℝ) := Real.log (1+t*x)
lemma lg_int (t : ℝ) : IntervalIntegrable (lg t) volume (-1) 1 := by
  exact (show AnalyticOnNhd ℝ (fun x : ℝ => 1+t*x) [[(-1:ℝ),1]] by
    exact analyticOnNhd_const.add (analyticOnNhd_const.mul analyticOnNhd_id)).meromorphicOn.intervalIntegrable_log

def tabm : ℕ → ℕ × ℕ
 | 0 => (1000000000000000000,0)
 | 1 => (0,0)
 | 2 => (133229220322002422,0)
 | 3 => (0,0)
 | 4 => (44448439960088569,0)
 | 5 => (0,0)
 | 6 => (20900977489775919,0)
 | 7 => (0,0)
 | 8 => (11823982686288976,0)
 | 9 => (0,0)
 | 10 => (7504520965402489,0)
 | 11 => (0,0)
 | 12 => (5149186088372531,0)
 | 13 => (0,0)
 | 14 => (3736597773494492,0)
 | _ => (0,0)

def datam (i : ℕ) : V := (rawV D i false / J).tight
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 4000 in
lemma capsm : upTo (fun i => capOk (datam i) (tabm i).1 (tabm i).2) 15 := by
  decide +kernel
def am (i : ℕ) : V :=
 if h : i < 15 then pin (datam i) (tabm i).1 (tabm i).2 (upTo_spec capsm h)
 else datam i
lemma am_v (i : ℕ) : (am i).v = (rawV D i false / J).tight.v := by
  unfold am; split <;> rfl

def tabl : ℕ → ℕ × ℕ
 | 0 => (0,84908726218725604)
 | 1 => (156314612258786008,0)
 | 2 => (0,32035604278231221)
 | 3 => (56660699307228963,0)
 | 4 => (0,16622492706635358)
 | 5 => (28500554683908159,0)
 | 6 => (0,10187642255405444)
 | _ => (0,0)

def datal (i : ℕ) : V := (rawV D i true / J).tight
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 4000 in
lemma capsl : upTo (fun i => capOk (datal i) (tabl i).1 (tabl i).2) 7 := by
  decide +kernel
def al (i : ℕ) : V :=
 if h : i < 7 then pin (datal i) (tabl i).1 (tabl i).2 (upTo_spec capsl h)
 else datal i
lemma al_v (i : ℕ) : (al i).v = (rawV D i true / J).tight.v := by
  unfold al; split <;> rfl

lemma av_raw (n : ℕ) (m : Bool) :
    av (fun x => x^n*psi m x) = raw D.v n m / J.v := by
  rw [av,linI_eq ((bareV_int n m).continuousOn_mul (ker_cont _).continuousOn)]
  unfold raw
  congr 1
  apply intervalIntegral.integral_congr
  intro x _
  simp only [ker,bas]
  ring

lemma am_eq (n : ℕ) : (am n).v = av (fun x => x^n) := by
  simpa only [am_v,V.tight_v,V.div_v,rawV_v,psi,Bool.false_eq_true,ite_false,mul_one] using
    (av_raw n false).symm
lemma al_eq (n : ℕ) : (al n).v = av (fun x => x^n*Real.log (1+x)) := by
  simpa only [al_v,V.tight_v,V.div_v,rawV_v,psi,ite_true] using (av_raw n true).symm

lemma av_reflect (f : ℝ → ℝ) (hf : IntervalIntegrable f volume (-1) 1)
    (hg : IntervalIntegrable (fun x => f (-x)) volume (-1) 1) :
    av (fun x => f (-x)) = av f := by
  rw [av,av,linI_eq (hg.continuousOn_mul (ker_cont _).continuousOn),
    linI_eq (hf.continuousOn_mul (ker_cont _).continuousOn)]
  have he := intervalIntegral.integral_comp_neg (a:=(-1:ℝ)) (b:=1) (fun x => ker D.v x * f x)
  simpa only [neg_neg,ker,neg_sq] using congrArg (fun x : ℝ => x/J.v) he

lemma als_eq (s : V) (hs : s.v=1 ∨ s.v= -1) (n : ℕ) :
    (s^n * al n).v = av (fun x => x^n * lg s.v x) := by
  rw [V.mul_v,V.pow_v,al_eq]
  rcases hs with h|h
  · simp only [h,one_pow,one_mul,lg]
  rw [h,← av_mul]
  have hf := (lg_int (-1)).continuousOn_mul (show ContinuousOn (fun x : ℝ => x^n)
    [[(-1:ℝ),1]] by fun_prop)
  apply Eq.trans _ (av_reflect _ hf (by
    simp only [lg,neg_mul,one_mul,neg_neg]
    exact intLog.continuousOn_mul (by fun_prop)))
  congr 1
  funext x
  simp [lg,← mul_assoc,← mul_pow]

lemma am0 : (am 0).v = 1 := by simp [am_eq,av_one]
lemma am2 : (am 2).v = Z.v := rfl
lemma am_odd (n : ℕ) (h : Odd n) : (am n).v = 0 := by
  have he := av_reflect (fun x : ℝ => x^n)
    (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)
  simp only [h.neg_pow] at he
  rw [show (fun x : ℝ => -(x^n)) = fun x => (-1:ℝ)*x^n by ext; simp,
    av_mul] at he
  rw [am_eq]; linarith

structure Trial where
  a : V
  b : V
  c : V
  d : V

namespace Trial
def val (p : Trial) (x : ℝ) := p.a.v+p.b.v*x+p.c.v*x^2+p.d.v*x^3
lemma cont (p : Trial) : Continuous p.val := by unfold val; fun_prop
def act (p : Trial) (u : ℕ → V) (i : ℕ) : V :=
  p.a*u i+p.b*u (i+1)+p.c*u (i+2)+p.d*u (i+3)
def lin (p : Trial) (f : ℝ → ℝ) := av (fun x => p.val x^2*f x)
def mom (p : Trial) (i : ℕ) := p.act (p.act am) i
def ml (p : Trial) (s : V) := p.act (p.act (fun i => s^i*al i)) 0
def N (p : Trial) := p.mom 0
def M (p : Trial) := p.mom 1
def cost (p : Trial) := 2*(p.act am 0)-2/3*(p.act p.mom 0)-4/3

lemma act_eq (p : Trial) (u : ℕ → V) (f : ℝ → ℝ)
    (hu : ∀ i, (u i).v = av (fun x => x^i*f x)) (i : ℕ) :
    (p.act u i).v = av (fun x => x^i*(p.val x*f x)) := by
  simp only [act,V.add_v,V.mul_v,hu,← av_mul,← av_add]
  congr 1
  ext x
  unfold val; simp only [pow_add]; ring

lemma act1 (p : Trial) (i : ℕ) :
    (p.act am i).v = av (fun x => x^i*p.val x) := by
  simpa only [mul_one] using act_eq p am (fun _ => 1) (by simp [am_eq]) i
lemma mom_eq (p : Trial) (i : ℕ) :
    (p.mom i).v = p.lin (fun x => x^i) := by
  rw [mom,act_eq _ _ _ (act1 p),lin]
  congr 1
  ext; ring
lemma ml_eq (p : Trial) (s : V) (hs : s.v=1 ∨ s.v= -1) :
    (p.ml s).v = p.lin (lg s.v) := by
  rw [ml,act_eq _ _ _ (act_eq p _ _ (als_eq s hs)),lin]
  congr 1; ext; ring
lemma N_eq (p : Trial) : p.N.v = p.lin (fun _ => 1) := by simp [N,mom_eq]
lemma M_eq (p : Trial) : p.M.v = p.lin (fun x => x) := by simp [M,mom_eq]

lemma lin_add (p : Trial) (f g : ℝ → ℝ) :
    p.lin (fun x => f x + g x) = p.lin f + p.lin g := by
  simp only [lin,mul_add,av_add]
lemma lin_sub (p : Trial) (f g : ℝ → ℝ) :
    p.lin (fun x => f x - g x) = p.lin f - p.lin g := by
  simp only [lin,mul_sub,av_sub]
lemma lin_mul (p : Trial) (c : ℝ) (f : ℝ → ℝ) :
    p.lin (fun x => c*f x) = c*p.lin f := by
  rw [lin,lin,← av_mul]; congr 1; ext; ring
lemma lin_const (p : Trial) (c : ℝ) : p.lin (fun _ => c) = c*p.N.v := by
  simpa only [mul_one,N_eq] using p.lin_mul c (fun _ => 1)
lemma lin_mono (p : Trial) {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume (-1) 1)
    (hg : IntervalIntegrable g volume (-1) 1)
    (h : ∀ x ∈ Ioo (-1:ℝ) 1, f x ≤ g x) : p.lin f ≤ p.lin g := by
  exact av_mono (hf.continuousOn_mul (p.cont.pow 2).continuousOn)
    (hg.continuousOn_mul (p.cont.pow 2).continuousOn)
    (fun x hx => mul_le_mul_of_nonneg_left (h x hx) (sq_nonneg _))

lemma cost_eq (p : Trial) : p.cost.v =
    av (fun x => 2*p.val x-(2/3)*p.val x^3 - 4/3) := by
  have he : ∀ i, (p.mom i).v = av (fun x => x^i*p.val x^2) := by
    intro i; rw [mom_eq,lin]; congr 1; ext; ring
  simp only [cost,V.sub_v,V.mul_v,V.div_v,V.v2,V.v3,V.v4,
    act1,act_eq _ _ _ he,pow_zero,one_mul,av_sub,av_mul,av_const]
  simp only [show ∀ x : ℝ, x * x^2 = x^3 by intro x; ring]

end Trial

def errD (x : ℝ) := 2*(x^2-1)-4*x*Real.log x
def errH (x : ℝ) := 2/3*x^3+x^2-2*x+1/3-2*x^2*Real.log x

lemma errD_inc : MonotoneOn errD (Ioi 0) := by
  have hd : ∀ x > (0:ℝ), HasDerivAt errD (4*(x-1-Real.log x)) x := by
    intro x hx
    have h := (((hasDerivAt_pow 2 x).sub_const 1).const_mul 2).sub
      (((hasDerivAt_id' x).const_mul 4).mul (Real.hasDerivAt_log hx.ne'))
    convert! h using 1
    norm_num
    field_simp
    ring
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi _)
    (fun _ hx => (hd _ hx).continuousAt.continuousWithinAt)
    (f':=fun x => 4*(x-1-Real.log x))
  · exact fun _ hx => (hd _ (interior_subset hx)).hasDerivWithinAt
  · intro x hx
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.log_le_sub_one_of_pos (interior_subset hx)))

lemma errH_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ errH x := by
  have hd : ∀ t > (0:ℝ), HasDerivAt errH (errD t) t := by
    intro t ht
    have ha := ((((((hasDerivAt_pow 3 t).const_mul (2/3)).add (hasDerivAt_pow 2 t)).sub
        ((hasDerivAt_id' t).const_mul 2)).add_const (1/3))).sub
        (((hasDerivAt_pow 2 t).const_mul 2).mul (Real.hasDerivAt_log ht.ne'))
    convert! ha using 1
    unfold errD
    norm_num
    field_simp
    ring
  have e1 : errD 1 = 0 := by norm_num [errD]
  have e2 : errH 1 = 0 := by norm_num [errH]
  have h1 : (1:ℝ) ∈ Ioi (0:ℝ) := by norm_num
  rw [← e2]
  rcases le_total 1 x with h|h
  · have hm : MonotoneOn errH (Ici 1) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
        (fun _ hi => (hd _ (zero_lt_one.trans_le hi)).continuousAt.continuousWithinAt)
        (f':=errD)
      · exact fun _ hi => (hd _ (zero_lt_one.trans_le (interior_subset hi))).hasDerivWithinAt
      · exact fun _ hi => e1.ge.trans
          (errD_inc h1 (zero_lt_one.trans_le (interior_subset hi)) (interior_subset hi))
    exact hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr h) h
  have hm : AntitoneOn errH (Icc x 1) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc ..)
      (fun _ hi => (hd _ (hx.trans_le hi.1)).continuousAt.continuousWithinAt) (f':=errD)
    · exact fun _ hi => (hd _ (hx.trans_le (interior_subset hi).1)).hasDerivWithinAt
    · exact fun _ hi => (errD_inc (hx.trans_le (interior_subset hi).1) h1 (interior_subset hi).2).trans_eq e1
  exact hm (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h

lemma entropy {x t : ℝ} (hx : -1 ≤ x) (ht : 0 < t) :
    1+(2*x-(2/3)*x^3-4/3) + x^2*Real.log t ≤ t := by
  rcases le_or_gt x 0 with h|h
  · have h1 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos ht) (sq_nonneg x)
    have h2 : x^2 ≤ 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h2 ht.le, mul_le_mul_of_nonpos_right h2 h,
      sq_nonneg x]
  have ha := errH_nonneg h
  unfold errH at ha
  have hh := mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos
    (div_pos ht (sq_pos_of_pos h))) (sq_nonneg x)
  rw [Real.log_div ht.ne' (sq_pos_of_pos h).ne',Real.log_pow,sub_mul,sub_mul,div_mul_cancel₀ _ (sq_pos_of_pos h).ne'] at hh
  push_cast at hh
  linarith

end Lobe.Dual
end
