module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.LobeTriangles.Cover

-- Reorganized for Lean 4.35.0. See NOTICE for sources and credits.

@[expose] public section

noncomputable section
namespace Lobe.Dual
open Set Real Polynomial MeasureTheory
open scoped Interval Topology
open intervalIntegral

/-! The central box contains equality. Taylor bounds with remainders
reduce the gain here to a positive quadratic form in three variables:
change of half-width, translation of the base, position of the vertex. -/
namespace Center

def top (z : ℝ) := 1/6 + 1/3/(1+z)
def bot (z : ℝ) := 1/(2+4*z/3)

lemma log_split {z : ℝ} (h : -1 < z) : log (1+z) = z-z^2*remL z 1 := by
  rw [rem_zero h,rem_step h 0]
  push_cast
  ring

lemma log_low {z : ℝ} (hz : -1 < z) : z - top z*z^2 ≤ log (1+z) := by
  have he : (∫ r : ℝ in 0..1, r) = 1/2 := by simp
  have hf : (∫ r : ℝ in 0..1, r^2) = 1/3 := by norm_num [integral_pow]
  have h1 : IntervalIntegrable (fun r : ℝ => r) volume 0 1 :=
    continuous_id.intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun r : ℝ => r^2) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have ha : 0 < 1+z := by linarith
  have hm := intervalIntegral.integral_mono_on zero_le_one (rem_int hz 1)
    (h1.sub (h2.mul_const (z/(1+z)))) (by
      intro r hr
      have h := aff_pos hz hr
      rw [pow_one,div_le_iff₀ h]
      field_simp
      nlinarith only [mul_nonneg (sq_nonneg (z*r)) (sub_nonneg.mpr hr.2)])
  rw [intervalIntegral.integral_sub h1 (h2.mul_const _),intervalIntegral.integral_mul_const,
    he,hf] at hm
  have hp : remL z 1 ≤ top z := hm.trans (le_of_eq (by unfold top; field_simp; ring))
  rw [log_split hz,mul_comm (top z)]
  exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_left hp (sq_nonneg _))

lemma log_high {z : ℝ} (hz : -1 < z) : log (1+z) ≤ z - bot z*z^2 := by
  have he : (∫ r : ℝ in 0..1, r) = 1/2 := by simp
  have hf : (∫ r : ℝ in 0..1, r^2) = 1/3 := by norm_num [integral_pow]
  have h1 : IntervalIntegrable (fun r : ℝ => r) volume 0 1 :=
    continuous_id.intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun r : ℝ => r^2) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  let a := 2*z/3
  have ha : 0 < 1+a := by unfold a; linarith
  have hm := intervalIntegral.integral_mono_on zero_le_one
    ((h1.const_mul (1+2*a)).sub (h2.const_mul z))
    ((rem_int hz 1).mul_const ((1+a)^2)) (by
      intro r hr
      have h := aff_pos hz hr
      rw [pow_one,div_mul_eq_mul_div,le_div_iff₀ h]
      nlinarith only [mul_nonneg hr.1 (sq_nonneg (z*r-a))])
  rw [intervalIntegral.integral_sub (h1.const_mul _) (h2.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_mul_const,he,hf] at hm
  have hp : bot z ≤ remL z 1 := by
    rw [← div_le_iff₀ (sq_pos_of_pos ha)] at hm
    refine le_trans (le_of_eq ?_) hm
    have hb : 0 < 2+4*z/3 := by linarith
    rw [bot,div_eq_div_iff hb.ne' (sq_pos_of_pos ha).ne']
    unfold a; ring
  rw [log_split hz,mul_comm (bot z)]
  exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_left hp (sq_nonneg _))

def linearPart (h y : ℝ) := -h*(T.v/W.v/(W.v-T.v))-y/W.v

def weightF (f : ℝ) :=
  D.v+bot (-f/(1+T.v))/(1+T.v)^2+bot (f/(1-T.v))/(1-T.v)^2

def second (f h y : ℝ) :=
    -top ((f-h)/(W.v-T.v))/(W.v-T.v)^2*(f-h)^2 +
    bot ((y-h)/W.v)/W.v^2*(y-h)^2 + weightF f*f^2

def free (l : ℝ) := D.v*l^2-lg 1 l-lg (-1) l
lemma free_neg (l : ℝ) : free (-l) = free l := by simp [free,lg]; ring
lemma free_low {y : ℝ} (hy : y ∈ Ioo (-1:ℝ) 1) :
    (1+D.v)*y^2 ≤ free y := by
  have ha : 0 < 1+y := by linarith [hy.1]
  have hb : 0 < 1-y := by linarith [hy.2]
  have he := Real.log_le_sub_one_of_pos (mul_pos ha hb)
  rw [Real.log_mul ha.ne' hb.ne'] at he
  simp only [free,lg,one_mul,neg_one_mul,← sub_eq_add_neg]
  linarith

lemma atContact : log (W.v-T.v) - log W.v + D.v*T.v^2 -
    log (1-T.v) - log (1+T.v) = 0 := by
  have h : 0 < 1-T.v := sub_pos.mpr t1
  have k : 0 < 1+T.v := by linarith [tp]
  have he := congrArg Real.log center1
  rw [ker,show 1-T.v^2=(1-T.v)*(1+T.v) by ring,
    Real.log_mul (mul_pos h k).ne' (Real.exp_pos _).ne',Real.log_mul h.ne' k.ne',
    Real.log_exp,show 1-T.v/W.v = (W.v-T.v)/W.v by field_simp [wp.ne'],
    Real.log_div (sub_pos.mpr tw).ne' wp.ne'] at he
  linarith

lemma inc {u v : ℝ} (hu : 0 < u) (h : 0 < u+v) :
    -1 < v/u ∧ log (u+v) = log u + log (1+v/u) := by
  have hv : 0 < (u+v)/u := div_pos h hu
  rw [add_div,div_self hu.ne'] at hv
  refine ⟨by linarith,?_⟩
  rw [← Real.log_mul hu.ne' hv.ne',mul_add,mul_one,mul_div_cancel₀ _ hu.ne']

lemma contact (f h y : ℝ) (hl : -T.v+f ∈ Ioo (-1:ℝ) 1)
    (hs : -W.v+h < -T.v+f) (hy : -W.v+h < y) :
    linearPart h y + second f h y ≤ log ((-T.v+f)-(-W.v+h)) -
      log (y-(-W.v+h)) + free (-T.v+f) := by
  have ht := sub_pos.mpr tw
  have hw := wp
  have hm := sub_pos.mpr t1
  have hp : 0 < 1+T.v := by linarith [tp]
  obtain ⟨h₁,e₁⟩ := inc (v:=f-h) ht (by linarith)
  obtain ⟨h₂,e₂⟩ := inc (v:=y-h) hw (by linarith)
  obtain ⟨h₃,e₃⟩ := inc (v:=f) hm (by linarith [hl.1])
  obtain ⟨h₄,e₄⟩ := inc (v:=-f) hp (by linarith [hl.2])
  have lin : (f-h)/(W.v-T.v)-(y-h)/W.v - 2*D.v*T.v*f - f/(1-T.v) - -f/(1+T.v) =
      linearPart h y := by
    have he := center2
    rw [show 1-T.v^2=(1-T.v)*(1+T.v) by ring] at he
    unfold linearPart
    field_simp at he ⊢
    linear_combination W.v*f*he
  simp only [free,lg,one_mul,neg_one_mul]
  rw [show -T.v+f-(-W.v+h) = W.v-T.v+(f-h) by ring,
    show y-(-W.v+h) = W.v+(y-h) by ring,show 1+(-T.v+f) = 1-T.v+f by ring,
    show 1+ -(-T.v+f)=1+T.v+ -f by ring,e₁,e₂,e₃,e₄]
  unfold second weightF
  simp only [div_eq_mul_inv,← inv_pow]
  have e := atContact
  have a := log_low h₁
  have b := log_high h₂
  have c := log_high h₃
  have d := log_high h₄
  simp only [div_eq_mul_inv] at lin a b c d
  linear_combination a+b+c+d-e-lin

/- Matching the first moment and allowing a quadratic correction to
the second. The residual in the cubic moment is g. -/
def cubic (b : Rule) :=
 (b.p.mom 3).v-(b.l.v+b.r.v+b.c.v)*(b.p.mom 2).v+
   (b.l.v*b.r.v+(b.l.v+b.r.v)*b.c.v)*b.p.M.v-b.l.v*b.r.v*b.c.v*b.p.N.v

structure Fits (b : Rule) (g : V) : Prop where
  center : b.y.v = b.c.v
  mass : b.u.v+b.v.v+b.e.v = b.p.N.v
  mean : b.mean
  moment : b.u.v*b.l.v^2+b.v.v*b.r.v^2+b.e.v*b.c.v^2 = (b.p.mom 2).v+14*g.v^2
  diff : g.v = cubic b

lemma fit {b : Rule} {g : V} (hc : b.y.v = b.c.v)
    (hn : b.u.v+b.v.v+b.e.v = b.p.N.v)
    (hlr : b.l.v < b.r.v)
    (hu : b.u.v*((b.c.v-b.l.v)*(b.r.v-b.l.v)) =
      (b.p.mom 2).v+14*g.v^2-(b.r.v+b.c.v)*b.p.M.v+b.r.v*b.c.v*b.p.N.v)
    (hv : b.v.v*((b.r.v-b.c.v)*(b.r.v-b.l.v)) =
      (b.p.mom 2).v+14*g.v^2-(b.l.v+b.c.v)*b.p.M.v+b.l.v*b.c.v*b.p.N.v)
    (hg : g.v = cubic b) : Fits b g := by
  have hm : b.u.v*b.l.v + b.v.v*b.r.v + b.e.v*b.c.v = b.p.M.v := by
    apply mul_left_cancel₀ (sub_pos.mpr hlr).ne'
    linear_combination hv-hu+(b.r.v-b.l.v)*b.c.v*hn
  refine ⟨hc,hn,by unfold Rule.mean; rw [hc,hm],?_,hg⟩
  linear_combination hu+(b.r.v+b.c.v)*hm-b.r.v*b.c.v*hn

lemma Fits.third {b : Rule} {g : V} (h : Fits b g) :
    b.u.v*b.l.v^3 + b.v.v*b.r.v^3 + b.e.v*b.c.v^3 =
    (b.p.mom 3).v + (b.l.v+b.r.v+b.c.v)*14*g.v^2 - g.v := by
  have he := h.diff
  have hm := h.mean
  rw [Rule.mean,h.center] at hm
  unfold cubic at he
  linear_combination he+(b.l.v+b.r.v+b.c.v)*h.moment -
    (b.l.v*b.r.v+(b.l.v+b.r.v)*b.c.v)*hm+b.l.v*b.r.v*b.c.v*h.mass

@[simp] lemma n14 : (14:V).v = 14 := Nat.cast_ofNat
@[simp] lemma n28 : (28:V).v = 28 := Nat.cast_ofNat

def tilt (b : Rule) (g s : V) := s*(1/3+14*g*(b.c/6-(b.l+b.r)/3))

lemma Fits.first {b : Rule} {g s : V} (h : Fits b g) (hs : s.v=1 ∨ s.v= -1) :
    (b.d2 s).v = 7*g.v^2 ∧ (b.d3 s).v = g.v*(tilt b g s).v := by
  simp only [Rule.d2,Rule.d3,Rule.diff,Rule.signedQ,Rule.node,signedM,tilt,V.add_v,V.sub_v,
    V.mul_v,V.div_v,V.pow_v,V.num_v,V.one_v,V.v3,n14,V.v6,Nat.cast_ofNat,h.center]
  rcases hs with e|e <;> rw [e] <;> constructor
  · linear_combination h.moment/2
  · linear_combination b.c.v/2*h.moment - h.third/3
  · linear_combination h.moment/2
  · linear_combination -b.c.v/2*h.moment + h.third/3

open Rule PolyCheck

def shrink (v : V) : List V → List V
 | [] => []
 | x::r => v*x :: shrink (v/8) r
lemma hor_shrink (v : V) (l : List V) (t : ℝ) :
    hor (shrink v l) (8*t) = v.v*hor l t := by
  induction l generalizing v with
  | nil => simp [shrink,hor]
  | cons x r ih => rw [shrink,hor,hor,ih,V.mul_v,V.div_v,V.v8]; ring

def residual (b : Rule) (g s : V) :=
 let l := b.trail s
 let u := tilt b g s
 scan 28 (-(u^2)) (shrink 1 l) && scan 1 0 l && scan 1 (8*g*u) l

lemma residual_ok {b : Rule} {g s : V} (hf : Fits b g) (hs : s.v=1 ∨ s.v= -1)
    (h : residual b g s) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 0 ≤ hor (b.co s) t := by
  simp only [residual,Bool.and_eq_true] at h
  obtain ⟨ha,hb⟩ := hf.first hs
  rw [co,hor,hor,ha,hb]
  rcases le_total (8*t) 1 with e|e
  · have hv := scan_spec h.1.1 (t:=8*t) ⟨by linarith [ht.1],e⟩
    rw [hor_shrink,V.neg_v,V.pow_v,n28,V.one_v,one_mul] at hv
    linear_combination (t^2*hv + sq_nonneg (14*g.v + t*(tilt b g s).v))/28
  · have hn := scan_spec h.1.2 ht
    have hd := scan_spec h.2 ht
    rw [V.zero_v,V.one_v,zero_add,one_mul] at hn
    rw [V.mul_v,V.mul_v,V.v8,V.one_v,one_mul] at hd
    have hu := ht.1
    have hk := sub_nonneg.mpr e
    linear_combination 7*sq_nonneg g.v + t/8*hd + t/8*(8*t-1)*hn

def actual (b : Rule) (g : V) :=
 supp b.p && inside b.l && inside b.r && inside b.c && b.u.good && b.v.good &&
 b.e.good && residual b g 1 && residual b g (-1)

lemma actual_spec {b : Rule} {g : V} (hf : Fits b g) (h : actual b g) : b.Valid := by
  simp only [actual,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hp,hl⟩,hr⟩,hc⟩,h₁⟩,h₂⟩,h₃⟩,ht⟩,ht'⟩ := h
  exact b.valid (supp_spec hp) (inside_spec hl) (inside_spec hr) (inside_spec hc)
    (V.good_spec h₁) (V.good_spec h₂) (V.good_spec h₃) hf.mass hf.mean
    (residual_ok hf (Or.inl V.one_v) ht) (residual_ok hf (by simp) ht')

def rho : V := Z/(2*T^2)
lemma rho_eq : rho.v = Z.v/(2*T.v^2) := by
  rw [rho,V.div_v,V.mul_v,V.v2,V.pow_v]

lemma stationary (h a y : ℝ) :
    rho.v * (linearPart (a-h) y + linearPart (-a-h) (-y)) = h/W.v := by
  have h₁ := tp
  have h₂ := wp
  have h₃ := sub_pos.mpr tw
  rw [rho_eq,← tz]
  unfold linearPart
  field_simp; ring

def contactTerm (m n f h y : ℝ) :=
  (m-n*rho.v)*linearPart h y + m*second f h y

def objective (b : Rule) (g : V) (h a : ℝ) :=
 b.p.cost.v - D.v*14*g.v^2 + b.p.N.v*bot (h/W.v)/W.v^2*h^2 +
   b.e.v*(1+D.v)*b.c.v^2 +
   contactTerm b.u.v b.p.N.v (b.l.v+T.v) (a-h) b.c.v +
   contactTerm b.v.v b.p.N.v (T.v-b.r.v) (-a-h) (-b.c.v)

lemma Fits.bare {b : Rule} {g : V} (hf : Fits b g) :
    b.base true true = b.p.cost.v - D.v*14*g.v^2 +
      b.u.v*free b.l.v+b.v.v*free b.r.v+b.e.v*free b.c.v := by
  simp only [base,corr,nodeLog,atNodes,free,hf.center,ite_true]
  linear_combination -D.v*hf.moment

lemma near_level {b : Rule} {g : V} {h a s t : ℝ} {F : ℝ → ℝ}
    (hf : Fits b g) (hb : b.Valid) (ho : Over F s t b.c.v)
    (hs : s = -W.v+(a-h)) (ht : t = W.v+(a+h))
    (hl : b.l.v ∈ Ioo s b.c.v) (hr : b.r.v ∈ Ioo b.c.v t) (m : ℝ) :
    objective b g h a ≤ b.level true true s t + b.atNodes F m := by
  have hw : 0 < W.v+h := by linarith [hl.1,hl.2,hr.1,hr.2]
  have w := wp
  have logw : -(h/W.v)+bot (h/W.v)/W.v^2*h^2 ≤ log (2*W.v/(t-s)) := by
    have hlog := log_high (inc w hw).1
    rw [show 2*W.v/(t-s)=(1+h/W.v)⁻¹ by
        rw [show t-s=2*(W.v+h) by linarith]
        field_simp,Real.log_inv]
    rw [div_pow] at hlog
    linear_combination hlog
  have he := contact (b.l.v+T.v) (a-h) b.c.v
  rw [show -T.v+(b.l.v+T.v) = b.l.v by ring,← hs] at he
  have he' := he hb.left hl.1 (hl.1.trans hl.2)
  have he2 := contact (T.v-b.r.v) (-a-h) (-b.c.v)
  rw [show -T.v+(T.v-b.r.v) = -b.r.v by ring,
    show -W.v+(-a-h)= -t by linarith,show -b.r.v - -t = t-b.r.v by ring,
    show -b.c.v - -t = t-b.c.v by ring,free_neg] at he2
  have hr' := he2 ⟨by linarith [hb.right.2],by linarith [hb.right.1]⟩
    (neg_lt_neg hr.2) (neg_lt_neg (hr.1.trans hr.2))
  have hn : 0 ≤ b.p.N.v := by rw [← hb.mass]; exact add_nonneg (add_nonneg hb.posL hb.posR) hb.posE
  have hu := hb.posL
  have hv := hb.posR
  have hd := hb.posE
  rw [level,hf.bare,atNodes,hf.center,objective,contactTerm,contactTerm]
  linear_combination b.u.v*(he'+ho.left _ hl) + b.v.v*(hr'+ho.right _ hr) +
    b.e.v*(free_low hb.cen+ho.apex) + b.p.N.v*logw - b.p.N.v*stationary h a b.c.v

structure Vec where
  x : V
  y : V
  z : V

namespace Vec
def dot (u p : Vec) := u.x*p.x+u.y*p.y+u.z*p.z
def ev (u p : Vec) := (u.dot p).v
instance : Add Vec := ⟨fun u v => ⟨u.x+v.x,u.y+v.y,u.z+v.z⟩⟩
instance : Neg Vec := ⟨fun u => ⟨-u.x,-u.y,-u.z⟩⟩
instance : Sub Vec := ⟨fun u v => u + -v⟩
instance : HMul V Vec Vec := ⟨fun a u => ⟨a*u.x,a*u.y,a*u.z⟩⟩
instance : HDiv Vec V Vec := ⟨fun u a => ⟨u.x/a,u.y/a,u.z/a⟩⟩
lemma ev_eq (u p : Vec) : u.ev p = u.x.v*p.x.v+u.y.v*p.y.v+u.z.v*p.z.v := by
  simp only [ev,dot,V.add_v,V.mul_v]
@[simp] lemma ev_add (u v p : Vec) : (u+v).ev p = u.ev p + v.ev p := by
  change (Vec.mk (u.x+v.x) (u.y+v.y) (u.z+v.z)).ev p = _
  simp only [ev_eq,V.add_v]; ring
@[simp] lemma ev_neg (u p : Vec) : (-u).ev p = -u.ev p := by
  change (Vec.mk (-u.x) (-u.y) (-u.z)).ev p = _
  simp only [ev_eq,V.neg_v]; ring
@[simp] lemma ev_sub (u v p : Vec) : (u-v).ev p = u.ev p - v.ev p := by
  change (u+ -v).ev p = _
  rw [ev_add,ev_neg,sub_eq_add_neg]
@[simp] lemma ev_mul (a : V) (u p : Vec) : (a*u).ev p = a.v*u.ev p := by
  change (Vec.mk (a*u.x) (a*u.y) (a*u.z)).ev p = _
  simp only [ev_eq,V.mul_v]; ring
@[simp] lemma ev_div (u p : Vec) (a : V) : (u/a).ev p = u.ev p/a.v := by
  change (Vec.mk (u.x/a) (u.y/a) (u.z/a)).ev p = _
  simp only [ev_eq,V.div_v]; ring

def X₁ : Vec := ⟨1,0,0⟩
def X₂ : Vec := ⟨0,1,0⟩
def X₃ : Vec := ⟨0,0,1⟩

@[simp] lemma x1 (p : Vec) : X₁.ev p = p.x.v := by simp [X₁,ev_eq]
@[simp] lemma x2 (p : Vec) : X₂.ev p = p.y.v := by simp [X₂,ev_eq]
@[simp] lemma x3 (p : Vec) : X₃.ev p = p.z.v := by simp [X₃,ev_eq]
end Vec

open Vec

structure Form where
  a : V
  b : V
  c : V
  d : V
  e : V
  f : V

namespace Form
def ev (r : Form) (p : Vec) :=
 r.a.v*p.x.v^2+r.b.v*p.x.v*p.y.v+r.c.v*p.x.v*p.z.v+
 r.d.v*p.y.v^2+r.e.v*p.y.v*p.z.v+r.f.v*p.z.v^2

def crossTerm (u v : Vec) : Form :=
 ⟨u.x*v.x,u.x*v.y+u.y*v.x,u.x*v.z+u.z*v.x,u.y*v.y,u.y*v.z+u.z*v.y,u.z*v.z⟩

instance : Add Form := ⟨fun u v =>
  ⟨u.a+v.a,u.b+v.b,u.c+v.c,u.d+v.d,u.e+v.e,u.f+v.f⟩⟩
instance : HMul V Form Form := ⟨fun a u => ⟨a*u.a,a*u.b,a*u.c,a*u.d,a*u.e,a*u.f⟩⟩

lemma cross_ev (u v p : Vec) : (crossTerm u v).ev p = u.ev p*v.ev p := by
  simp only [ev,crossTerm,ev_eq,V.add_v,V.mul_v]; ring

lemma add_ev (u v : Form) (p : Vec) : (u+v).ev p = u.ev p + v.ev p := by
  change (Form.mk (u.a+v.a) (u.b+v.b) (u.c+v.c) (u.d+v.d) (u.e+v.e) (u.f+v.f)).ev p = _
  simp only [ev,V.add_v]; ring

lemma mul_ev (a : V) (u : Form) (p : Vec) : (a*u).ev p = a.v*u.ev p := by
  change (Form.mk (a*u.a) (a*u.b) (a*u.c) (a*u.d) (a*u.e) (a*u.f)).ev p = _
  simp only [ev,V.mul_v]; ring

def test (r : Form) :=
 let u := r.d-r.b*r.b/(4*r.a)
 let v := r.e-r.b*r.c/(2*r.a)
 let w := r.f-r.c*r.c/(4*r.a)
 r.a.pos && u.pos && (w-v*v/(4*u)).good

lemma square (a b c d e f x y z : ℝ) (ha : 0 < a) :
    a*x^2+b*x*y+c*x*z+d*y^2+e*y*z+f*z^2 =
      a*(x+(b*y+c*z)/(2*a))^2+
      ((d-b*b/(4*a))*y^2+(e-b*c/(2*a))*y*z+(f-c*c/(4*a))*z^2) := by
  field_simp; ring

lemma test_spec {r : Form} (h : r.test) (p : Vec) : 0 ≤ r.ev p := by
  simp only [test,Bool.and_eq_true] at h
  have ha := V.pos_spec h.1.1
  have hu := V.pos_spec h.1.2
  have hw := V.good_spec h.2
  simp only [V.sub_v,V.div_v,V.mul_v,V.v4,V.v2] at hu hw
  rw [ev,square _ _ _ _ _ _ _ _ _ ha]
  apply add_nonneg (by positivity)
  generalize r.d.v - r.b.v*r.b.v/(4*r.a.v) = u at hu hw ⊢
  generalize r.e.v - r.b.v*r.c.v/(2*r.a.v) = v at hw ⊢
  generalize r.f.v - r.c.v*r.c.v/(4*r.a.v) = w at hw ⊢
  have he : u*p.y.v^2+v*p.y.v*p.z.v+w*p.z.v^2 =
      u*(p.y.v+v*p.z.v/(2*u))^2+(w-v*v/(4*u))*p.z.v^2 := by
    field_simp; ring
  rw [he]
  exact add_nonneg (by positivity) (mul_nonneg hw (sq_nonneg _))
end Form
open Form

def sqForm (u : Vec) := crossTerm u u
lemma sq_ev (u p : Vec) : (sqForm u).ev p = (u.ev p)^2 := by rw [sqForm,cross_ev,sq]

def botV (z : V) : V := 1/(2+4*z/3)
def topV (z : V) : V := 1/6+1/3/(1+z)
lemma botV_v (z : V) : (botV z).v = bot z.v := by simp [botV,bot]
lemma topV_v (z : V) : (topV z).v = top z.v := by simp [topV,top]

def tangentRow (h y : Vec) := -(T/W/(W-T))*h-y/W
def contactForm (p u h y : Vec) : Form :=
 let f := u.dot p
 let w := D+botV (-f/(1+T))/(1+T)^2 + botV (f/(1-T))/(1-T)^2
 (-topV ((f-h.dot p)/(W-T))/(W-T)^2)*sqForm (u-h) +
   (botV ((y.dot p-h.dot p)/W)/W^2)*sqForm (y-h) + w*sqForm u

lemma tangent_eq (h y p : Vec) :
    (tangentRow h y).ev p = linearPart (h.ev p) (y.ev p) := by
  simp only [tangentRow,linearPart,ev_sub,ev_mul,ev_div,V.neg_v,V.div_v,V.sub_v]
  ring

lemma contact_eq (p u h y : Vec) :
    (contactForm p u h y).ev p = second (u.ev p) (h.ev p) (y.ev p) := by
  simp only [contactForm,add_ev,mul_ev,sq_ev,topV_v,botV_v,V.div_v,V.neg_v,V.pow_v,
    V.sub_v,V.add_v,V.one_v,ev_sub,second,weightF]
  rfl

/- The perturbation of the constant trial polynomial 1. -/
def q₂ : Vec := ((17:V)/4)*X₁
def q₀ : Vec := (-Z)*q₂
def q₁ : Vec := ((1:V)/4)*X₂+((5:V)/2)*X₃
def q₃ : Vec := ((23:V)/4)*X₂-((71:V)/20)*X₃

def pert (p : Vec) : Trial := ⟨q₀.dot p,q₁.dot p,q₂.dot p,q₃.dot p⟩
def raise (q : Trial) : Trial := ⟨1+q.a,q.b,q.c,q.d⟩
def testPoly (p : Vec) := raise (pert p)

def coeffRow (p : Vec) (d : V) (i : ℕ) :=
 let g (j : ℕ) := d*am j+(pert p).act am j
 g i*q₀+g (i+1)*q₁+g (i+2)*q₂+g (i+3)*q₃

lemma row_eq (p : Vec) (d : V) (i : ℕ) :
   (coeffRow p d i).ev p = d.v*((pert p).act am i).v + ((pert p).mom i).v := by
  simp only [coeffRow,ev_add,ev_mul,V.add_v,V.mul_v]
  simp only [V.add_v,V.mul_v,Vec.ev,Trial.mom,Trial.act,pert]
  ring

lemma raised (q : Trial) (i : ℕ) :
    ((raise q).mom i).v = (am i).v + 2*(q.act am i).v + (q.mom i).v := by
  simp only [Trial.mom,Trial.act,raise,V.add_v,V.mul_v,V.one_v]
  ring

def drift (p : Vec) (i : ℕ) := coeffRow p 2 i
lemma drift_eq (p : Vec) (i : ℕ) :
    (drift p i).ev p = ((testPoly p).mom i).v - (am i).v := by
  rw [drift,row_eq,testPoly,raised,V.v2]; ring

def costForm (p : Vec) :=
 let r := coeffRow p 3
 (-(2:V)/3)*(crossTerm q₀ (r 0) + crossTerm q₁ (r 1) +
             crossTerm q₂ (r 2) + crossTerm q₃ (r 3))

lemma cost_change (q : Trial) : (raise q).cost.v =
    -(2:ℝ)/3*(q.a.v*(3*(q.act am 0).v+(q.mom 0).v) +
      q.b.v*(3*(q.act am 1).v+(q.mom 1).v) + q.c.v*(3*(q.act am 2).v+(q.mom 2).v) +
      q.d.v*(3*(q.act am 3).v+(q.mom 3).v)) := by
  have h : (q.mom 0).v =
      q.a.v*(q.act am 0).v + q.b.v*(q.act am 1).v +
      q.c.v*(q.act am 2).v + q.d.v*(q.act am 3).v := rfl
  have har : ((raise q).act am 0).v = 1+(q.act am 0).v := by
    simp only [Trial.act,raise,V.add_v,V.mul_v,V.one_v,am0]
    ring
  rw [Trial.cost,V.sub_v,V.sub_v,V.mul_v,V.mul_v,har,V.div_v,V.div_v,V.v2,V.v3,V.v4]
  change 2*(1+_) - (2/3)*((raise q).a.v*((raise q).mom 0).v +
    q.b.v*((raise q).mom 1).v + q.c.v*((raise q).mom 2).v + q.d.v*((raise q).mom 3).v) - _ = _
  have hr : (raise q).a.v = 1 + q.a.v := by simp [raise]
  rw [hr,raised,raised,raised,raised,am0]
  have hu : (q.act am 0).v = q.a.v + q.b.v*(am 1).v + q.c.v*(am 2).v + q.d.v*(am 3).v := by
    simp only [Trial.act,V.add_v,V.mul_v,am0,mul_one]
  linear_combination -(2/3)*h+(2/3)*hu

lemma costForm_eq (p : Vec) : (costForm p).ev p = (testPoly p).cost.v := by
  simp only [costForm,mul_ev,add_ev,cross_ev,row_eq,V.div_v,V.neg_v,V.v2,V.v3,
    testPoly,cost_change]
  rfl

def shiftL : Vec := ⟨-6/5,4/5,2/5⟩
def shiftR : Vec := ⟨6/5,4/5,2/5⟩
def ell (p : Vec) := -T + shiftL.dot p
def arr (p : Vec) := T + shiftR.dot p
def massV (p : Vec) := 1+(drift p 0).dot p

lemma ell_eq (p : Vec) : (ell p).v = -T.v+shiftL.ev p := rfl
lemma arr_eq (p : Vec) : (arr p).v = T.v+shiftR.ev p := rfl

lemma massV_eq (p : Vec) : (massV p).v = (testPoly p).N.v := by
  change (1:V).v + (drift p 0).ev p = _
  rw [V.one_v,drift_eq,am0,Trial.N]; ring

def rowG (p : Vec) :=
 let l := ell p
 let r := arr p
 let m := Z+(drift p 2).dot p
 drift p 3-m*(shiftL+shiftR+X₃) + (l*r+(l+r)*p.z)*drift p 1 -
   (l*r*massV p)*X₃

def gap (p : Vec) := (rowG p).dot p

def rowD (p : Vec) := (14*gap p)*rowG p

def rowL (p : Vec) :=
 let l := ell p
 let r := arr p
 let n := massV p
 let u := drift p 2+rowD p-(r+p.z)*drift p 1 + (r*n)*X₃
 let v := (r-l)*(X₃-shiftL)+T*(shiftR-shiftL)
 (u-rho*(n*v+(2*T*T)*drift p 0))/((p.z-l)*(r-l))

def rowR (p : Vec) :=
 let l := ell p
 let r := arr p
 let n := massV p
 let u := drift p 2+rowD p-(l+p.z)*drift p 1 + (l*n)*X₃
 let v := (r-l)*(shiftR-X₃)+T*(shiftR-shiftL)
 (u-rho*(n*v+(2*T*T)*drift p 0))/((r-p.z)*(r-l))

def leftWt (p : Vec) := massV p*rho+(rowL p).dot p
def rightWt (p : Vec) := massV p*rho+(rowR p).dot p
def midWt (p : Vec) := massV p-leftWt p-rightWt p
def ruleAt (p : Vec) : Rule :=
 ⟨testPoly p,ell p,arr p,p.z,p.z,leftWt p,midWt p,rightWt p⟩

lemma drift0 (p : Vec) : (drift p 0).ev p = (testPoly p).N.v-1 := by
  rw [drift_eq,am0,Trial.N]
lemma drift1 (p : Vec) : (drift p 1).ev p = (testPoly p).M.v := by
  rw [drift_eq,am_odd 1 (by decide),sub_zero,Trial.M]
lemma drift2 (p : Vec) : (drift p 2).ev p = ((testPoly p).mom 2).v-Z.v := by
  rw [drift_eq,am2]
lemma drift3 (p : Vec) : (drift p 3).ev p = ((testPoly p).mom 3).v := by
  rw [drift_eq,am_odd 3 (by decide),sub_zero]

lemma g_eq (p : Vec) : (gap p).v = cubic (ruleAt p) := by
  have he : ((drift p 2).dot p).v = ((testPoly p).mom 2).v-Z.v := drift2 p
  change (rowG p).ev p = _
  simp only [rowG,ev_sub,ev_add,ev_mul,x3,V.add_v,V.mul_v,he,drift3,drift1,massV_eq,
    cubic,ruleAt,ell_eq,arr_eq]
  ring

lemma d_eq (p : Vec) : (rowD p).ev p = 14*(gap p).v^2 := by
  rw [rowD,ev_mul,V.mul_v,n14,show (rowG p).ev p = (gap p).v from rfl]; ring

lemma rho_mul : rho.v*(2*T.v*T.v) = Z.v := by
  have := tp
  rw [rho_eq]; field_simp

lemma lwt (p : Vec) : (leftWt p).v = (testPoly p).N.v*rho.v+(rowL p).ev p := by
  rw [leftWt,V.add_v,V.mul_v,massV_eq]; rfl
lemma rwt (p : Vec) : (rightWt p).v = (testPoly p).N.v*rho.v+(rowR p).ev p := by
  rw [rightWt,V.add_v,V.mul_v,massV_eq]; rfl

lemma lwt_eq (p : Vec) (hl : (ell p).v < p.z.v) (hlr : (ell p).v < (arr p).v) :
    (leftWt p).v*((p.z.v-(ell p).v)*((arr p).v-(ell p).v)) =
      ((testPoly p).mom 2).v+14*(gap p).v^2-((arr p).v+p.z.v)*(testPoly p).M.v+
      (arr p).v*p.z.v*(testPoly p).N.v := by
  rw [lwt,rowL,ev_div,V.mul_v,V.sub_v,V.sub_v,add_mul,div_mul_cancel₀ _
    (mul_pos (sub_pos.mpr hl) (sub_pos.mpr hlr)).ne']
  simp only [ev_add,ev_sub,ev_mul,V.add_v,V.sub_v,V.mul_v,x3,V.v2,drift0,drift1,
    drift2,d_eq,massV_eq,arr_eq,ell_eq]
  linear_combination rho_mul

lemma rwt_eq (p : Vec) (hr : p.z.v < (arr p).v) (hlr : (ell p).v < (arr p).v) :
    (rightWt p).v*(((arr p).v-p.z.v)*((arr p).v-(ell p).v)) =
      ((testPoly p).mom 2).v+14*(gap p).v^2-((ell p).v+p.z.v)*(testPoly p).M.v+
      (ell p).v*p.z.v*(testPoly p).N.v := by
  rw [rwt,rowR,ev_div,V.mul_v,V.sub_v,V.sub_v,add_mul,div_mul_cancel₀ _
    (mul_pos (sub_pos.mpr hr) (sub_pos.mpr hlr)).ne']
  simp only [ev_add,ev_sub,ev_mul,V.add_v,V.sub_v,V.mul_v,x3,V.v2,drift0,drift1,
    drift2,d_eq,massV_eq,arr_eq,ell_eq]
  linear_combination rho_mul

lemma fitting (p : Vec) (hl : (ell p).v < p.z.v) (hr : p.z.v < (arr p).v) :
    Fits (ruleAt p) (gap p) := by
  have h := hl.trans hr
  apply fit rfl _ h (lwt_eq p hl h) (rwt_eq p hr h) (g_eq p)
  simp only [ruleAt,midWt,V.sub_v,massV_eq]
  ring

def whole (p : Vec) : Form :=
 costForm p + (-D*14)*sqForm (rowG p) + (massV p*botV (p.x/W)/W^2)*sqForm X₁ +
  (midWt p*(1+D))*sqForm X₃ +
  (crossTerm (rowL p) (tangentRow (X₂-X₁) X₃) +
    leftWt p*contactForm p shiftL (X₂-X₁) X₃) +
  (crossTerm (rowR p) (tangentRow (-X₂-X₁) (-X₃)) +
    rightWt p*contactForm p (-shiftR) (-X₂-X₁) (-X₃))

lemma whole_eq (p : Vec) :
    (whole p).ev p = objective (ruleAt p) (gap p) p.x.v p.y.v := by
  have e₁ : (rowL p).ev p = (leftWt p).v-(testPoly p).N.v*rho.v := by rw [lwt]; ring
  have e₂ : (rowR p).ev p = (rightWt p).v-(testPoly p).N.v*rho.v := by rw [rwt]; ring
  simp only [whole,add_ev,mul_ev,cross_ev,sq_ev,tangent_eq,contact_eq,costForm_eq,e₁,e₂,
    ev_sub,ev_neg,x1,x2,x3,V.mul_v,V.neg_v,V.add_v,V.div_v,V.one_v,n14,V.pow_v,botV_v,
    massV_eq,objective,ruleAt,contactTerm,show (rowG p).ev p = (gap p).v from rfl,
    ell_eq,arr_eq,show -T.v+shiftL.ev p+T.v=shiftL.ev p by ring,
    show T.v-(T.v+shiftR.ev p) = -shiftR.ev p by ring]
  ring

def localOK (p : Vec) :=
  (-W+(p.y-p.x)).lt (ell p) && (ell p).lt p.z &&
  p.z.lt (arr p) && (arr p).lt (W+(p.y+p.x)) &&
  actual (ruleAt p) (gap p) && (whole p).test

lemma localOK_spec {p : Vec} (h : localOK p) :
    Certifies true true (-W.v+(p.y.v-p.x.v)) (W.v+(p.y.v+p.x.v)) p.z.v := by
  simp only [localOK,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hs,hl⟩,hr⟩,ht⟩,ha⟩,hw⟩ := h
  have e₁ := V.lt_of hs
  have e₂ := V.lt_of ht
  simp only [V.add_v,V.neg_v,V.sub_v] at e₁ e₂
  have hf := fitting p (V.lt_of hl) (V.lt_of hr)
  have hv := actual_spec hf ha
  have ho := Form.test_spec hw p
  rw [whole_eq] at ho
  intro f hp he
  obtain ⟨m,hm,hh⟩ := hp.total_bound hv.cen true true
  refine ⟨_,hv.support,ho.trans (le_trans ?_ (hh (ruleAt p) _ _ hv rfl))⟩
  exact near_level hf hv he rfl rfl ⟨e₁,V.lt_of hl⟩ ⟨V.lt_of hr,e₂⟩ m

/- Four subintervals per coordinate. The value field can represent
any point in a subinterval while the integer enclosure stays fixed. -/
open Classical in
def blockV (c : V) (x : ℝ) :=
 c.blur 25000000000000000000000000000000000000000000000 (if |x-c.v| ≤ 1/4000 then x else c.v) (by
   intro _
   split
   · next h =>
     rw [abs_mul,abs_of_pos unitNpos]
     exact (mul_le_mul_of_nonneg_right h unitNpos.le).trans (by norm_num [unitN])
   · simp)

lemma blockV_v {c : V} {x : ℝ} (h : |x-c.v| ≤ 1/4000) : (blockV c x).v = x := by
  simp only [blockV,V.blur,ite_eq_left h]

def tag (k i : ℕ) := (2*V.num i+1-V.num k)/4000

lemma tag_eq (k i : ℕ) : (tag k i).v = (2*(i:ℝ)+1-k)/4000 := by
  simp only [tag,V.div_v,V.sub_v,V.add_v,V.mul_v,V.v2,V.one_v,V.num_v,
    show (4000:V).v = 4000 from Nat.cast_ofNat (n:=4000)]

lemma covered (k : ℕ) (x : ℝ) (h₀ : -(k:ℝ) ≤ 4000*x) (h₁ : 4000*x ≤ 8-(k:ℝ)) :
    ∃ i : ℕ, i < 4 ∧ (blockV (tag k i) x).v = x := by
  by_cases a : 4000*x ≤ 2-(k:ℝ)
  · refine ⟨0,by decide,blockV_v ?_⟩
    rw [tag_eq,abs_le]; norm_num; constructor <;> linarith
  by_cases b : 4000*x ≤ 4-(k:ℝ)
  · refine ⟨1,by decide,blockV_v ?_⟩
    rw [tag_eq,abs_le]; norm_num; constructor <;> linarith
  by_cases c : 4000*x ≤ 6-(k:ℝ)
  · refine ⟨2,by decide,blockV_v ?_⟩
    rw [tag_eq,abs_le]; norm_num; constructor <;> linarith
  refine ⟨3,by decide,blockV_v ?_⟩
  rw [tag_eq,abs_le]; norm_num; constructor <;> linarith

def pt (u : ℝ × ℝ × ℝ) (i j k : ℕ) : Vec :=
 ⟨blockV (tag 4 i) u.1,blockV (tag 4 j) u.2.1,blockV (tag 0 k) u.2.2⟩

def allCells (u : ℝ × ℝ × ℝ) :=
 upTo (fun i => upTo (fun j => upTo (fun k => localOK (pt u i j k)) 4) 4) 4

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 6000 in
lemma cells : ∀ u, allCells u = true := by
  apply all_of_hardest
  decide +kernel

lemma case_box (x a y : ℝ) (hx : |x| ≤ 1/1000) (ha : |a| ≤ 1/1000)
    (h₁ : 0 ≤ y) (h₂ : y ≤ 2/1000) :
    Certifies true true (-W.v+(a-x)) (W.v+(a+x)) y := by
  rw [abs_le] at hx ha
  obtain ⟨i,hi,ei⟩ := covered 4 x (by norm_num; linarith) (by norm_num; linarith)
  obtain ⟨j,hj,ej⟩ := covered 4 a (by norm_num; linarith) (by norm_num; linarith)
  obtain ⟨k,hk,ek⟩ := covered 0 y (by norm_num; linarith) (by norm_num; linarith)
  have h := upTo_spec (upTo_spec (upTo_spec (cells (x,a,y)) hi) hj) hk
  simpa only [pt,ei,ej,ek] using localOK_spec h

theorem center : Survey.LocalCase := by
  intro s t y hs ht hy h₁
  rw [abs_le] at hs ht
  have hh := case_box ((t-s)/2-W.v) ((s+t)/2) y
    (by rw [abs_le]; constructor <;> linarith)
    (by rw [abs_le]; constructor <;> linarith) hy h₁
  rw [show -W.v+((s+t)/2-((t-s)/2-W.v)) = s by ring,
      show W.v+((s+t)/2+((t-s)/2-W.v)) = t by ring] at hh
  exact hh
end Center

end Lobe.Dual
end
