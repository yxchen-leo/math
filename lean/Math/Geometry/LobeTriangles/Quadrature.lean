module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.LobeTriangles.LogTest

-- Reorganized for Lean 4.35.0. See NOTICE for sources and credits.

@[expose] public section

noncomputable section
namespace Lobe.Dual
open Set Real Polynomial MeasureTheory
open scoped Interval Topology
open intervalIntegral

/-! A three-node formula. The central node c may be replaced by the tangent
there, evaluated at y. This makes it possible to cover an interval of apices. -/

structure Rule where
  p : Trial
  l : V
  r : V
  c : V
  y : V
  u : V
  e : V
  v : V

namespace Rule
def atNodes (b : Rule) (f : ℝ → ℝ) (m : ℝ) :=
 b.u.v*f b.l.v + b.v.v*f b.r.v + b.e.v*(f b.c.v+(b.y.v-b.c.v)*m)
def nodeLog (b : Rule) (t : ℝ) := b.atNodes (lg t) (t/(1+t*b.c.v))

structure Valid (b : Rule) : Prop where
  support : ∀ x ∈ Ioo (-1:ℝ) 1, -1 ≤ b.p.val x
  left : b.l.v ∈ Ioo (-1:ℝ) 1
  right : b.r.v ∈ Ioo (-1:ℝ) 1
  cen : b.c.v ∈ Ioo (-1:ℝ) 1
  posL : 0 ≤ b.u.v
  posR : 0 ≤ b.v.v
  posE : 0 ≤ b.e.v
  mass : b.u.v+b.v.v+b.e.v = b.p.N.v
  test : ∀ t ∈ Icc (-1:ℝ) 1, b.nodeLog t ≤ b.p.lin (lg t)

lemma add_nodes (b : Rule) (f g : ℝ → ℝ) (m n : ℝ) :
    b.atNodes (fun x => f x + g x) (m+n) = b.atNodes f m + b.atNodes g n := by
  unfold atNodes; ring

def corr (b : Rule) (t : ℝ) (flag : Bool) :=
 if flag then b.nodeLog t else b.p.lin (lg t)
def base (b : Rule) (i j : Bool) :=
 b.p.cost.v + D.v * (b.p.mom 2).v - b.corr 1 i - b.corr (-1) j
def level (b : Rule) (i j : Bool) (s t : ℝ) :=
 b.base i j + b.p.N.v * Real.log (2*W.v/(t-s))

end Rule

inductive Potential : (ℝ → ℝ) → Prop where
 | const (a : ℝ) : Potential (fun _ => a)
 | root (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) : Potential (lg t)
 | plus {f g : ℝ → ℝ} : Potential f → Potential g → Potential (fun x => f x+g x)

lemma inner {t x : ℝ} (ht : t ∈ Icc (-1:ℝ) 1) (hx : x ∈ Ioo (-1:ℝ) 1) :
    0 < 1+t*x := by
  have hh : |t*x| < 1 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (abs_le.mpr ht) (abs_nonneg x)).trans_lt
      (by simpa using abs_lt.mpr hx)
  linarith [(abs_lt.mp hh).1]

def endLog (t : ℝ) (i : Bool) (x : ℝ) := if i then lg t x else 0
def totalLog (f : ℝ → ℝ) (i j : Bool) (x : ℝ) := f x+endLog 1 i x+endLog (-1) j x

def Tangent (f : ℝ → ℝ) (c m : ℝ) :=
  ∀ x ∈ Ioo (-1:ℝ) 1, f x ≤ f c + (x-c)*m

lemma lg_tan (t c : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) (hc : c ∈ Ioo (-1:ℝ) 1) :
    Tangent (lg t) c (t/(1+t*c)) := by
  intro x hx
  have h1 := inner ht hx
  have h2 := inner ht hc
  have h := Real.log_le_sub_one_of_pos (div_pos h1 h2)
  rw [Real.log_div h1.ne' h2.ne'] at h
  unfold lg
  rw [← mul_div_assoc]
  apply (sub_le_iff_le_add'.mp _)
  apply h.trans
  rw [div_sub_one h2.ne',div_le_div_iff_of_pos_right h2]
  linarith

lemma Potential.int {f : ℝ → ℝ} (hf : Potential f) :
    IntervalIntegrable f volume (-1:ℝ) 1 := by
  induction hf with
  | const => exact intervalIntegrable_const
  | root => exact lg_int _
  | plus _ _ h k => exact h.add k

lemma Tangent.plus {f g : ℝ → ℝ} {c m n : ℝ} (hf : Tangent f c m) (hg : Tangent g c n) :
    Tangent (fun x => f x + g x) c (m+n) := by
  intro x hx
  linarith [hf x hx,hg x hx]

lemma Potential.bound {f : ℝ → ℝ} (hf : Potential f) {c : ℝ} (hc : c ∈ Ioo (-1:ℝ) 1) :
    ∃ m, Tangent f c m ∧ ∀ b : Rule, b.Valid → b.c.v = c →
      b.atNodes f m ≤ b.p.lin f := by
  induction hf with
  | const a =>
    refine ⟨0,by intro x _; simp,?_⟩
    intro b hb _
    rw [b.p.lin_const,← hb.mass,Rule.atNodes]
    exact le_of_eq (by ring)
  | root t ht =>
    refine ⟨_,lg_tan t c ht hc,?_⟩
    rintro b hb rfl
    exact hb.test t ht
  | plus _ _ h k =>
    obtain ⟨m,hm,em⟩ := h
    obtain ⟨n,hn,en⟩ := k
    refine ⟨_,hm.plus hn,?_⟩
    intro b hb e
    rw [Rule.add_nodes,Trial.lin_add]
    exact add_le_add (em b hb e) (en b hb e)

lemma end_potential (s : ℝ) (h : s ∈ Icc (-1:ℝ) 1) (i : Bool) :
    Potential (endLog s i) := by
  cases i
  · exact Potential.const 0
  · exact Potential.root s h

lemma end_bound {s c : ℝ} (hs : s ∈ Icc (-1:ℝ) 1) (i : Bool)
    (hc : c ∈ Ioo (-1:ℝ) 1) :
    ∃ m, Tangent (endLog s i) c m ∧ ∀ b : Rule, b.c.v = c →
       b.atNodes (endLog s i) m = b.p.lin (endLog s i) + b.corr s i - b.p.lin (lg s) := by
  cases i
  · refine ⟨0,by intro _ _; simp [endLog],?_⟩
    intros; rw [show endLog s false = fun _ => 0 from rfl]; simp [Rule.atNodes,Rule.corr,Trial.lin_const]
  · refine ⟨_,lg_tan s c hs hc,?_⟩
    rintro b rfl
    unfold Rule.corr
    rw [show endLog s true = lg s from rfl]; simp [Rule.nodeLog]

lemma Potential.total {f : ℝ → ℝ} (hf : Potential f) (i j : Bool) :
    Potential (totalLog f i j) :=
  (hf.plus (end_potential 1 (by norm_num) i)).plus (end_potential (-1) (by norm_num) j)

def gain (p : Trial) (s t : ℝ) (F : ℝ → ℝ) :=
 p.cost.v + D.v * (p.mom 2).v - p.lin (lg 1) - p.lin (lg (-1)) +
   p.N.v * Real.log (2*W.v/(t-s)) + p.lin F

lemma Potential.total_bound {f : ℝ → ℝ} (hf : Potential f) {c : ℝ}
    (hc : c ∈ Ioo (-1:ℝ) 1) (i j : Bool) :
    ∃ m, Tangent (totalLog f i j) c m ∧ ∀ (b : Rule) (s t : ℝ), b.Valid → b.c.v = c →
      b.level i j s t + b.atNodes (totalLog f i j) m ≤ gain b.p s t (totalLog f i j) := by
  obtain ⟨m,hm,em⟩ := hf.bound hc
  obtain ⟨l,hl,el⟩ := end_bound (s:=1) (by norm_num) i hc
  obtain ⟨r,hr,er⟩ := end_bound (s:=-1) (by norm_num) j hc
  refine ⟨_,(hm.plus hl).plus hr,?_⟩
  intro b s t hb ec
  unfold gain totalLog Rule.level Rule.base
  rw [Rule.add_nodes,Rule.add_nodes,Trial.lin_add,Trial.lin_add,el b ec,er b ec]
  linarith [em b hb ec]

def compareF (p : Trial) (s t : ℝ) (F : ℝ → ℝ) (x : ℝ) :=
  1+(2*p.val x-(2/3)*p.val x^3-4/3)+p.val x^2*
    (D.v*x^2 - lg 1 x - lg (-1) x + Real.log (2*W.v/(t-s)) + F x)

lemma compare_av (p : Trial) (s t : ℝ) (F : ℝ → ℝ) :
    av (compareF p s t F) = 1 + gain p s t F := by
  rw [show av (compareF p s t F) =
      av (fun x => 1+(2*p.val x-(2/3)*p.val x^3-4/3)) +
      p.lin (fun x => D.v*x^2-lg 1 x-lg (-1) x+Real.log (2*W.v/(t-s))+F x) from
        av_add _ _,av_add,av_one,← p.cost_eq,p.lin_add,p.lin_add,p.lin_sub,p.lin_sub,
     p.lin_mul,p.lin_const,← p.mom_eq]
  unfold gain
  ring

lemma ker_pos {x : ℝ} (h : x ∈ Ioo (-1:ℝ) 1) : 0 < ker D.v x :=
  mul_pos (by nlinarith [h.1,h.2]) (Real.exp_pos _)

lemma compare_on {f F : ℝ → ℝ} {s t x : ℝ} {p : Trial}
    (hp : -1 ≤ p.val x) (hst : s < t) (hx : x ∈ Ioo (-1:ℝ) 1)
    (hf : 0 < f x) (hF : F x = Real.log (f x)) :
    ker D.v x * compareF p s t F x ≤ (2*W.v/(t-s))*f x := by
  have hk := ker_pos hx
  have hw := wp
  have hr := sub_pos.mpr hst
  have hc : 0 < 2*W.v/(t-s) := by positivity
  have he := entropy hp (div_pos (mul_pos hc hf) hk)
  have hl : Real.log (ker D.v x) = lg 1 x+lg (-1) x - D.v*x^2 := by
    have h1 : 0 < 1+x := by linarith [hx.1]
    have h2 : 0 < 1-x := by linarith [hx.2]
    simp only [ker,lg,one_mul,neg_one_mul,← sub_eq_add_neg]
    rw [show 1-x^2 = (1+x)*(1-x) by ring,Real.log_mul (mul_pos h1 h2).ne' (Real.exp_pos _).ne',
      Real.log_mul h1.ne' h2.ne',Real.log_exp]
    ring
  rw [Real.log_div (mul_pos hc hf).ne' hk.ne',Real.log_mul hc.ne' hf.ne',hl] at he
  rw [mul_comm,← le_div_iff₀ hk]
  unfold compareF
  rw [hF]
  linarith

lemma gain_suffices {f F : ℝ → ℝ} {s t : ℝ} {p : Trial}
    (hp : ∀ x ∈ Ioo (-1:ℝ) 1, -1 ≤ p.val x) (hst : s < t)
    (hf : ∀ x ∈ Ioo (-1:ℝ) 1, 0 < f x)
    (hF : ∀ x ∈ Ioo (-1:ℝ) 1, F x = Real.log (f x)) (hP : Potential F)
    (hc : IntervalIntegrable f volume (-1:ℝ) 1) (h : 0 ≤ gain p s t F) :
    J.v ≤ (2*W.v/(t-s))*(∫ x in (-1:ℝ)..1, f x) := by
  have hi : IntervalIntegrable (compareF p s t F) volume (-1:ℝ) 1 := by
    apply IntervalIntegrable.add
    · have := p.cont
      exact Continuous.intervalIntegrable (by fun_prop) _ _
    · apply IntervalIntegrable.continuousOn_mul _ (p.cont.pow 2).continuousOn
      exact ((((Continuous.intervalIntegrable (u:=fun x : ℝ => D.v*x^2) (by fun_prop) _ _).sub
        (lg_int 1)).sub (lg_int (-1))).add intervalIntegrable_const).add hP.int
  have h1 : 1 ≤ av (compareF p s t F) := by rw [compare_av]; linarith
  rw [av,le_div_iff₀ jp,one_mul] at h1
  have h2 := linI_mono (hi.continuousOn_mul (ker_cont D.v).continuousOn)
    (hc.const_mul (2*W.v/(t-s))) (fun _ hx => compare_on (hp _ hx) hst hx (hf _ hx) (hF _ hx))
  rw [linI_eq (hc.const_mul _),intervalIntegral.integral_const_mul] at h2
  exact h1.trans h2

namespace V
@[simp] lemma v6 : (6:V).v = 6 := Nat.cast_ofNat
@[simp] lemma v7 : (7:V).v = 7 := Nat.cast_ofNat
@[simp] lemma v8 : (8:V).v = 8 := Nat.cast_ofNat
@[simp] lemma v9 : (9:V).v = 9 := Nat.cast_ofNat
end V

def trunc (m : ℕ → ℝ) (t : ℝ) :=
  t*m 1-t^2/2*m 2+t^3/3*m 3-t^4/4*m 4+t^5/5*m 5-t^6/6*m 6+t^7/7*m 7
def alt (m : ℕ → V) :=
  m 1-m 2/2+m 3/3-m 4/4+m 5/5-m 6/6+m 7/7
def pv (m : ℕ → V) (i : ℕ) := (m i).v

lemma alt_eq (m : ℕ → V) : (alt m).v = trunc (pv m) 1 := by
  simp [alt,trunc,pv]; ring

lemma first7_eq (x t : ℝ) : first7 (t*x) = trunc (fun i => x^i) t := by
  unfold first7 trunc; ring

def signedM (p : Trial) (s : V) (i : ℕ) := s^i*p.mom i

lemma lin7 (p : Trial) (t : ℝ) (s : V) :
    p.lin (fun x => first7 (t*(s.v*x))) = trunc (pv (signedM p s)) t := by
  simp only [first7_eq,trunc,mul_pow,pv,signedM,V.mul_v,V.pow_v,Trial.mom_eq,
    Trial.lin_add,Trial.lin_sub,Trial.lin_mul]

lemma lower_int (p : Trial) (s : V) (hs : s.v=1 ∨ s.v= -1)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    trunc (pv (signedM p s)) t - t^8/8*pv (signedM p s) 8 +
       t^9*((p.ml s).v - (alt (signedM p s)).v + pv (signedM p s) 8/8) ≤
       p.lin (lg (t*s.v)) := by
  have hl : p.lin (fun x => lowLog t (s.v*x)) ≤ p.lin (lg (t*s.v)) := by
    apply p.lin_mono _ (lg_int _)
    · intro x hx
      rw [lg,mul_assoc]
      exact lowLog_le (by rcases hs with h|h <;> rw [h] <;> linarith [hx.1,hx.2]) ht
    · apply IntervalIntegrable.add
      · unfold first7; exact Continuous.intervalIntegrable (by fun_prop) _ _
      · apply IntervalIntegrable.const_mul
        apply IntervalIntegrable.add
        · apply IntervalIntegrable.sub (lg_int _)
          unfold first7; exact Continuous.intervalIntegrable (by fun_prop) _ _
        · exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hm : p.lin (fun x => first7 (s.v*x)) = (alt (signedM p s)).v := by
    simpa only [alt_eq,one_mul] using lin7 p 1 s
  have hp : p.lin (fun x => (s.v*x)^8/8) = pv (signedM p s) 8/8 := by
    rw [show (fun x : ℝ => (s.v*x)^8/8) = (fun x => (s.v^8/8)*x^8) by ext; ring,
       p.lin_mul]
    simp only [pv,signedM,V.mul_v,V.pow_v,Trial.mom_eq]; ring
  have he : p.lin (fun x => (t*(s.v*x))^8/8) = t^8/8*pv (signedM p s) 8 := by
    rw [show (fun x => (t*(s.v*x))^8/8) = fun x => t^8*((s.v*x)^8/8) by ext; ring,
      p.lin_mul,hp]; ring
  unfold lowLog at hl
  rw [p.lin_add,p.lin_sub,p.lin_mul,p.lin_add,p.lin_sub,lin7,he,hm,hp] at hl
  rw [Trial.ml_eq _ s hs]
  exact hl

namespace Rule

def node (b : Rule) (g : V → V) := b.u*g b.l + b.v*g b.r + b.e*g b.c
def signedQ (b : Rule) (s : V) (i : ℕ) := b.node (fun x => (s*x)^i)
def cap8 (z : V) := z^8*((1+2*(3*z/4))/8)/(1+3*z/4)^2
def cap9 (z : V) := z^9/9/(1+3*z/4)^2
def q8 (b : Rule) (s : V) := b.node (fun x => cap8 (s*x))
def q9 (b : Rule) (s : V) := b.node (fun x => cap9 (s*x))

lemma top_eq (s x : V) (t : ℝ) :
    topLog t (s.v*x.v) = trunc (fun i => (s.v*x.v)^i) t -
      t^8 * (cap8 (s*x)).v + t^9 * (cap9 (s*x)).v := by
  simp only [topLog,first7_eq,cap8,cap9,V.div_v,V.mul_v,V.pow_v,V.add_v,V.one_v,V.v2,
    V.v3,V.v4,V.v8,V.v9,div_eq_mul_inv]
  ring

lemma upper_sum (b : Rule) (s : V) (t : ℝ) :
    b.u.v * topLog t (s.v*b.l.v)+b.v.v*topLog t (s.v*b.r.v)+
       b.e.v*topLog t (s.v*b.c.v) =
     trunc (pv (b.signedQ s)) t - t^8*(b.q8 s).v + t^9*(b.q9 s).v := by
  rw [top_eq,top_eq,top_eq]
  simp only [trunc,pv,signedQ,node,q8,q9,V.add_v,V.mul_v,V.pow_v]
  ring

lemma upper_nodes (b : Rule) (s : V) (hs : s.v=1 ∨ s.v= -1)
    (hl : b.l.v ∈ Ioo (-1:ℝ) 1) (hr : b.r.v ∈ Ioo (-1:ℝ) 1) (hc : b.c.v ∈ Ioo (-1:ℝ) 1)
    (h₁ : 0 ≤ b.u.v) (h₂ : 0 ≤ b.v.v) (h₃ : 0 ≤ b.e.v)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    b.nodeLog (t*s.v) ≤
      trunc (pv (b.signedQ s)) t - t^8*(b.q8 s).v + t^9*(b.q9 s).v +
        b.e.v*(b.y.v-b.c.v)*(t*s.v/(1+t*s.v*b.c.v)) := by
  have hu (x : ℝ) (h : x ∈ Ioo (-1:ℝ) 1) : lg (t*s.v) x ≤ topLog t (s.v*x) := by
    rw [lg,mul_assoc]
    exact le_topLog (by rcases hs with he|he <;> rw [he] <;> linarith [h.1,h.2]) ht
  rw [← upper_sum,nodeLog,atNodes]
  linarith [mul_le_mul_of_nonneg_left (hu _ hl) h₁,mul_le_mul_of_nonneg_left (hu _ hr) h₂,
    mul_le_mul_of_nonneg_left (hu _ hc) h₃]

def mean (b : Rule) : Prop :=
  b.u.v*b.l.v + b.v.v*b.r.v + b.e.v*b.y.v = b.p.M.v

lemma lead (b : Rule) (s : V) (hm : b.mean) :
    pv (signedM b.p s) 1 - pv (b.signedQ s) 1 = b.e.v*(b.y.v-b.c.v)*s.v := by
  simp only [pv,signedM,signedQ,node,V.mul_v,V.pow_v,V.add_v,pow_one]
  unfold mean Trial.M at hm
  rw [← hm]
  ring

def hor : List V → ℝ → ℝ
 | [], _ => 0
 | a::r, t => a.v + t*hor r t

def diff (b : Rule) (s : V) (i : ℕ) := (b.signedQ s i - signedM b.p s i) / V.num i

def d2 (b : Rule) (s : V) := b.diff s 2 +
    b.e*(b.y-b.c)*s*s*b.c
def d3 (b : Rule) (s : V) := s*b.c*b.diff s 2 - b.diff s 3

def trail (b : Rule) (s : V) : List V :=
 let k := s*b.c
 let a := b.q8 s - signedM b.p s 8/8
 let z := b.p.ml s - alt (signedM b.p s) + signedM b.p s 8/8 - b.q9 s
 [b.diff s 4-k*b.diff s 3,k*b.diff s 4-b.diff s 5,b.diff s 6-k*b.diff s 5,
  k*b.diff s 6-b.diff s 7,a-k*b.diff s 7,z+k*a,k*z]

def co (b : Rule) (s : V) : List V := b.d2 s :: b.d3 s :: b.trail s

def lower (b : Rule) (s : V) (t : ℝ) :=
    trunc (pv (signedM b.p s)) t - t^8/8*pv (signedM b.p s) 8 +
       t^9*((b.p.ml s).v - (alt (signedM b.p s)).v + pv (signedM b.p s) 8/8)

def upper (b : Rule) (s : V) (t : ℝ) :=
      trunc (pv (b.signedQ s)) t - t^8*(b.q8 s).v + t^9*(b.q9 s).v

set_option maxHeartbeats 1400000 in
lemma hor_eq (b : Rule) (s : V) (t : ℝ) (hm : b.mean) :
    (1+t*s.v*b.c.v)*(b.lower s t - b.upper s t) -
      b.e.v*(b.y.v-b.c.v)*(t*s.v) = t^2*hor (b.co s) t := by
  have he := b.lead s hm
  rw [lower,upper,trunc,trunc,sub_eq_iff_eq_add.mp he]
  simp only [co,trail,d2,d3,diff,hor,pv,V.mul_v,V.sub_v,V.add_v,V.div_v,V.num_v,
    Nat.cast_ofNat,V.v8]
  ring

lemma valid (b : Rule) (hp : ∀ x ∈ Ioo (-1:ℝ) 1, -1 ≤ b.p.val x)
    (hl : b.l.v ∈ Ioo (-1:ℝ) 1) (hr : b.r.v ∈ Ioo (-1:ℝ) 1) (hc : b.c.v ∈ Ioo (-1:ℝ) 1)
    (h₁ : 0 ≤ b.u.v) (h₂ : 0 ≤ b.v.v) (h₃ : 0 ≤ b.e.v)
    (hn : b.u.v+b.v.v+b.e.v=b.p.N.v) (hm : b.mean)
    (hp' : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ hor (b.co 1) t)
    (hm' : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ hor (b.co (-1)) t) : b.Valid := by
  refine ⟨hp,hl,hr,hc,h₁,h₂,h₃,hn,?_⟩
  have sub (s : V) (hs : s.v=1 ∨ s.v= -1) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1)
      (h : 0 ≤ hor (b.co s) t) : b.nodeLog (t*s.v) ≤ b.p.lin (lg (t*s.v)) := by
    apply (b.upper_nodes s hs hl hr hc h₁ h₂ h₃ ht).trans
    apply le_trans _ (lower_int b.p s hs ht)
    have he : 0 < 1+t*s.v*b.c.v := inner (by rcases hs with hh|hh <;>
      rw [hh] <;> constructor <;> linarith [ht.1,ht.2]) hc
    change b.upper s t + _ ≤ b.lower s t
    rw [← mul_div_assoc, ← le_sub_iff_add_le',div_le_iff₀ he]
    linarith only [b.hor_eq s t hm, mul_nonneg (sq_nonneg t) h]
  intro t ht
  rcases le_total 0 t with h|h
  · simpa only [V.one_v,mul_one] using sub 1 (Or.inl V.one_v) t ⟨h,ht.2⟩ (hp' _ ⟨h,ht.2⟩)
  · have ht' : -t ∈ Icc (0:ℝ) 1 := ⟨by linarith,by linarith [ht.1]⟩
    simpa using sub (-1) (by simp) (-t) ht' (hm' _ ht')
end Rule

/-! Nonnegativity of short polynomials. Partial sums give a lower bound on
[0,1]. Near a small positive minimum one first divides twice about a trial point. -/
namespace PolyCheck
open Rule

def scan (a s : V) : List V → Bool
 | [] => s.good
 | b::r => let k := s+a*b; k.good && scan a k r

lemma scan_spec {a s : V} {l : List V} (h : scan a s l)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : 0 ≤ s.v + a.v * hor l t := by
  induction l generalizing s with
  | nil => simpa [hor] using V.good_spec (show s.good from h)
  | cons b r ih =>
    simp only [scan,Bool.and_eq_true] at h
    have h0 := V.good_spec h.1
    have h1 := ih h.2
    rw [V.add_v,V.mul_v] at h0 h1
    rw [hor]
    have := ht.1
    have hp := sub_nonneg.mpr ht.2
    linear_combination (1-t)*h0 + t*h1

def splitP (z : V) : List V → V × List V
 | [] => (0,[])
 | a::r =>
   let b := splitP z r
   (a + z*b.1,b.1::b.2)

lemma split_spec (z : V) (l : List V) (t : ℝ) :
    hor l t = (splitP z l).1.v + (t-z.v)*hor (splitP z l).2 t := by
  induction l with
  | nil => simp [splitP,hor]
  | cons a r ih =>
    simp only [splitP,hor,V.add_v,V.mul_v]
    rw [ih]
    ring

def quad (z : V) (l : List V) : Bool :=
 let a := splitP z l
 let b := splitP z a.2
 a.1.pos && scan (4*a.1) (-(b.1*b.1)) b.2

lemma quad_spec {z : V} {l : List V} (h : quad z l)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : 0 ≤ hor l t := by
  let a := splitP z l
  let b := splitP z a.2
  have h0 : a.1.pos ∧ scan (4*a.1) (-(b.1*b.1)) b.2 := (Bool.and_eq_true _ _).mp h
  have ha := V.pos_spec h0.1
  have hb := scan_spec h0.2 ht
  rw [V.neg_v,V.mul_v,V.mul_v,V.v4] at hb
  rw [split_spec z l]
  change 0 ≤ a.1.v + (t-z.v)*hor a.2 t
  rw [split_spec z a.2]
  change 0 ≤ a.1.v + (t-z.v)*(b.1.v+(t-z.v)*hor b.2 t)
  apply nonneg_of_mul_nonneg_left _ (show 0 < 4*a.1.v by positivity)
  linear_combination (t-z.v)^2 * hb + sq_nonneg (2*a.1.v + b.1.v*(t-z.v))

def sums (x : V) : List V → V × List V
 | [] => (x,[])
 | y::l =>
   let b := sums (x+y) l
   (b.1,(x+y)::b.2)

lemma sums_spec (x : V) (l : List V) (t : ℝ) :
    x.v + hor l t = (1-t)*hor (sums x l).2 t + t^l.length*(sums x l).1.v := by
  induction l generalizing x with
  | nil => simp [sums,hor]
  | cons y r ih =>
    simp only [sums,hor,List.length_cons,pow_succ,V.add_v]
    have he := ih (x+y)
    rw [V.add_v] at he
    linear_combination t * he

def basic (k : ℕ) (l : List V) : Bool :=
 if Nat.beq k 0 then scan 1 0 l else quad (V.num (Nat.sub k 1)/128) l

def poly (k : ℕ) (l : List V) : Bool :=
 if Nat.blt k 256 then basic k l else
 let a := sums 0 l
 a.1.good && (if Nat.blt k 512 then basic (Nat.sub k 256) a.2 else
 let b := sums 0 a.2
 b.1.good && basic (Nat.sub k 512) b.2)

lemma basic_spec {k : ℕ} {l : List V} (h : basic k l)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : 0 ≤ hor l t := by
  unfold basic at h
  split at h
  · simpa using scan_spec h ht
  · exact quad_spec h ht

lemma sums_pos {l : List V} {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hs : (sums 0 l).1.good) (h : 0 ≤ hor (sums 0 l).2 t) : 0 ≤ hor l t := by
  have he := sums_spec 0 l t
  rw [V.zero_v,zero_add] at he
  rw [he]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) h)
    (mul_nonneg (pow_nonneg ht.1 _) (V.good_spec hs))

lemma poly_spec {k : ℕ} {l : List V} (h : poly k l)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : 0 ≤ hor l t := by
  simp only [poly] at h
  split at h
  · exact basic_spec h ht
  rw [Bool.and_eq_true] at h
  apply sums_pos ht h.1
  have ha := h.2
  split at ha
  · exact basic_spec ha ht
  rw [Bool.and_eq_true] at ha
  exact sums_pos ht ha.1 (basic_spec ha.2 ht)

def supp (p : Trial) : Bool :=
 scan 1 0 [1+p.a,p.b,p.c,p.d] && scan 1 0 [1+p.a,-p.b,p.c,-p.d]

lemma supp_spec {p : Trial} (h : supp p) (x : ℝ) (hx : x ∈ Ioo (-1:ℝ) 1) :
    -1 ≤ p.val x := by
  simp only [supp,Bool.and_eq_true] at h
  rw [Trial.val]
  rcases le_total 0 x with h0|h0
  · have ha := scan_spec h.1 (t:=x) ⟨h0,hx.2.le⟩
    simp only [hor,V.zero_v,V.one_v,V.add_v] at ha
    linarith
  · have ha := scan_spec h.2 (t:=-x) ⟨by linarith,by linarith [hx.1]⟩
    simp only [hor,V.zero_v,V.one_v,V.add_v,V.neg_v] at ha
    linarith

def inside (x : V) := V.lt (-1) x && V.lt x 1
lemma inside_spec {x : V} (h : inside x) : x.v ∈ Ioo (-1:ℝ) 1 := by
  simp only [inside,Bool.and_eq_true] at h
  exact ⟨by simpa using V.lt_of h.1,by simpa using V.lt_of h.2⟩

def check (b : Rule) (m n : ℕ) :=
  supp b.p && inside b.l && inside b.r && inside b.c &&
    b.u.good && b.v.good && b.e.good && poly m (b.co 1) && poly n (b.co (-1))

lemma check_spec {b : Rule} {m n : ℕ} (h : check b m n)
    (hn : b.u.v+b.v.v+b.e.v=b.p.N.v) (hm : b.mean) : b.Valid := by
  simp only [check,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hp,hl⟩,hr⟩,hc⟩,h₁⟩,h₂⟩,h₃⟩,ht⟩,ht'⟩ := h
  exact b.valid (supp_spec hp) (inside_spec hl) (inside_spec hr) (inside_spec hc)
    (V.good_spec h₁) (V.good_spec h₂) (V.good_spec h₃) hn hm
    (fun _ hx => poly_spec ht hx) (fun _ hx => poly_spec ht' hx)
end PolyCheck

def blend (p : Trial) (l r c y e : V) : Rule :=
 let u := (p.N*r-p.M-e*(r-y))/(r-l)
 ⟨p,l,r,c,y,u,e,p.N-u-e⟩

lemma blend_spec {p : Trial} {l r c y e : V} {m n : ℕ} (hl : l.lt r)
    (h : PolyCheck.check (blend p l r c y e) m n) : (blend p l r c y e).Valid := by
  have hr := sub_pos.mpr (V.lt_of hl)
  apply PolyCheck.check_spec h
  · simp only [blend,V.sub_v]
    ring
  · simp only [Rule.mean,blend,V.sub_v,V.mul_v,V.div_v]
    field_simp
    ring

end Lobe.Dual
end
