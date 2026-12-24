module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Analysis.DyadicSeries.DyadicProfile

-- Reorganized for Lean 4.35.0. See NOTICE for sources and credits.

@[expose] public section

/-!
# Twenty decimal places for the two extrema in MathOverflow 94143

All calculations below are certified by kernel reduction. The fixed-point
arithmetic is adapted from the proof of MO441947 by the same authors. The
cubic expansions here propagate errors through the doubling relation of
DyadicProfile, without taking numerical derivatives.
-/

noncomputable section
namespace MO94143.Dyadic.Bounds
open Real Set Filter

def unitN : ℕ := 100000000000000000000000000000000000000000000000000
lemma unitNpos : (0:ℝ) < unitN := by norm_num [unitN]

structure V where
  p : ℕ
  q : ℕ
  r : ℕ
  ok : Bool
  v : ℝ
  sound : ok → |v * unitN - (p - (q:ℝ))| ≤ r

namespace V

def num (n : ℕ) : V :=
  ⟨Nat.mul n unitN,0,0,true,n,by intro; simp [Nat.mul_eq]⟩
instance (n : ℕ) : OfNat V n := ⟨num n⟩

def neg (a : V) : V := ⟨a.q,a.p,a.r,a.ok,-a.v,by
  intro h
  rw [show -a.v * unitN - (a.q-(a.p:ℝ)) = -(a.v * unitN - (a.p - (a.q:ℝ))) by ring,
      abs_neg]
  exact a.sound h⟩
instance : Neg V := ⟨neg⟩

def tight (a : V) : V :=
 ⟨Nat.sub a.p a.q,Nat.sub a.q a.p,a.r,a.ok,a.v,by
   intro h
   have e : ((a.p - a.q:ℕ):ℝ) - ↑(a.q - a.p) = (a.p:ℝ) - a.q := by
     rcases le_total a.p a.q with hh|hh <;>
       simp [Nat.sub_eq_zero_of_le hh,Nat.cast_sub hh]
   rw [Nat.sub_eq,Nat.sub_eq,e]
   exact a.sound h⟩
@[simp] lemma tight_v (a : V) : a.tight.v = a.v := rfl

def add (a b : V) : V :=
  tight ⟨Nat.add a.p b.p,Nat.add a.q b.q,Nat.add a.r b.r,a.ok && b.ok,a.v+b.v,by
    intro h
    obtain ⟨ha,hb⟩ := Bool.and_eq_true _ _ |>.mp h
    simp only [Nat.add_eq,Nat.cast_add]
    rw [show (a.v+b.v) * unitN - ((a.p:ℝ)+b.p - (a.q+b.q : ℝ)) =
        (a.v * unitN - (a.p - (a.q:ℝ))) + (b.v * unitN - (b.p - (b.q:ℝ))) by ring]
    exact (abs_add_le _ _).trans (add_le_add (a.sound ha) (b.sound hb))⟩
instance : Add V := ⟨add⟩
instance : Sub V := ⟨fun a b => a + -b⟩

@[simp] lemma num_v (n : ℕ) : (num n).v = n := rfl
@[simp] lemma nat_v (n : ℕ) : (OfNat.ofNat n : V).v = n := rfl
@[simp] lemma neg_v (a : V) : (-a).v = -a.v := rfl
@[simp] lemma add_v (a b : V) : (a+b).v = a.v+b.v := rfl
@[simp] lemma sub_v (a b : V) : (a-b).v = a.v-b.v := rfl

lemma quotb (n d : ℕ) (h : 0 < (d:ℝ)) :
    ↑(n/d) * (d:ℝ) ≤ n ∧ (n:ℝ) ≤ (↑(n/d)+1) * d := by
  have hd : 0 < d := by exact_mod_cast h
  constructor
  · exact_mod_cast Nat.div_mul_le_self n d
  · rw [mul_comm]
    exact_mod_cast (Nat.lt_mul_div_succ n hd).le

lemma div_eq' (x y : ℕ) : Nat.div x y = x / y := rfl
lemma abs_pq (p q : ℕ) : |(p:ℝ)-q| ≤ (p:ℝ)+q := by
  simpa using abs_sub (p:ℝ) (q:ℝ)

set_option maxHeartbeats 800000 in
def mul (a b : V) : V :=
 ⟨Nat.div (Nat.add (Nat.mul a.p b.p) (Nat.mul a.q b.q)) unitN,
  Nat.div (Nat.add (Nat.mul a.p b.q) (Nat.mul a.q b.p)) unitN,
  Nat.add (Nat.div (Nat.add (Nat.mul (Nat.add (Nat.add a.p a.q) a.r) b.r)
    (Nat.mul (Nat.add b.p b.q) a.r)) unitN) 2,
  a.ok && b.ok,a.v*b.v,by
    intro h
    obtain ⟨ha,hb⟩ := (Bool.and_eq_true _ _).mp h
    have hai := a.sound ha
    have hbi := b.sound hb
    have hx : |a.v * unitN| ≤ (a.p:ℝ) + a.q + a.r := by
      linarith [abs_sub_abs_le_abs_sub (a.v*unitN) ((a.p:ℝ)-a.q), abs_pq a.p a.q]
    have hc := mul_le_mul hx hbi (abs_nonneg _) (by positivity)
    have hd := mul_le_mul (abs_pq b.p b.q) hai (abs_nonneg _) (by positivity)
    rw [← abs_mul] at hc hd
    have he := (abs_add_le _ _).trans (add_le_add hc hd)
    have hp := quotb (a.p*b.p+a.q*b.q) unitN unitNpos
    have hq := quotb (a.p*b.q+a.q*b.p) unitN unitNpos
    have hr := (quotb ((a.p+a.q+a.r)*b.r+(b.p+b.q)*a.r) unitN unitNpos).2
    simp only [div_eq',Nat.add_eq,Nat.mul_eq,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hp hq hr ⊢
    rw [abs_le] at he ⊢
    constructor
    · apply le_of_mul_le_mul_right _ unitNpos
      linear_combination hp.1 + hq.2 + hr + he.1
    · apply le_of_mul_le_mul_right _ unitNpos
      linear_combination hp.2 + hq.1 + hr + he.2⟩
instance : Mul V := ⟨mul⟩
@[simp] lemma mul_v (a b : V) : (a*b).v = a.v*b.v := rfl

def good (a : V) : Bool := a.ok && Nat.ble (Nat.add a.q a.r) a.p
def pos (a : V) : Bool := a.ok && Nat.blt (Nat.add a.q a.r) a.p
lemma good_spec {a : V} (h : a.good) : 0 ≤ a.v := by
  simp only [good,Bool.and_eq_true,Nat.ble_eq,Nat.add_eq] at h
  have h₁ : (a.q:ℝ)+a.r ≤ a.p := by exact_mod_cast h.2
  apply nonneg_of_mul_nonneg_left _ unitNpos
  linarith [(abs_le.mp (a.sound h.1)).1]

lemma pos_spec {a : V} (h : a.pos) : 0 < a.v := by
  simp only [pos,Bool.and_eq_true,Nat.blt_eq,Nat.add_eq] at h
  have h₁ : (a.q:ℝ)+a.r < a.p := by exact_mod_cast h.2
  apply pos_of_mul_pos_left _ unitNpos.le
  linarith [(abs_le.mp (a.sound h.1)).1]

def below (a b : V) : Bool := (b-a).good
def lt (a b : V) : Bool := (b-a).pos
lemma le_of {a b : V} (h : a.below b) : a.v ≤ b.v := sub_nonneg.mp (good_spec h)
lemma lt_of {a b : V} (h : a.lt b) : a.v < b.v := sub_pos.mp (pos_spec h)

def lo (a : V) := Nat.sub a.p (Nat.add a.q a.r)
def hi (a : V) := Nat.sub (Nat.add a.p a.r) a.q
lemma bounds {a : V} (h : a.pos) : (0:ℝ) < a.lo ∧
    (a.lo:ℝ) ≤ a.v * unitN ∧ a.v * unitN ≤ a.hi := by
  simp only [pos,Bool.and_eq_true,Nat.blt_eq,Nat.add_eq] at h
  have hs := abs_le.mp (a.sound h.1)
  have hq : a.q ≤ a.p + a.r := by omega
  simp only [lo,hi,Nat.add_eq,Nat.sub_eq,Nat.cast_sub h.2.le,Nat.cast_sub hq,Nat.cast_add]
  have ht : (a.q:ℝ)+a.r < a.p := by exact_mod_cast h.2
  exact ⟨by linarith,by linarith,by linarith⟩

def quotN (n : ℕ) := Nat.div (Nat.mul unitN unitN) n
def radN (l h : ℕ) := Nat.add (Nat.div (Nat.sub h l) 2) 2
lemma radN_hi (l h : ℕ) : (h:ℝ)+1 ≤ (l:ℝ) + 2 * ↑(radN l h) := by
  have : h+1 ≤ l+2*radN l h := by
    simp only [radN,Nat.add_eq,Nat.sub_eq,div_eq']
    omega
  exact_mod_cast this

def inv (a : V) : V :=
 ⟨Nat.add (quotN a.hi) (radN (quotN a.hi) (quotN a.lo)),0,radN (quotN a.hi) (quotN a.lo),
   a.pos,a.v⁻¹,by
   intro h
   have ha := pos_spec h
   obtain ⟨hl,hx,hy⟩ := bounds h
   have hu : (0:ℝ) < a.hi := hl.trans_le (hx.trans hy)
   have hs := unitNpos
   have aux : (quotN a.hi:ℝ) ≤ a.v⁻¹ * unitN := by
     have he := (quotb (unitN*unitN) a.hi hu).1
     rw [Nat.cast_mul] at he
     rw [inv_mul_eq_div, le_div_iff₀ ha]
     apply le_of_mul_le_mul_right _ hs
     rw [mul_assoc]
     exact (mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg _)).trans he
   have aub : a.v⁻¹ * unitN ≤ (quotN a.lo:ℝ)+1 := by
     have he := (quotb (unitN*unitN) a.lo hl).2
     rw [Nat.cast_mul] at he
     rw [inv_mul_eq_div,div_le_iff₀ ha]
     apply le_of_mul_le_mul_right _ hs
     rw [mul_assoc]
     exact he.trans (mul_le_mul_of_nonneg_left hx (by positivity))
   simp only [Nat.add_eq,Nat.cast_add,Nat.cast_zero,sub_zero,abs_le]
   constructor
   · linarith
   · linarith [radN_hi (quotN a.hi) (quotN a.lo)]⟩
instance : Inv V := ⟨inv⟩
instance : Div V := ⟨fun a b => a * b⁻¹⟩
@[simp] lemma inv_v (a : V) : (a⁻¹).v = a.v⁻¹ := rfl
@[simp] lemma div_v (a b : V) : (a/b).v = a.v/b.v := by
  change a.v*b.v⁻¹ = _
  exact (div_eq_mul_inv ..).symm

def blur (a : V) (r : ℕ) (z : ℝ) (h : a.ok → |(z-a.v)*unitN| ≤ r) : V :=
 ⟨a.p,a.q,Nat.add a.r r,a.ok,z,by
   intro hok
   simp only [Nat.add_eq,Nat.cast_add]
   rw [show z * unitN - (a.p-(a.q:ℝ)) =
      a.v * unitN - (a.p-(a.q:ℝ)) + (z-a.v)*unitN by ring]
   exact (abs_add_le _ _).trans (add_le_add (a.sound hok) (h hok))⟩

@[simp] lemma zero_v : (0 : V).v = 0 := Nat.cast_zero
@[simp] lemma one_v : (1 : V).v = 1 := Nat.cast_one
def restrict (a : V) (b : Bool) : V :=
 ⟨a.p,a.q,a.r,b && a.ok,a.v,fun h => a.sound ((Bool.and_eq_true ..).mp h).2⟩

def atpol (z : V) (i : ℕ) : ℕ → V
 | 0 => 0
 | n+1 => (num (2*i+1))⁻¹ + z * atpol z (i+1) n

lemma atpol_eq (z : V) (i n : ℕ) :
    (atpol z i n).v = ∑ j ∈ Finset.range n, z.v^j/(2*((i:ℝ)+j)+1) := by
  induction n generalizing i with
  | zero => simp [atpol]
  | succ n ih =>
    rw [atpol,Finset.sum_range_succ',add_v,mul_v,ih,inv_v,num_v]
    push_cast
    rw [Finset.mul_sum,add_comm]
    simp only [add_zero,pow_zero,one_div]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [pow_succ',mul_div_assoc]
    ring

def atval (x : V) (n : ℕ) : V := 2*x*atpol (x*x) 0 n

lemma atval_eq (x : V) (n : ℕ) :
    (atval x n).v = 2 * ∑ i ∈ Finset.range n, x.v^(2*i+1)/(2*(i:ℝ)+1) := by
  simp only [atval,mul_v,atpol_eq,Nat.cast_zero,zero_add]
  rw [mul_assoc,Finset.mul_sum (s := Finset.range n) (a := x.v)]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [pow_succ',pow_mul, sq,mul_div_assoc]

lemma atbound (z : ℝ) (hz : |z| < 1) (n : ℕ) :
    |Real.log ((1+z)/(1-z)) - 2 * ∑ i ∈ Finset.range n, z^(2*i+1)/(2*(i:ℝ)+1)| ≤
    2 * (|z|^(2*n+1)/(1-|z|^2)) := by
  have hp := Real.log_div_le_sum_range_add (abs_nonneg z) hz n
  have hm := Real.sum_range_le_log_div (abs_nonneg z) hz n
  have hn : 0 ≤ |z|^(2*n+1)/(1-|z|^2) :=
    div_nonneg (by positivity) (sub_nonneg.mpr (by nlinarith [abs_nonneg z]))
  rcases le_total 0 z with h|h
  · rw [abs_of_nonneg h] at hp hm hn ⊢
    rw [abs_le]
    constructor <;> linarith
  · rw [abs_of_nonpos h] at hp hm hn ⊢
    have he : (1+ -z)/(1- -z) = ((1+z)/(1-z))⁻¹ := by rw [inv_div]; simp [sub_eq_add_neg]
    simp only [he,Real.log_inv,odd_two_mul_add_one _ |>.neg_pow,neg_div,
      Finset.sum_neg_distrib] at hp hm hn ⊢
    rw [abs_le]
    constructor <;> linarith

@[simp] lemma v2 : (2:V).v = 2 := Nat.cast_ofNat
@[simp] lemma v3 : (3:V).v = 3 := Nat.cast_ofNat
@[simp] lemma v4 : (4:V).v = 4 := Nat.cast_ofNat
@[simp] lemma v5 : (5:V).v = 5 := Nat.cast_ofNat
def ln2 : V :=
 (atval (1/3) 31).blur 10000000000000000000000 (Real.log 2) (by
   intro _
   rw [atval_eq]
   have h := atbound (1/3) (by norm_num) 31
   simp only [div_v,one_v,v3,Nat.cast_ofNat]
   rw [abs_mul,abs_of_pos unitNpos]
   rw [show (1+(1:ℝ)/3)/(1-1/3)=2 by norm_num] at h
   apply (mul_le_mul_of_nonneg_right h unitNpos.le).trans
   norm_num [unitN])

def pow (a : V) : ℕ → V
 | 0 => 1
 | n+1 => (pow a n) * a
instance : Pow V ℕ := ⟨pow⟩
@[simp] lemma pow_v (a : V) (n : ℕ) : (a^n).v = a.v^n := by
  change (pow a n).v = _
  induction n with
  | zero => simp [pow]
  | succ n ih => simp only [pow,mul_v,ih,pow_succ]

def sum (f : ℕ → V) : ℕ → V
 | 0 => 0
 | n+1 => sum f n + f n

@[simp] lemma sum_v (f : ℕ → V) (n : ℕ) :
    (sum f n).v = ∑ i ∈ Finset.range n, (f i).v := by
  induction n with
  | zero => simp [sum]
  | succ n ih => simp only [sum,add_v,ih,Finset.sum_range_succ]

lemma exp_error {x r : ℝ} (n : ℕ) (hn : n ≠ 0) (h : |x| ≤ r) (hr : r ≤ 1) :
    |Real.exp x - ∑ i ∈ Finset.range n, x^i/(i.factorial:ℝ)| ≤
    r^n / (n.factorial:ℝ) * 2 := by
  have hx : ‖(x:ℂ)‖ / ↑n.succ ≤ 1/2 := by
    rw [Complex.norm_real,Real.norm_eq_abs,div_le_div_iff₀ (by positivity) (by norm_num)]
    have h₂ : (2:ℝ) ≤ n.succ := by exact_mod_cast (show 2 ≤ n.succ by omega)
    linarith
  have he := Complex.exp_bound' hx
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  simp only [Complex.ofReal_sub,Complex.ofReal_exp,Complex.ofReal_sum,
    Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_natCast]
  apply he.trans
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h n)
      (Nat.cast_nonneg _)) (by norm_num)

def smallExp (a : V) : V :=
  let c := sum (fun i => a^i/num i.factorial) 8
  (c.restrict (((-1:V)/4096).below a && a.below (1/4096))).blur 1000000000000000000
    (Real.exp a.v) (by
      intro h
      simp only [restrict,Bool.and_eq_true] at h
      have hh : |a.v| ≤ 1/4096 := abs_le.mpr (by
        have := le_of h.1.1
        have hr := le_of h.1.2
        norm_num only [div_v,neg_v,one_v,nat_v,Nat.cast_ofNat] at this hr
        rw [neg_div] at this
        exact ⟨this,hr⟩)
      have he := exp_error 8 (by decide) hh (by norm_num)
      change |(Real.exp a.v - c.v)*unitN| ≤ _
      simp only [c,sum_v,pow_v,div_v,num_v,abs_mul,abs_of_pos unitNpos]
      exact (mul_le_mul_of_nonneg_right he unitNpos.le).trans (by norm_num [unitN,Nat.factorial]))

@[simp] lemma smallExp_v (a : V) : a.smallExp.v = Real.exp a.v := rfl
@[simp] lemma ln2_v : ln2.v = Real.log 2 := rfl

def logCenter (a : V) : V :=
  let x := (a-1)/(a+1)
  ((atval x 31).restrict (((-17:V)/50).below x && x.below (17/50))).blur
    10000000000000000000000 (Real.log ((1+x.v)/(1-x.v))) (by
      intro h
      simp only [restrict,Bool.and_eq_true] at h
      have hx : |x.v| ≤ 17/50 := by
        have hl := le_of h.1.1
        have hr := le_of h.1.2
        norm_num only [div_v,neg_v,nat_v,Nat.cast_ofNat] at hl hr
        rw [neg_div] at hl
        exact abs_le.mpr ⟨hl,hr⟩
      have he := atbound x.v (hx.trans_lt (by norm_num)) 31
      change |(Real.log ((1+x.v)/(1-x.v)) - (atval x 31).v)*unitN| ≤ _
      rw [abs_mul,abs_of_pos unitNpos,atval_eq]
      apply (mul_le_mul_of_nonneg_right he unitNpos.le).trans
      have hle : 1-(17/50:ℝ)^2 ≤ 1-|x.v|^2 := by gcongr
      have hp : 0 < 1-(17/50:ℝ)^2 := by norm_num
      have hu := div_le_div₀ (by positivity : (0:ℝ) ≤ (17/50)^(2*31+1))
        (pow_le_pow_left₀ (abs_nonneg _) hx (2*31+1)) hp hle
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by norm_num :
        (0:ℝ) ≤ 2)) unitNpos.le).trans (by norm_num [unitN]))

lemma logCenter_v {a : V} (ha : 1 ≤ a.v) : a.logCenter.v = log a.v := by
  let x := (a-1)/(a+1)
  change log ((1+x.v)/(1-x.v)) = _
  have he : x.v = (a.v-1)/(a.v+1) := by simp only [x,div_v,add_v,sub_v,one_v]
  have h : 0 < a.v+1 := by linarith
  rw [he]
  congr 1
  have hn : 1-(a.v-1)/(a.v+1) ≠ 0 := by
    apply sub_ne_zero.mpr
    exact ne_of_gt ((div_lt_one h).mpr (by linarith))
  rw [div_eq_iff hn]
  field_simp
  ring

/-- A real number in a generic interval with fixed computational endpoints. -/
def ball (x : ℝ) (hx : |x| ≤ 1) : V :=
  ⟨0,0,unitN,true,x,by
    intro _
    simp only [Nat.cast_zero,sub_zero,abs_mul,abs_of_pos unitNpos]
    exact mul_le_of_le_one_left unitNpos.le hx⟩
@[simp] lemma ball_v (x : ℝ) (hx : |x| ≤ 1) : (ball x hx).v = x := rfl

@[simp] lemma v6 : (6:V).v = 6 := Nat.cast_ofNat
@[simp] lemma v8192 : (8192:V).v = 8192 := Nat.cast_ofNat
@[simp] lemma v16384 : (16384:V).v = 16384 := Nat.cast_ofNat

end V

/-- A cubic in z with a bounded fourth-order coefficient. The coefficient
may itself depend on z, so products remain exact after collecting the tail. -/
structure J where
  a : V
  b : V
  c : V
  d : V
  r : V

namespace J
def ev (p : J) (z : V) : V :=
  p.a + z*(p.b + z*(p.c + z*(p.d + z*p.r)))

def const (a : V) : J := ⟨a,0,0,0,0⟩

def add (p q : J) : J :=
  ⟨p.a+q.a,p.b+q.b,p.c+q.c,p.d+q.d,p.r+q.r⟩

def sub (p q : J) : J :=
  ⟨p.a-q.a,p.b-q.b,p.c-q.c,p.d-q.d,p.r-q.r⟩

def scale (p : J) (s : V) : J :=
  ⟨p.a*s,p.b*s,p.c*s,p.d*s,p.r*s⟩

def mul (p q : J) (z : V) : J :=
  let q₃ := q.d+z*q.r
  let q₂ := q.c+z*q₃
  let q₁ := q.b+z*q₂
  let q₀ := q.a+z*q₁
  ⟨p.a*q.a,
   p.a*q.b+p.b*q.a,
   p.a*q.c+p.b*q.b+p.c*q.a,
   p.a*q.d+p.b*q.c+p.c*q.b+p.d*q.a,
   p.a*q.r+p.b*q₃+p.c*q₂+p.d*q₁+p.r*q₀⟩

@[simp] lemma ev_const (z a : V) : ((const a).ev z).v = a.v := by simp [const,ev]
@[simp] lemma ev_add (p q : J) (z : V) :
    ((p.add q).ev z).v = (p.ev z).v + (q.ev z).v := by
  simp only [add,ev,V.add_v,V.mul_v]
  ring
@[simp] lemma ev_sub (p q : J) (z : V) :
    ((p.sub q).ev z).v = (p.ev z).v - (q.ev z).v := by
  simp only [sub,ev,V.sub_v,V.add_v,V.mul_v]
  ring
@[simp] lemma ev_scale (p : J) (s z : V) :
    ((p.scale s).ev z).v = (p.ev z).v * s.v := by
  simp only [scale,ev,V.add_v,V.mul_v]
  ring

set_option maxHeartbeats 800000 in
@[simp] lemma ev_mul (p q : J) (z : V) :
    ((p.mul q z).ev z).v = (p.ev z).v * (q.ev z).v := by
  simp only [mul,ev,V.add_v,V.mul_v]
  ring

end J

def iterate (z : V) (p : J × J) : ℕ → J × J
  | 0 => p
  | n+1 =>
    let q := iterate z p n
    (q.1.mul q.1 z,(J.const 1).add (((J.const 1).sub q.1).mul q.2 z))

lemma iterate_spec {z : V} {p : J × J} {u : ℝ} (hu : 0 ≤ u)
    (he : (p.1.ev z).v = exp (-u)) (hb : (p.2.ev z).v = B u) (n : ℕ) :
    ((iterate z p n).1.ev z).v = exp (-(2^n*u)) ∧
    ((iterate z p n).2.ev z).v = B (2^n*u) := by
  induction n with
  | zero => simpa only [iterate,pow_zero,one_mul] using And.intro he hb
  | succ n ih =>
    rw [iterate]
    simp only [J.ev_mul,J.ev_add,J.ev_sub,J.ev_const,V.one_v,ih.1,ih.2]
    rw [← exp_add,pow_succ',mul_assoc,doubling (by positivity)]
    simp only [two_mul,neg_add]
    exact ⟨trivial,trivial⟩

/-- Normalize a known error bound, including the case of zero radius. -/
lemma normalized_error {y r : ℝ} (h : |y| ≤ r) :
    ∃ z : ℝ, |z| ≤ 1 ∧ y = r*z := by
  by_cases hr : r = 0
  · exact ⟨0,by norm_num,by rw [mul_zero];exact abs_nonpos_iff.mp (hr ▸ h)⟩
  have hp : 0 < r := lt_of_le_of_ne ((abs_nonneg _).trans h) (Ne.symm hr)
  refine ⟨y/r,?_,(mul_div_cancel₀ y hr).symm⟩
  rw [abs_div,abs_of_pos hp,div_le_one hp]
  exact h

lemma exp_cubic {z r : ℝ} (hz : |z| ≤ r) (hr : r ≤ 1) :
    |exp z - (1+z+z^2/2+z^3/6)| ≤ r^4 := by
  have h := V.exp_error 4 (by decide) hz hr
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  convert! h.trans (show r^4/24*2 ≤ r^4 by linarith [pow_nonneg (le_trans (abs_nonneg z) hz) 4]) using 1

lemma log_cubic {z r : ℝ} (hz : |z| ≤ r) (hr : r ≤ 1/2) :
    |log (1+z) - (z-z^2/2+z^3/3)| ≤ 2*r^4 := by
  let f (u : ℝ) := log (1+u) - (u-u^2/2+u^3/3)
  let g (u : ℝ) := -(u^3)/(1+u)
  have hp : 0 ≤ r := (abs_nonneg _).trans hz
  have hpos (u : ℝ) (hu : u ∈ Icc (-r) r) : 0 < 1+u := by linarith [hu.1]
  have hd (u : ℝ) (hu : u ∈ Icc (-r) r) : HasDerivAt f (g u) u := by
    have hh := hpos u hu
    have h := hasDerivAt_id' u
    apply (((h.const_add 1).log hh.ne').sub ((h.sub ((h.pow 2).div_const 2)).add
      ((h.pow 3).div_const 3))).congr_deriv
    unfold g
    norm_num
    field_simp
    ring
  have hg (u : ℝ) (hu : u ∈ Icc (-r) r) : ‖g u‖ ≤ 2*r^3 := by
    unfold g
    rw [Real.norm_eq_abs,abs_div,abs_neg,abs_pow,abs_of_pos (hpos u hu)]
    have ht : 1/2 ≤ 1+u := by linarith [hu.1]
    apply (div_le_div₀ (by positivity : 0 ≤ r^3)
      (pow_le_pow_left₀ (abs_nonneg u) (abs_le.mpr hu) 3) (by norm_num) ht).trans
    exact le_of_eq (by ring)
  have hw := (convex_Icc (-r) r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu => (hd u hu).hasDerivWithinAt) hg
    (show (0:ℝ) ∈ Icc (-r) r from ⟨by linarith,hp⟩) (abs_le.mp hz)
  rw [Real.norm_eq_abs, Real.norm_eq_abs,show f 0 = 0 by simp [f],sub_zero,sub_zero] at hw
  exact hw.trans ((mul_le_mul_of_nonneg_left hz (by positivity)).trans_eq (by ring))

def expJet (c r a : V) : J :=
  let w := V.smallExp (-c / 16384)
  let s := r / 16384
  ⟨w*(1+s^4*a),-s*w,s^2*w/2,-(s^3)*w/6,0⟩

def logJet (c r b : V) : J :=
  let s := r/c
  ⟨c.logCenter+2*s^4*b,s,-(s^2)/2,s^3/3,0⟩

def start (c r a b : V) : J × J :=
  (expJet c r a, J.const (1+b/8192))

def score (c r z a b g : V) : V :=
  let p := iterate z (start c r a b) 20
  ((p.2.sub ((logJet c r g).scale (1/V.ln2))).ev z)-6

lemma expJet_eq (c r z : V) (hr : 0 ≤ r.v) (hR : r.v ≤ 1/2) (hz : |z.v| ≤ 1) :
    ∃ a : ℝ, ∃ ha : |a| ≤ 1,
      ((expJet c r (V.ball a ha)).ev z).v = exp (-((c.v+r.v*z.v)/16384)) := by
  let s := r.v/16384
  have hs : 0 ≤ s := by unfold s; positivity
  have he : |-(s*z.v)| ≤ s := by
    rw [abs_neg,abs_mul,abs_of_nonneg hs]
    exact mul_le_of_le_one_right hs hz
  obtain ⟨a,ha,heq⟩ := normalized_error (exp_cubic he (by unfold s;linarith))
  refine ⟨a,ha,?_⟩
  simp only [J.ev,expJet,V.add_v,V.mul_v,V.neg_v,V.pow_v,V.div_v,V.one_v,V.zero_v,
    V.smallExp_v,V.ball_v,V.v2,V.v6,V.v16384]
  rw [show -((c.v+r.v*z.v)/16384) = -c.v/16384 + -(s*z.v) by unfold s; ring,
      exp_add,sub_eq_iff_eq_add.mp heq]
  unfold s
  ring

lemma logJet_eq (c r z : V) (hc : 1 ≤ c.v) (hr : 0 ≤ r.v)
    (hR : r.v ≤ 1/2) (hz : |z.v| ≤ 1) :
    ∃ g : ℝ, ∃ hg : |g| ≤ 1,
      ((logJet c r (V.ball g hg)).ev z).v = log (c.v+r.v*z.v) := by
  have hp : 0 < c.v := by linarith
  let s := r.v/c.v
  have hs : 0 ≤ s := div_nonneg hr hp.le
  have he : |s*z.v| ≤ s := by
    rw [abs_mul,abs_of_nonneg hs]
    exact mul_le_of_le_one_right hs hz
  have hu : s ≤ 1/2 := (div_le_self hr hc).trans hR
  obtain ⟨g,hg,heq⟩ := normalized_error (log_cubic he hu)
  have hn : 0 < 1+s*z.v := by linarith [(abs_le.mp he).1]
  refine ⟨g,hg,?_⟩
  simp only [J.ev,logJet,V.add_v,V.mul_v,V.neg_v,V.pow_v,V.div_v,V.zero_v,
    V.logCenter_v hc,V.ball_v,V.v2,V.v3]
  rw [show c.v+r.v*z.v=c.v*(1+s*z.v) by unfold s;field_simp,
    Real.log_mul hp.ne' hn.ne',sub_eq_iff_eq_add.mp heq]
  unfold s
  ring

lemma score_eq (c r z : V) (hc : 1 ≤ c.v) (hr : 0 ≤ r.v) (hR : r.v ≤ 1/2)
    (hz : |z.v| ≤ 1) {x : ℝ} (hx : x ∈ Icc 1 2) (he : x = c.v+r.v*z.v) :
    ∃ a : ℝ, ∃ ha : |a| ≤ 1, ∃ b : ℝ, ∃ hb : |b| ≤ 1, ∃ g : ℝ, ∃ hg : |g| ≤ 1,
      (score c r z (V.ball a ha) (V.ball b hb) (V.ball g hg)).v =
      B (64*x) - log x/log 2 - 6 := by
  have hx₀ : 0 ≤ x/16384 := by have := hx.1; positivity
  obtain ⟨a,ha,h₁⟩ := expJet_eq c r z hr hR hz
  obtain ⟨g,hg,h₂⟩ := logJet_eq c r z hc hr hR hz
  rw [← he] at h₁ h₂
  have hbnd : |B (x/16384)-1| ≤ 1/8192 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (B_bounds hx₀).1)]
    linarith only [(B_bounds hx₀).2,hx.2]
  obtain ⟨b,hb,h₃⟩ := normalized_error hbnd
  refine ⟨a,ha,b,hb,g,hg,?_⟩
  let p := start c r (V.ball a ha) (V.ball b hb)
  have he₀ : (p.1.ev z).v = exp (-(x/16384)) := h₁
  have hb₀ : (p.2.ev z).v = B (x/16384) := by
    simp only [p,start,J.ev_const,V.add_v,V.one_v,V.div_v,V.ball_v,V.v8192]
    linarith only [h₃]
  have h := (iterate_spec hx₀ he₀ hb₀ 20).2
  rw [show (2:ℝ)^20*(x/16384) = 64*x by ring] at h
  unfold p at h
  simp only [score,V.sub_v,J.ev_sub,J.ev_scale,h,h₂,V.div_v,V.one_v,V.ln2_v,V.v6]
  ring

lemma loss_tail {x : ℝ} (hx : x ∈ Icc 1 2) :
    0 ≤ (∑' k, loss (64*x) k) ∧ (∑' k, loss (64*x) k) ≤ 1/10^24 := by
  have hx₀ : 0 < 64*x := by linarith [hx.1]
  refine ⟨(loss_bounds hx₀).1.le,?_⟩
  have h (k : ℕ) : loss (64*x) k ≤ (129/(27/10)^64)*(2:ℝ)⁻¹^k := by
    let y : ℝ := 2^k*(64*x)
    have hy : 0 < y := by unfold y; positivity
    have ht : (k:ℝ)+1 ≤ 2^k := by exact_mod_cast Nat.lt_two_pow_self (n:=k)
    have ha : 64+2*(k:ℝ) ≤ y := by
      unfold y
      have hh := mul_le_mul_of_nonneg_left hx.1 (show (0:ℝ) ≤ 2^k by positivity)
      linarith only [hh,ht,Nat.cast_nonneg (α:=ℝ) k]
    have hb : B y ≤ (2:ℝ)^k*129 := by
      apply (B_bounds hy.le).2.trans
      unfold y
      have hh := mul_le_mul_of_nonneg_left hx.2 (show (0:ℝ) ≤ 2^k by positivity)
      linarith only [hh,ht,Nat.cast_nonneg (α:=ℝ) k]
    have he : (27/10:ℝ)^64 * (4:ℝ)^k ≤ exp y := by
      calc
        _ ≤ exp 1 ^ 64 * exp 2 ^ k := by
          apply mul_le_mul _ _ (by positivity) (by positivity)
          · exact pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _
          · rw [show (2:ℝ)=1+1 by norm_num,exp_add]
            exact pow_le_pow_left₀ (by norm_num) (by nlinarith [exp_one_gt_d9]) _
        _ ≤ _ := by rw [← exp_nat_mul,← exp_nat_mul,← exp_add,exp_le_exp];push_cast;linarith
    change exp (-y) * B y ≤ _
    rw [exp_neg,inv_mul_eq_div]
    apply (div_le_div₀ (by positivity) hb (by positivity) he).trans_eq
    rw [show (4:ℝ) = 2^2 by norm_num,← pow_mul,mul_comm 2 k,pow_mul,inv_pow]
    field_simp
  have hh := (loss_sum hx₀).tsum_le_tsum h
    (sum_geom.mul_left (129/(27/10)^64))
  rw [tsum_mul_left,geo_eq] at hh
  exact hh.trans (by norm_num)

def grid (n : ℕ) : V :=
  ⟨n,0,0,true,(n:ℝ)/unitN,by intro; rw [div_mul_cancel₀ _ unitNpos.ne']; simp⟩
def pad := grid 100000000000000000000000000
lemma pad_eq : pad.v = 1/10^24 := by
  change (↑(100000000000000000000000000:ℕ):ℝ)/unitN = _
  norm_num [unitN]

def unknown := V.ball 0 (by norm_num)
def test (l h c r : V) : Bool :=
  let t := score c r unknown unknown unknown unknown
  (l+pad).lt t && t.lt h

/-- All operations used by the range test only consult these four fields.
The unknown real inside a ball need not be the center. -/
def Same (u v : V) : Prop :=
  u.p = v.p ∧ u.q = v.q ∧ u.r = v.r ∧ u.ok = v.ok

lemma Same.refl (u : V) : Same u u := ⟨rfl,rfl,rfl,rfl⟩
lemma ball_same (z : ℝ) (hz : |z| ≤ 1) : Same (V.ball z hz) unknown :=
  ⟨rfl,rfl,rfl,rfl⟩

lemma Same.add {u v x y : V} (hu : Same u v) (hx : Same x y) :
    Same (u+x) (v+y) := by
  rcases u with ⟨p,q,r,k,a,h⟩
  rcases v with ⟨p',q',r',k',b,i⟩
  change p = p' ∧ q = q' ∧ r = r' ∧ k = k' at hu
  obtain ⟨rfl,rfl,rfl,rfl⟩ := hu
  rcases x with ⟨s,t,w,l,c,j⟩
  rcases y with ⟨s',t',w',l',d,m⟩
  change s = s' ∧ t = t' ∧ w = w' ∧ l = l' at hx
  obtain ⟨rfl,rfl,rfl,rfl⟩ := hx
  exact ⟨rfl,rfl,rfl,rfl⟩

lemma Same.sub {u v x y : V} (hu : Same u v) (hx : Same x y) :
    Same (u-x) (v-y) := by
  rcases u with ⟨p,q,r,k,a,h⟩
  rcases v with ⟨p',q',r',k',b,i⟩
  change p = p' ∧ q = q' ∧ r = r' ∧ k = k' at hu
  obtain ⟨rfl,rfl,rfl,rfl⟩ := hu
  rcases x with ⟨s,t,w,l,c,j⟩
  rcases y with ⟨s',t',w',l',d,m⟩
  change s = s' ∧ t = t' ∧ w = w' ∧ l = l' at hx
  obtain ⟨rfl,rfl,rfl,rfl⟩ := hx
  exact ⟨rfl,rfl,rfl,rfl⟩

lemma Same.mul {u v x y : V} (hu : Same u v) (hx : Same x y) :
    Same (u*x) (v*y) := by
  rcases u with ⟨p,q,r,k,a,h⟩
  rcases v with ⟨p',q',r',k',b,i⟩
  change p = p' ∧ q = q' ∧ r = r' ∧ k = k' at hu
  obtain ⟨rfl,rfl,rfl,rfl⟩ := hu
  rcases x with ⟨s,t,w,l,c,j⟩
  rcases y with ⟨s',t',w',l',d,m⟩
  change s = s' ∧ t = t' ∧ w = w' ∧ l = l' at hx
  obtain ⟨rfl,rfl,rfl,rfl⟩ := hx
  exact ⟨rfl,rfl,rfl,rfl⟩

lemma Same.lt {u v x y : V} (hu : Same u v) (hx : Same x y) :
    u.lt x = v.lt y := by
  rcases u with ⟨p,q,r,k,a,h⟩
  rcases v with ⟨p',q',r',k',b,i⟩
  change p = p' ∧ q = q' ∧ r = r' ∧ k = k' at hu
  obtain ⟨rfl,rfl,rfl,rfl⟩ := hu
  rcases x with ⟨s,t,w,l,c,j⟩
  rcases y with ⟨s',t',w',l',d,m⟩
  change s = s' ∧ t = t' ∧ w = w' ∧ l = l' at hx
  obtain ⟨rfl,rfl,rfl,rfl⟩ := hx
  rfl

structure Alike (p q : J) : Prop where
  a : Same p.a q.a
  b : Same p.b q.b
  c : Same p.c q.c
  d : Same p.d q.d
  r : Same p.r q.r

lemma Alike.const {a b : V} (h : Same a b) : Alike (J.const a) (J.const b) :=
  ⟨h,.refl _,.refl _,.refl _,.refl _⟩

variable {p p' q q' : J} {z z' : V}

lemma Alike.add (h : Alike p p') (i : Alike q q') : Alike (p.add q) (p'.add q') :=
  ⟨h.a.add i.a,h.b.add i.b,h.c.add i.c,h.d.add i.d,h.r.add i.r⟩

lemma Alike.sub (h : Alike p p') (i : Alike q q') : Alike (p.sub q) (p'.sub q') :=
  ⟨h.a.sub i.a,h.b.sub i.b,h.c.sub i.c,h.d.sub i.d,h.r.sub i.r⟩

lemma Alike.scale (h : Alike p p') (s : V) : Alike (p.scale s) (p'.scale s) :=
  ⟨h.a.mul (.refl s),h.b.mul (.refl s),h.c.mul (.refl s),h.d.mul (.refl s),h.r.mul (.refl s)⟩

lemma Alike.ev (h : Alike p p') (u : Same z z') : Same (p.ev z) (p'.ev z') :=
  h.a.add (u.mul (h.b.add (u.mul (h.c.add (u.mul (h.d.add (u.mul h.r)))))))

lemma Alike.mul (h : Alike p p') (i : Alike q q') (u : Same z z') :
    Alike (p.mul q z) (p'.mul q' z') := by
  have i₃ := i.d.add (u.mul i.r)
  have i₂ := i.c.add (u.mul i₃)
  have i₁ := i.b.add (u.mul i₂)
  have i₀ := i.a.add (u.mul i₁)
  exact ⟨h.a.mul i.a,
    (h.a.mul i.b).add (h.b.mul i.a),
    ((h.a.mul i.c).add (h.b.mul i.b)).add (h.c.mul i.a),
    (((h.a.mul i.d).add (h.b.mul i.c)).add (h.c.mul i.b)).add (h.d.mul i.a),
    ((((h.a.mul i.r).add (h.b.mul i₃)).add (h.c.mul i₂)).add (h.d.mul i₁)).add (h.r.mul i₀)⟩

lemma iterate_alike {s t : J × J} (hz : Same z z')
    (h : Alike s.1 t.1) (i : Alike s.2 t.2) (n : ℕ) :
    Alike (iterate z s n).1 (iterate z' t n).1 ∧
    Alike (iterate z s n).2 (iterate z' t n).2 := by
  induction n with
  | zero => exact ⟨h,i⟩
  | succ n ih =>
    have o := Alike.const (Same.refl 1)
    rw [iterate,iterate]
    exact ⟨ih.1.mul ih.1 hz,o.add ((o.sub ih.1).mul ih.2 hz)⟩

lemma score_same (c r : V) {a a' b b' g g' : V}
    (hz : Same z z') (ha : Same a a') (hb : Same b b') (hg : Same g g') :
    Same (score c r z a b g) (score c r z' a' b' g') := by
  have h : Alike (expJet c r a) (expJet c r a') :=
    ⟨(Same.refl (V.smallExp (-c / 16384))).mul
      ((Same.refl 1).add ((Same.refl ((r / 16384)^4)).mul ha)),
      .refl _,.refl _,.refl _,.refl _⟩
  have i := Alike.const ((Same.refl 1).add (hb.mul (.refl (8192:V)⁻¹)))
  have k : Alike (logJet c r g) (logJet c r g') :=
    ⟨(Same.refl c.logCenter).add ((Same.refl (2*(r/c)^4)).mul hg),
      .refl _,.refl _,.refl _,.refl _⟩
  have t := (iterate_alike (s:=start c r a b) (t:=start c r a' b') hz h i 20).2
  exact ((t.sub (k.scale (1/V.ln2))).ev hz).sub (.refl 6)

lemma transport {l h c r : V} (ok : test l h c r)
    {z a b g : ℝ} (hz : |z| ≤ 1) (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hg : |g| ≤ 1) :
    let t := score c r (V.ball z hz) (V.ball a ha) (V.ball b hb) (V.ball g hg)
    ((l+pad).lt t && t.lt h) = true := by
  have H := score_same c r (ball_same z hz) (ball_same a ha) (ball_same b hb) (ball_same g hg)
  exact (congrArg₂ Bool.and ((Same.refl (l+pad)).lt H) (H.lt (.refl h))).trans ok

lemma test_sound {l h c r : V} (ok : test l h c r)
    (hc : 1 ≤ c.v) (hr : 0 ≤ r.v) (hR : r.v ≤ 1/2)
    {x : ℝ} (hx : x ∈ Icc 1 2) (hd : |x-c.v| ≤ r.v) :
    l.v < F x ∧ F x < h.v := by
  obtain ⟨z,hz,hz'⟩ := normalized_error hd
  have he : x = c.v + r.v*(V.ball z hz).v := by rw [V.ball_v];linarith
  obtain ⟨a,ha,b,hb,g,hg,hh⟩ :=
    score_eq c r (V.ball z hz) hc hr hR hz hx he
  have ht := Bool.and_eq_true _ _ |>.mp (transport ok hz ha hb hg)
  have h₁ := V.lt_of ht.1
  have h₂ := V.lt_of ht.2
  rw [hh,V.add_v,pad_eq] at h₁
  rw [hh] at h₂
  have hp := zero_lt_one.trans_le hx.1
  have heq : F x = B (64*x) - (∑' k, loss (64*x) k) - (6 + log x/log 2) := by
    have hper := periodic_pow hp 6
    rw [show (2:ℝ)^6=64 by norm_num] at hper
    rw [← hper,F,Real.log_mul (by norm_num) hp.ne',add_div,Check.log64]
  obtain ⟨hl,hu⟩ := loss_tail hx
  rw [heq]
  constructor <;> linarith only [hl,hu,h₁,h₂]

/-- Decimal endpoints with denominator 10^20. -/
def dec (n : ℕ) := grid (n * 10^30)
lemma dec_val (n : ℕ) : (dec n).v = (n:ℝ) / 10^20 := by
  change (↑(n*10^30:ℕ):ℝ)/unitN = _
  push_cast
  unfold unitN
  push_cast
  ring

def low := dec 62949466975834344088
def high := dec 62951249321033706247
def pMin := dec 163933373624761380000
def pMax := dec 115918390182520660000

/-- The bits of the input, least significant first, code a binary tree in
preorder. A zero bit asks for a direct test, a one bit subdivides. Returning
zero signals failure, including any exhaustion of the depth budget. -/
def walk : ℕ → V → V → ℕ → ℕ
  | 0, _, _, _ => 0
  | n+1, a, b, data =>
    if data = 0 then 0 else
    let c := (a+b)/2
    if data%2 = 0 then
      if test low high c ((b-a)/2) then data/2 else 0
    else
      walk n c b (walk n a c (data/2))

lemma walk_zero (n : ℕ) (a b : V) : walk n a b 0 = 0 := by
  cases n <;> simp only [walk,ite_true]

lemma walk_sound {n : ℕ} {a b : V} {data : ℕ}
    (hw : walk n a b data ≠ 0) (ha : 1 ≤ a.v) (hb : b.v ≤ 2)
    {x : ℝ} (hx : x ∈ Icc a.v b.v) :
    low.v < F x ∧ F x < high.v := by
  induction n generalizing a b data with
  | zero => exact (hw rfl).elim
  | succ n ih =>
    let c := (a+b)/2
    have hc : c.v = (a.v+b.v)/2 := by rw [show c = (a+b)/2 by rfl,V.div_v,V.add_v,V.v2]
    have h₁ := hx.1
    have h₂ := hx.2
    by_cases hd : data = 0
    · subst data; exact (hw (walk_zero _ _ _)).elim
    rw [walk,ite_eq_right hd] at hw
    by_cases he : data%2 = 0
    · rw [ite_eq_left he] at hw
      by_cases ht : test low high c ((b-a)/2)
      · have hr : ((b-a)/2).v = (b.v-a.v)/2 := by rw [V.div_v,V.sub_v,V.v2]
        apply test_sound ht (by linarith) (by linarith) (by linarith)
          (show x ∈ Icc 1 2 from ⟨ha.trans h₁,h₂.trans hb⟩)
        rw [abs_le]
        constructor <;> linarith
      · change (if test low high c ((b-a)/2) then data/2 else 0) ≠ 0 at hw
        exact hw (ite_eq_right ht) |>.elim
    · rw [ite_eq_right he] at hw
      change walk n c b (walk n a c (data/2)) ≠ 0 at hw
      have hl : walk n a c (data/2) ≠ 0 := by
        intro h
        rw [h,walk_zero] at hw
        exact hw rfl
      rcases le_total x c.v with hx|hx
      · exact ih hl ha (by linarith) ⟨h₁,hx⟩
      · exact ih hw (by linarith) hb ⟨hx,h₂⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
lemma min_data : test low (dec 62949466975834344089) pMin 0 := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
lemma max_data : test (dec 62951249321033706246) high pMax 0 := by decide +kernel

/-- 131 leaves, maximum depth 28. The final leading bit is a sentinel. -/
def tree : ℕ :=
  4069059733094702874033832442010456639692656592598017879361346771804982221560991

set_option maxRecDepth 10000 in
set_option maxHeartbeats 120000000 in
lemma tree_ok : walk 30 1 2 tree ≠ 0 := by decide +kernel

theorem range_bound {x : ℝ} (hx : x ∈ Icc 1 2) :
    (62949466975834344088:ℝ)/10^20 < F x ∧
    F x < (62951249321033706247:ℝ)/10^20 := by
  have h := walk_sound tree_ok (by rw [V.one_v]) (by rw [V.v2])
    (x:=x) (by simpa only [V.one_v,V.v2] using hx)
  simpa only [low,high,dec_val,Nat.cast_ofNat] using h

lemma by_point {l h p : V} (ok : test l h p 0) (h₁ : p.v ∈ Icc 1 2) :
    l.v < F p.v ∧ F p.v < h.v :=
  test_sound ok h₁.1 (by rw [V.zero_v]) (by rw [V.zero_v];norm_num)
    h₁ (by rw [sub_self,abs_zero,V.zero_v])

theorem liminf_digits :
    (62949466975834344088:ℝ)/10^20 < liminf offset atTop ∧
    liminf offset atTop < (62949466975834344089:ℝ)/10^20 := by
  obtain ⟨x,hx,he⟩ := liminf_formula.1
  have h : pMin.v ∈ Icc 1 2 := by norm_num [pMin,dec_val,Set.mem_Icc]
  have hu := (liminf_formula.2 ⟨_,h,rfl⟩).trans_lt (by_point min_data h).2
  exact ⟨he ▸ (range_bound hx).1, by simpa only [dec_val,Nat.cast_ofNat] using hu⟩

theorem limsup_digits :
    (62951249321033706246:ℝ)/10^20 < limsup offset atTop ∧
    limsup offset atTop < (62951249321033706247:ℝ)/10^20 := by
  obtain ⟨x,hx,he⟩ := limsup_formula.1
  have h : pMax.v ∈ Icc 1 2 := by norm_num [pMax,dec_val,Set.mem_Icc]
  have hl := (by_point max_data h).1.trans_le (limsup_formula.2 ⟨_,h,rfl⟩)
  exact ⟨by simpa only [dec_val,Nat.cast_ofNat] using hl, he ▸ (range_bound hx).2⟩

theorem sharpened (s : ℕ) (hs : 1 ≤ s) :
    log s/log 2 + (62949466975834344088:ℝ)/10^20 + 1/(10*(s:ℝ)) < series s :=
  (uniform_bound_iff _).mpr (fun _ hx => (range_bound hx).1.le) s hs

end MO94143.Dyadic.Bounds
end
