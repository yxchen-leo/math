module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.LobeTriangles.Normalization

-- Reorganized for Lean 4.35.0. See NOTICE for sources and credits.

@[expose] public section

/-! Proof by testing the logarithm against a polynomially weighted Gaussian.
Only elementary operations on natural numbers are needed for the finite checks.
An enclosure stores the positive and negative parts of a centre and an absolute
error, all in the same fixed units. -/
noncomputable section
namespace Lobe.Dual
open Set Real Polynomial MeasureTheory
open scoped Interval Topology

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

def scaleIdx (x : ℕ) : ℕ → ℕ
 | 0 => 0
 | n+1 => if Nat.ble (Nat.mul 14 unitN) (Nat.mul 5 x) then 0 else
   Nat.add 1 (scaleIdx (Nat.mul 2 x) n)

set_option maxRecDepth 3000 in
set_option maxHeartbeats 800000 in
def lnAux (a : V) (k : ℕ) : V :=
 let b := num (2^k) * a
 let t := (b-4)/(b+4)
 let c := atval t 10 + (2 - num k)*ln2
 let r := c.restrict (a.pos && (5*t).below 1 && (-1 : V).below (5*t))
 r.blur 500000000000000000000000000000000000 (Real.log a.v) (by
   intro h
   simp only [r,restrict,Bool.and_eq_true] at h
   have ha := pos_spec h.1.1.1
   have hp := le_of h.1.1.2
   have hm := le_of h.1.2
   simp only [mul_v,v5,one_v,neg_v] at hp hm
   have hx : |t.v| ≤ 1/5 := abs_le.mpr ⟨by linarith,by linarith⟩
   have ht := atbound t.v (hx.trans_lt (by norm_num)) 10
   have hb : b.v = 2^k*a.v := by simp [b]
   have hr : 0 < b.v := by rw [hb]; positivity
   have ht1 : (1+t.v)/(1-t.v) = b.v/4 := by
     have he : t.v = (b.v-4)/(b.v+4) := by simp [t]
     rw [he,div_eq_div_iff]
     · field_simp
       ring
     · have := (abs_le.mp hx).2
       rw [he] at this
       linarith
     · norm_num
   rw [ht1,hb,Real.log_div (by positivity) (by norm_num),Real.log_mul (by positivity) ha.ne',
     Real.log_pow,show Real.log 4 = 2 * Real.log 2 by
       have hh := Real.log_pow (2:ℝ) 2; norm_num at hh; exact hh] at ht
   have hc : ln2.v = Real.log 2 := rfl
   change |(Real.log a.v - c.v)*unitN| ≤ _
   simp only [c,add_v,mul_v,num_v,sub_v,v2,Nat.cast_ofNat,hc,atval_eq]
   rw [abs_mul,abs_of_pos unitNpos]
   apply le_trans (b := 2 * ((1/5:ℝ)^(2*10+1)/(1-(1/5:ℝ)^2)) * unitN)
   · apply mul_le_mul_of_nonneg_right _ unitNpos.le
     have he := ht.trans (mul_le_mul_of_nonneg_left (div_le_div₀
       (by positivity : (0:ℝ) ≤ (1/5:ℝ)^(2*10+1)) (pow_le_pow_left₀ (abs_nonneg _) hx (2*10+1))
       (show (0:ℝ) < 1 - (1/5:ℝ)^2 by norm_num)
       (sub_le_sub_left (pow_le_pow_left₀ (abs_nonneg _) hx 2) 1)) (by norm_num))
     rw [abs_le] at he ⊢
     constructor <;> linarith only [he]
   · norm_num [unitN])

def ln (a : V) : V := lnAux a (scaleIdx a.lo 14)
@[simp] lemma ln_v (a : V) : a.ln.v = Real.log a.v := rfl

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

lemma expB {x : ℝ} (h : |x| ≤ 2) :
    |Real.exp x - ∑ i ∈ Finset.range 36, x^i/(i.factorial:ℝ)| ≤ 1/10^29 := by
  have hx : ‖(x:ℂ)‖ / ↑(36:ℕ).succ ≤ 1/2 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    norm_num
    linarith
  have he := Complex.exp_bound' hx
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  simp only [Complex.ofReal_sub,Complex.ofReal_exp,Complex.ofReal_sum,
    Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_natCast]
  apply he.trans
  rw [Complex.norm_real,Real.norm_eq_abs]
  apply (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h 36)
      (Nat.cast_nonneg _)) (by norm_num : (0:ℝ) ≤ 2)).trans
  norm_num [Nat.factorial]

def exp (a : V) : V :=
 let c := sum (fun i => a^i/num i.factorial) 36
 (c.restrict ((-2 : V).below a && a.below 2)).blur 1000000000000000000000
   (Real.exp a.v) (by
     intro h
     simp only [restrict,Bool.and_eq_true] at h
     have he := expB (show |a.v| ≤ 2 from abs_le.mpr (by
       simpa using And.intro (le_of h.1.1) (le_of h.1.2)))
     change |(Real.exp a.v - c.v)*unitN| ≤ _
     simp only [c,sum_v,pow_v,div_v,num_v,abs_mul,abs_of_pos unitNpos]
     exact (mul_le_mul_of_nonneg_right he unitNpos.le).trans (by norm_num [unitN]))
@[simp] lemma exp_v (a : V) : a.exp.v = Real.exp a.v := rfl

end V

end Lobe.Dual
end
