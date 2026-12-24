module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.LobeTriangles.Survey

-- Reorganized for Lean 4.35.0. See NOTICE for sources and credits.

@[expose] public section

/-!
# Thirty-three digits of the supremum in MathOverflow 441947

This supplement uses the exact expression, the contact identity and the
supporting line from MO441947.  The interval for D has width 10^(-18).
To retain twice its precision, we keep first-order terms grouped until the
last interval calculation.  Only point evaluations require longer series.
-/

noncomputable section
namespace Lobe.Dual

open Set Real MeasureTheory intervalIntegral
open scoped Interval
open OMA.S_mo_441947 (ratios)

namespace V

lemma expB44 {x : ℝ} (h : |x| ≤ 2) :
    |Real.exp x - ∑ i ∈ Finset.range 44, x^i/(i.factorial:ℝ)| ≤ 1/10^40 := by
  have hx : ‖(x:ℂ)‖ / ↑(44:ℕ).succ ≤ 1/2 := by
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
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h 44)
      (Nat.cast_nonneg _)) (by norm_num : (0:ℝ) ≤ 2)).trans
  norm_num [Nat.factorial]

def exp44 (a : V) : V :=
 let c := sum (fun i => a^i/num i.factorial) 44
 (c.restrict ((-2 : V).below a && a.below 2)).blur 10000000000
   (Real.exp a.v) (by
     intro h
     simp only [restrict,Bool.and_eq_true] at h
     have he := expB44 (show |a.v| ≤ 2 from abs_le.mpr (by
       simpa using And.intro (le_of h.1.1) (le_of h.1.2)))
     change |(Real.exp a.v - c.v)*unitN| ≤ _
     simp only [c,sum_v,pow_v,div_v,num_v,abs_mul,abs_of_pos unitNpos]
     exact (mul_le_mul_of_nonneg_right he unitNpos.le).trans (by norm_num [unitN]))
@[simp] lemma exp44_v (a : V) : a.exp44.v = Real.exp a.v := rfl

end V

namespace Precision

def approx44 (d : V) (n : ℕ) (m : Bool) :=
  V.sum (fun i => ((-d)^i / V.num i.factorial) *
    (bareV (n+2*i) m - bareV (n+2*i+2) m)) 44

lemma approx44_eq (d : V) (n : ℕ) (m : Bool) :
    (approx44 d n m).v = ∫ x in (-1:ℝ)..1,
      (∑ i ∈ Finset.range 44, (-d.v*x^2)^i/(i.factorial:ℝ))*bas n m x := by
  simp only [approx44,V.sum_v,V.mul_v,V.pow_v,V.div_v,V.num_v,V.neg_v,V.sub_v,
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

lemma approx44_bnd (d : V) (n : ℕ) (m : Bool) (hd : |d.v| ≤ 2) :
    |raw d.v n m - (approx44 d n m).v| ≤ 8/10^40 := by
  rw [approx44_eq,raw,← intervalIntegral.integral_sub]
  case hf => apply Continuous.intervalIntegrable; apply Continuous.mul _ (bas_cont n m); fun_prop
  case hg => apply Continuous.intervalIntegrable; apply Continuous.mul _ (bas_cont n m); fun_prop
  rw [← Real.norm_eq_abs]
  apply le_trans (b := (4/10^40:ℝ)*|(1:ℝ)- -1|)
  · exact intervalIntegral.norm_integral_le_of_norm_le_const (C := 4/10^40) (by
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
      exact (mul_le_mul (V.expB44 he) (bas_bnd n m hx) (abs_nonneg _)
        (by norm_num)).trans (by norm_num))
  · norm_num

def raw44 (d : V) (n : ℕ) (m : Bool) : V :=
 ((approx44 d n m).restrict ((-2:V).below d && d.below 2)).blur 80000000000
   (raw d.v n m) (by
     intro h
     simp only [V.restrict,Bool.and_eq_true] at h
     have hd : |d.v| ≤ 2 := abs_le.mpr (by simpa using And.intro (V.le_of h.1.1) (V.le_of h.1.2))
     rw [abs_mul,abs_of_pos unitNpos]
     exact (mul_le_mul_of_nonneg_right (approx44_bnd d n m hd) unitNpos.le).trans
       (by norm_num [unitN]))
@[simp] lemma raw44_v (d : V) (n : ℕ) (m : Bool) : (raw44 d n m).v = raw d.v n m := rfl

/-- A fixed rational contact point close to T. -/
def t : V := grid 68265369669767538623686534624512647000000000000000
def lo : V := grid 89553095120908504089899081477798300000000000000000
def hi : V := grid 89553095120908504089899081477798400000000000000000

lemma lo_val : lo.v = (895530951209085040898990814777983:ℝ) / 10^33 := by
  change (↑(89553095120908504089899081477798300000000000000000:ℕ):ℝ) / unitN = _
  norm_num [unitN]

lemma hi_val : hi.v = (895530951209085040898990814777984:ℝ) / 10^33 := by
  change (↑(89553095120908504089899081477798400000000000000000:ℕ):ℝ) / unitN = _
  norm_num [unitN]

lemma t_pos : 0 < t.v := V.pos_spec (a := t) (by decide +kernel)
lemma t_bound : 0 ≤ 1-t.v^2 := by
  have h := V.pos_spec (a := 1-t^2) (by decide +kernel)
  simpa only [V.sub_v, V.one_v, V.pow_v] using h.le

def j := raw44 dLo 0 false
def e := V.exp44 (-dLo*t^2)
def A := 1-(1-t^2)*e
def δ := D-dLo

/-- Avoid using the much coarser enclosure of T directly in T - t. -/
def off := (xV D-t^2)/(T+t)
lemma off_eq : off.v = T.v-t.v := by
  simp only [off,V.sub_v,V.add_v,V.div_v,V.pow_v,xV_v,← sqT]
  rw [div_eq_iff (add_pos tp t_pos).ne']
  ring

def x := t+off
lemma x_eq : x.v = T.v := by
  rw [x,V.add_v,off_eq]
  ring

def u := e*(x+t)*(1+dLo*(1-x^2))
def w := e*(1-x^2)*x^2
def w₀ := (1-t^2)*V.exp (-D*t^2)*t^2

/-- Positive margins certify the two opposite strict inequalities. -/
def marginL := t-lo*j*A + (1-lo*J*u)*off + lo*δ*(rawV D 2 false*A-J*w)
def marginH := -(t-hi*j*A + hi*δ*(rawV dLo 2 false*A-J*w₀))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 12000000 in
lemma margins : 0 < marginL.v ∧ 0 < marginH.v :=
  ⟨V.pos_spec (a := marginL) (by decide +kernel),
   V.pos_spec (a := marginH) (by decide +kernel)⟩

/-- A supporting line for the exponential, with no assumptions on its arguments. -/
lemma exp_line (a b : ℝ) : Real.exp a * (b-a+1) ≤ Real.exp b := by
  calc
    _ ≤ Real.exp a * Real.exp (b-a) :=
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

lemma point_line (a b z : ℝ) (hz : 0 ≤ 1-z^2) :
    ker a z - (b-a)*(Real.exp (-a*z^2)*bas 2 false z) ≤ ker b z := by
  have h := mul_le_mul_of_nonneg_left (exp_line (-a*z^2) (-b*z^2)) hz
  simp only [ker,bas,psi,Bool.false_eq_true,↓reduceIte,mul_one]
  linear_combination h

/-- After integration the slope is the negative second raw moment. -/
lemma int_line (a b : ℝ) :
    normJ a - (b-a)*raw a 2 false ≤ normJ b := by
  have hc : Continuous (fun z => (b-a)*(Real.exp (-a*z^2)*bas 2 false z)) :=
    continuous_const.mul ((by fun_prop : Continuous (fun z => Real.exp (-a*z^2))).mul
      (bas_cont 2 false))
  rw [normJ_int,normJ_int,raw,← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub ((ker_cont a).intervalIntegrable _ _)
        (hc.intervalIntegrable _ _)]
  apply intervalIntegral.integral_mono_on (by norm_num)
    (((ker_cont a).sub hc).intervalIntegrable _ _) ((ker_cont b).intervalIntegrable _ _)
  intro z hz
  apply point_line
  exact sub_nonneg.mpr (by simpa using
    (sq_le_sq.mpr (show |z| ≤ |(1:ℝ)| from by rw [abs_one]; exact abs_le.mpr hz)))

lemma contact_upper :
    1-ker D.v T.v ≤ A.v + u.v*off.v + w.v*δ.v := by
  have h := mul_le_mul_of_nonneg_left
    (exp_line (-dLo.v*t.v^2) (-D.v*T.v^2)) sqTlt.le
  simp only [ker,A,u,w,e,δ,off_eq,x_eq,V.add_v,V.mul_v,V.sub_v,V.pow_v,
    V.one_v,V.exp44_v,V.neg_v]
  linear_combination h

lemma test_lower :
    A.v + w₀.v*δ.v ≤ 1-ker D.v t.v := by
  have h := point_line D.v dLo.v t.v t_bound
  simp only [ker,bas,psi,Bool.false_eq_true,↓reduceIte,mul_one] at h
  simp only [ker,A,w₀,e,δ,V.mul_v,V.sub_v,V.pow_v,V.one_v,V.exp44_v,V.exp_v,V.neg_v]
  linear_combination h

lemma norm_upper : J.v ≤ j.v - δ.v*raw D.v 2 false := by
  change normJ D.v ≤ normJ dLo.v - (D.v-dLo.v)*raw D.v 2 false
  linear_combination int_line D.v dLo.v

lemma norm_lower : j.v - δ.v*raw dLo.v 2 false ≤ J.v :=
  int_line dLo.v D.v

/-- Keep the two nearly cancelling D terms and the two nearly cancelling
contact terms together before evaluating their interval bounds. -/
lemma lower_pass (c d k l h g y z s p m : ℝ)
    (hc : 0 ≤ c) (hk : 0 ≤ k) (hl : 0 ≤ l)
    (hJ : k ≤ h-d*m)
    (hT : 1-g ≤ l + p*z + s*d)
    (hr : 0 < y-c*h*l + (1-c*k*p)*z + c*d*(m*l-k*s)) :
    c*k*(1-g) < y+z := by
  linear_combination c*l*hJ + c*k*hT + hr

lemma upper_pass (c d k l h g y s m : ℝ)
    (hc : 0 ≤ c) (hk : 0 ≤ k) (hl : 0 ≤ l)
    (hJ : h-d*m ≤ k)
    (ht : l + s*d ≤ 1-g)
    (hr : 0 < -(y-c*h*l + c*d*(m*l-k*s))) :
    y < c*k*(1-g) := by
  linear_combination c*l*hJ + c*k*ht + hr

lemma left_of_ratio {c k v y g : ℝ}
    (hk : 0 < k) (hv : 0 < v) (hy : 0 < y)
    (h : c*k*(1-g) < y) (he : g = 1-y/v) :
    c < v/k := by
  rw [he,sub_sub_cancel,← mul_div_assoc] at h
  rw [lt_div_iff₀ hk]
  apply lt_of_mul_lt_mul_right _ hy.le
  rw [mul_comm v y]
  exact (div_lt_iff₀ hv).mp h

lemma right_of_ratio {c k v y g : ℝ}
    (hc : 0 ≤ c) (hk : 0 < k) (hv : 0 < v) (hy : 0 < y)
    (h : y < c*k*(1-g)) (he : 1-y/v ≤ g) :
    v/k < c := by
  have hu : y < c*k*(y/v) :=
    h.trans_le (mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hc hk.le))
  rw [← mul_div_assoc] at hu
  rw [div_lt_iff₀ hk]
  apply lt_of_mul_lt_mul_right _ hy.le
  rw [mul_comm v y]
  exact (lt_div_iff₀ hv).mp hu

/-- Strict enclosure of the exact supremum between consecutive multiples
of 10^(-33).  Neither endpoint is attained. -/
theorem precise :
    (895530951209085040898990814777983:ℝ)/10^33 < sSup ratios ∧
    sSup ratios < (895530951209085040898990814777984:ℝ)/10^33 := by
  have hA := V.pos_spec (a := A) (by decide +kernel)
  have hl := V.pos_spec (a := lo) (by decide +kernel)
  have hh := V.pos_spec (a := hi) (by decide +kernel)
  obtain ⟨hL,hH⟩ := margins
  simp only [marginL,marginH,V.neg_v,V.add_v,V.sub_v,V.one_v,V.mul_v,rawV_v] at hL hH
  have hlt := lower_pass _ _ _ _ _ _ _ _ _ _ _ hl.le jp.le hA.le norm_upper contact_upper hL
  have hgt := upper_pass _ _ _ _ _ _ _ _ _ hh.le jp.le hA.le norm_lower test_lower hH
  rw [off_eq, show t.v+(T.v-t.v) = T.v by ring] at hlt
  rw [← lo_val,← hi_val,sharp_value.1]
  exact ⟨left_of_ratio jp wp tp hlt center1,
    right_of_ratio hh.le jp wp t_pos hgt (tent_ge t.v t_pos.le)⟩

end Precision
end Lobe.Dual
end
