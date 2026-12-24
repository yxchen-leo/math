module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.LobeTriangles.Moments

/-!
# Evaluating the limiting ratio to 48 places

The comparison proof uses fixed-point arithmetic with 50 decimal places.
Store a number multiplied by 10^22 in that same format. Rescale only after
multiplication and divide by positive integer coefficients directly. The
resulting enclosures keep 72 places without changing the comparison proof.
-/

@[expose] public section
noncomputable section

namespace Lobe.Dual
open Set Real Filter MeasureTheory
open scoped Topology Interval

namespace V

def shrink (a : V) (n : ℕ) : V :=
  ⟨Nat.div a.p n, Nat.div a.q n, Nat.add (Nat.div a.r n) 2,
    a.ok && Nat.blt 0 n, a.v / n, by
    intro h
    obtain ⟨ha,hn⟩ := (Bool.and_eq_true ..).mp h
    have hp : (0:ℝ) < n := by exact_mod_cast Nat.blt_eq.mp hn
    have h₁ := quotb a.p n hp
    have h₂ := quotb a.q n hp
    have h₃ := (quotb a.r n hp).2
    have h₄ := abs_le.mp (a.sound ha)
    simp only [abs_le,div_eq',Nat.add_eq,Nat.cast_add,Nat.cast_ofNat]
    constructor
    · apply le_of_mul_le_mul_right _ hp
      rw [sub_mul,mul_right_comm (a.v/n) _ _,div_mul_cancel₀ _ hp.ne']
      linear_combination h₁.1 + h₂.2 + h₃ + h₄.1
    apply le_of_mul_le_mul_right _ hp
    rw [sub_mul,mul_right_comm (a.v/n) _ _,div_mul_cancel₀ _ hp.ne']
    linear_combination h₁.2 + h₂.1 + h₃ + h₄.2
  ⟩

@[simp] lemma shrink_v (a : V) (n : ℕ) : (a.shrink n).v = a.v / n := rfl

end V

structure Wide where
  core : V

namespace Wide

def S : ℕ := 10000000000000000000000
lemma s_pos : 0 < (S:ℝ) := by norm_num [S]

def v (a : Wide) : ℝ := a.core.v / S

def num (k : ℕ) : Wide := ⟨V.num (Nat.mul k S)⟩
instance (n : ℕ) : OfNat Wide n := ⟨num n⟩
instance : Add Wide := ⟨fun a b => ⟨a.core+b.core⟩⟩
instance : Neg Wide := ⟨fun a => ⟨-a.core⟩⟩
instance : Sub Wide := ⟨fun a b => ⟨a.core-b.core⟩⟩
instance : Mul Wide := ⟨fun a b => ⟨(a.core*b.core).shrink S⟩⟩
def divN (a : Wide) (n : ℕ) : Wide := ⟨a.core.shrink n⟩

@[simp] lemma num_v (k : ℕ) : (num k).v = k := by
  change (V.num (Nat.mul k S)).v / S = _
  rw [V.num_v,Nat.mul_eq,Nat.cast_mul,mul_div_cancel_right₀ _ s_pos.ne']

@[simp] lemma numeral (k : ℕ) : (OfNat.ofNat k : Wide).v = k := num_v k
@[simp] lemma zero_v : (0 : Wide).v = 0 := (num_v 0).trans Nat.cast_zero
@[simp] lemma one_v : (1 : Wide).v = 1 := (num_v 1).trans Nat.cast_one
@[simp] lemma neg_v (a : Wide) : (-a).v = -a.v := neg_div ..
@[simp] lemma add_v (a b : Wide) : (a+b).v = a.v+b.v := add_div ..
@[simp] lemma sub_v (a b : Wide) : (a-b).v = a.v-b.v := sub_div ..

@[simp] lemma mul_v (a b : Wide) : (a*b).v = a.v*b.v := by
  change a.core.v * b.core.v / S / S = _
  unfold v
  ring

@[simp] lemma divN_v (a : Wide) (n : ℕ) : (a.divN n).v = a.v/n := by
  change a.core.v / n / S = _
  unfold v
  ring

@[simp] lemma two_v : (2 : Wide).v = 2 := (num_v 2).trans (by norm_num)

def lt (x y : Wide) := V.lt x.core y.core
lemma lt_of {x y : Wide} (h : x.lt y) : x.v < y.v := div_lt_div_of_pos_right (V.lt_of h) s_pos

def trim (a : Wide) (b : Bool) : Wide := ⟨a.core.restrict b⟩
def ok (a : Wide) := a.core.ok
def small (x : Wide) : Bool := V.below (-2 : Wide).core x.core && V.below x.core (2 : Wide).core

lemma small_spec {x : Wide} (h : x.small) : |x.v| ≤ 2 := by
  obtain ⟨h₁,h₂⟩ := (Bool.and_eq_true ..).mp h
  have le {a b : Wide} (h : V.below a.core b.core) : a.v ≤ b.v :=
    div_le_div_of_nonneg_right (V.le_of h) s_pos.le
  apply abs_le.mpr
  simpa only [neg_v,two_v] using
    And.intro (le (a := -2) (b := x) h₁) (le (a := x) (b := 2) h₂)

def blur (a : Wide) (k : ℕ) (x : ℝ) (h : a.ok → |x-a.v| ≤ k/10^72) : Wide :=
  ⟨a.core.blur k (x*S) (by
    intro ha
    have he := h ha
    have h₁ : x*S - a.core.v = (x-a.v)*S := by
      rw [sub_mul,v,div_mul_cancel₀ _ s_pos.ne']
    rw [h₁,abs_mul,abs_mul,abs_of_pos s_pos,abs_of_pos unitNpos]
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he s_pos.le) unitNpos.le).trans
    norm_num [S,unitN]
    linarith)⟩

@[simp] lemma blur_v (a : Wide) (k : ℕ) (x : ℝ) (h) : (blur a k x h).v = x :=
  mul_div_cancel_right₀ _ s_pos.ne'

def term (x : Wide) : ℕ → Wide
  | 0 => 1
  | n+1 => (term x n * x).divN (n+1)

def series (x : Wide) (f : ℕ → ℕ) : ℕ → Wide
  | 0 => 0
  | n+1 => series x f n + (term x n).divN (f n)

lemma term_v (x : Wide) (n : ℕ) :
    (term x n).v = x.v^n / n.factorial := by
  induction n with
  | zero => simp [term]
  | succ n ih =>
    rw [term,divN_v,mul_v,ih,pow_succ,Nat.factorial_succ,Nat.cast_mul]
    ring

lemma series_v (x : Wide) (f : ℕ → ℕ) (n : ℕ) :
    (series x f n).v = ∑ i ∈ Finset.range n, x.v^i / i.factorial / (f i) := by
  induction n with
  | zero => simp [series]
  | succ n ih => rw [series,add_v,divN_v,term_v,ih,Finset.sum_range_succ]

lemma expB66 {x : ℝ} (h : |x| ≤ 2) :
    |Real.exp x - ∑ i ∈ Finset.range 66, x^i/(i.factorial:ℝ)| ≤ 1/10^72 := by
  have hx : ‖(x:ℂ)‖ / ↑(66:ℕ).succ ≤ 1/2 := by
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
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h 66)
      (Nat.cast_nonneg _)) (by norm_num : (0:ℝ) ≤ 2)).trans
  norm_num [Nat.factorial]

@[simp] lemma trim_v (x : Wide) (b : Bool) : (x.trim b).v = x.v := rfl

def expo (x : Wide) : Wide :=
  ((series x (fun _ => 1) 66).trim x.small).blur 1 (exp x.v) (by
    intro h
    have hs := small_spec (x:=x) ((Bool.and_eq_true ..).mp h).1
    rw [trim_v,series_v]
    simpa only [Nat.cast_one,div_one] using expB66 hs)

@[simp] lemma expo_v (x : Wide) : (expo x).v = exp x.v := blur_v ..

end Wide
end Lobe.Dual
namespace Lobe.Dual.Profile
open Set Real MeasureTheory
open scoped Interval
open Wide

lemma even_int (k : ℕ) : (∫ x in (-1:ℝ)..1, x^(2*k)) = 2/↑(2*k+1) := by
  rw [integral_pow]
  rw [one_pow,pow_succ,pow_mul]
  norm_num

def poly (d : ℝ) (n i : ℕ) (x : ℝ) :=
  x^(2*n) * ((-d*x^2)^i / i.factorial)

def approx (n : ℕ) (d : Wide) := 2 * series (-d) (fun i => 2*(n+i)+1) 66

lemma moment_term (d : ℝ) (n i : ℕ) :
    (∫ x in (-1:ℝ)..1, poly d n i x) = 2 * ((-d)^i / i.factorial / ↑(2*(n+i)+1)) := by
  have he (x : ℝ) : poly d n i x = ((-d)^i/i.factorial)*x^(2*(n+i)) := by
    unfold poly
    rw [mul_pow,mul_add,pow_add,pow_mul]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,even_int]
  ring

lemma expansion (n : ℕ) (d : Wide) :
    (approx n d).v = ∫ x in (-1:ℝ)..1, x^(2*n) * (∑ i ∈ Finset.range 66,
      (-d.v*x^2)^i / i.factorial) := by
  have he (x : ℝ) : x^(2*n) * (∑ i ∈ Finset.range 66, (-d.v*x^2)^i / i.factorial)
        = ∑ i ∈ Finset.range 66, poly d.v n i x := by rw [Finset.mul_sum]; rfl
  simp_rw [he]
  rw [approx,mul_v,two_v,series_v,neg_v,Finset.mul_sum,intervalIntegral.integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ => (moment_term d.v n i).symm
  intro i _
  exact Continuous.intervalIntegrable (by unfold poly; fun_prop) _ _

lemma expansion_bound (n : ℕ) (d : Wide) (hd : |d.v| ≤ 2) :
    |M n d.v - (approx n d).v| ≤ (2:ℝ)/10^72 := by
  rw [M,expansion,← intervalIntegral.integral_sub]
  case hf => exact Continuous.intervalIntegrable (by unfold weight; fun_prop) _ _
  case hg => exact Continuous.intervalIntegrable (by fun_prop) _ _
  rw [← Real.norm_eq_abs]
  refine le_trans (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := 1/10^72) ?_) (by norm_num)
  intro x hx
  have ha : |x| ≤ 1 := by
    simp only [uIoc,min_eq_left (by norm_num : (-1:ℝ) ≤ 1),
      max_eq_right (by norm_num : (-1:ℝ) ≤ 1),mem_Ioc] at hx
    exact abs_le.mpr ⟨hx.1.le,hx.2⟩
  have hb : |-d.v*x^2| ≤ 2 := by
    rw [abs_mul,abs_neg,abs_pow]
    exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) ha)).trans hd
  rw [Real.norm_eq_abs,weight,← mul_sub,abs_mul,abs_pow]
  exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) ha)).trans (expB66 hb)

def moments (n : ℕ) (d : Wide) :=
  ((approx n d).trim d.small).blur 2 (M n d.v) (by
    intro h
    rw [trim_v,Nat.cast_ofNat]
    exact expansion_bound n d (small_spec ((Bool.and_eq_true ..).mp h).1))

@[simp] lemma moments_v (n : ℕ) (d : Wide) : (moments n d).v = M n d.v := blur_v ..

def dec (p k : ℕ) := (Wide.num p).divN (10^k)

@[simp] lemma dec_v (p k : ℕ) : (dec p k).v = (p:ℝ) / 10^k := by
  rw [dec,divN_v,num_v,Nat.cast_pow,Nat.cast_ofNat]

/-- Use two successive scaled integers to enclose an exact real number. -/
def span (p k : ℕ) (hk : k ≤ 72) (a : ℝ)
    (ha : (dec p k).v < a ∧ a < (dec (p+1) k).v) : Wide :=
  (dec p k).blur (10^(72-k)) a (by
    intro _
    rw [abs_of_pos (sub_pos.mpr ha.1)]
    have hu := ha.2
    rw [dec_v,Nat.cast_add,Nat.cast_one] at hu
    rw [dec_v,Nat.cast_pow,Nat.cast_ofNat,show (10:ℝ)^72 =
      10^(72-k)*10^k from by rw [← pow_add,Nat.sub_add_cancel hk] ]
    rw [← div_div,div_self (by positivity)]
    linarith [show ((p:ℝ)+1)/10^k = p/10^k+1/10^k from add_div ..]
  )

@[simp] lemma span_v (p k : ℕ) (hk : k ≤ 72) (a : ℝ) (ha) :
    (span p k hk a ha).v = a := blur_v ..

def qCheck (d : Wide) (p : ℕ) :=
  (dec p 65 * moments 1 d).lt (moments 2 d) &&
    (moments 2 d).lt (dec (p+1) 65 * moments 1 d)

lemma qChecked (d : Wide) (p : ℕ) (h : qCheck d p) :
    (dec p 65).v < q d.v ∧ q d.v < (dec (p+1) 65).v := by
  obtain ⟨h₁,h₂⟩ := (Bool.and_eq_true ..).mp h
  rw [q,lt_div_iff₀ (mp _ _),div_lt_iff₀ (mp _ _)]
  simpa only [mul_v,moments_v] using And.intro (Wide.lt_of h₁) (Wide.lt_of h₂)

def test (d : Wide) (p : ℕ) (h : qCheck d p) : Wide :=
  let Q := span p 65 (by decide) (q d.v) (qChecked d p h)
  let Z := d*Q
  1 + Q + 2*Z*(1-Q) - expo Z

lemma test_val (d : Wide) (p : ℕ) (h : qCheck d p) : (test d p h).v = Ψ d.v := by
  simp only [test,Ψ,z,sub_v,add_v,mul_v,one_v,two_v,expo_v,span_v]

def d₀ : ℕ := 18802149351978898185943815421326964133899805092904192603789
def low := dec d₀ 58
def high := dec (d₀+1) 58
def r₀ : ℕ := 46601606961500177853239826469786985656607460391516121249942760074
def r₁ : ℕ := 46601606961500177853239826469786985656607460391516121249942053121

set_option maxRecDepth 9000 in
lemma qLow : qCheck low r₀ := by decide +kernel

set_option maxRecDepth 9000 in
lemma qHigh : qCheck high r₁ := by decide +kernel

set_option maxRecDepth 9000 in
lemma leftSign : (0 : Wide).lt (test low r₀ qLow) := by decide +kernel

set_option maxRecDepth 9000 in
lemma rightSign : (test high r₁ qHigh).lt 0 := by decide +kernel

theorem D_enclosure : low.v < D.v ∧ D.v < high.v := by
  have h₁ : 0 < Ψ low.v := by simpa only [zero_v,test_val] using Wide.lt_of leftSign
  have h₂ : Ψ high.v < 0 := by simpa only [zero_v,test_val] using Wide.lt_of rightSign
  constructor
  · by_contra! h
    rcases h.eq_or_lt with h|h
    · rw [← h,root] at h₁
      exact h₁.false
    exact h₁.not_ge (right h).le
  by_contra! h
  rcases h.eq_or_lt with h|h
  · rw [h,root] at h₂
    exact h₂.false
  exact h₂.not_ge (left (by rw [high,dec_v]; positivity) h).le

def t₀ : ℕ := 6826536966976753862368653462451264724177109612672835120
def narrowD := span d₀ 58 (by decide) D.v D_enclosure

lemma T_enclosure : (dec t₀ 55).v < T.v ∧ T.v < (dec (t₀+1) 55).v := by
  have he := sqT.trans (xsq_eq D.v)
  have h₁ := (qChecked high r₁ qHigh).1.trans (q_anti D_enclosure.2)
  have h₂ := (q_anti D_enclosure.1).trans (qChecked low r₀ qLow).2
  rw [← he] at h₁ h₂
  constructor
  · have ha : (dec t₀ 55).v^2 < (dec r₁ 65).v := by norm_num [t₀,r₁]
    nlinarith [tp]
  have hb : (dec (r₀+1) 65).v < (dec (t₀+1) 55).v^2 := by norm_num [t₀,r₀]
  have : 0 < (dec (t₀+1) 55).v := by rw [dec_v]; positivity
  nlinarith

def narrowT := span t₀ 55 (by decide) T.v T_enclosure

def numerator := narrowT
def denominator :=
  let u := narrowT*narrowT
  (1-(1-u)*expo (-narrowD*u))*(moments 0 narrowD - moments 1 narrowD)

lemma narrowD_v : narrowD.v = D.v := span_v d₀ 58 (by decide) D.v D_enclosure
lemma narrowT_v : narrowT.v = T.v := span_v t₀ 55 (by decide) T.v T_enclosure
lemma numerator_v : numerator.v = T.v := narrowT_v

lemma denominator_v : denominator.v = T.v / W.v * J.v := by
  simp only [denominator,narrowD_v,narrowT_v,sub_v,mul_v,neg_v,one_v,expo_v,moments_v]
  rw [← sq,← den_eq]
  change (1-ker D.v T.v)*J.v = _
  rw [center1,sub_sub_cancel]

def rN : ℕ := 895530951209085040898990814777983917584743713411
def lowerRatio := dec rN 48
def upperRatio := dec (rN+1) 48

set_option maxRecDepth 9000 in
lemma lower_ok : (lowerRatio * denominator).lt numerator := by decide +kernel

set_option maxRecDepth 9000 in
lemma upper_ok : numerator.lt (upperRatio * denominator) := by decide +kernel

theorem rigorous_digits : lowerRatio.v < W.v/J.v ∧ W.v/J.v < upperRatio.v := by
  have h := Wide.lt_of lower_ok
  have h' := Wide.lt_of upper_ok
  rw [mul_v,numerator_v] at h h'
  have hp : 0 < denominator.v := denominator_v.symm ▸ mul_pos (div_pos tp wp) jp
  have he : W.v/J.v = T.v/denominator.v := by
    rw [denominator_v]
    field_simp [wp.ne',jp.ne',tp.ne']
  rw [he]
  exact ⟨(lt_div_iff₀ hp).2 h,(div_lt_iff₀ hp).2 h'⟩

theorem digits48 :
    (895530951209085040898990814777983917584743713411:ℝ) / 10^48 < W.v/J.v ∧
    W.v/J.v < 895530951209085040898990814777983917584743713412 / 10^48 := by
  have h := rigorous_digits
  norm_num [lowerRatio,upperRatio,rN] at h ⊢
  exact h

end Lobe.Dual.Profile
end
