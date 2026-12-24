module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.LobeTriangles.Cells

/-!
# One bound for the whole infinite tail

Write s² = n/A² ≥ 4. We compare the scaled mass on [-2,2] with
two explicit polynomial integrals and use one trial abscissa, 1.058/s.
The estimate covers all exponents simultaneously.
-/
@[expose] public section
noncomputable section
namespace Lobe.Fixed.IntegerOpt
open Set Real MeasureTheory Lobe.Dual
open scoped Interval

lemma tail_power {n : ℕ} (hn : 400 ≤ (n:ℝ)) {y : ℝ} (hy : y^2 ≤ 1) :
    (1-(1/100:ℝ)*y^2)^400 ≤ (1-4*y^2/n)^n := by
  let z := 1-(1/100:ℝ)*y^2
  have hz : 0 < z := by unfold z;linarith
  have hp : 0 < (n:ℝ) := by linarith
  have ht : 400/(n:ℝ) ∈ Icc (0:ℝ) 1 := ⟨by positivity,(div_le_one hp).mpr hn⟩
  have hc := convexOn_exp.2 (mem_univ 0) (mem_univ (log z))
    (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 _)
  simp only [smul_eq_mul,mul_zero,zero_add,Real.exp_zero,mul_one,Real.exp_log hz] at hc
  have he : 1 - 400/(n:ℝ) + 400/n*z = 1-4*y^2/n := by unfold z;ring
  rw [he] at hc
  have h := pow_le_pow_left₀ (Real.exp_pos _).le hc n
  rw [← Real.exp_nat_mul,← mul_assoc,mul_div_cancel₀ _ hp.ne'] at h
  have h' : exp (400 * log z) = z^400 := by
    simpa only [Nat.cast_ofNat,Real.exp_log hz] using Real.exp_nat_mul (log z) 400
  rwa [h'] at h

def scaleFrac (s : ℝ) := 4/s^2

lemma sf {s : ℝ} (hs : 2 ≤ s) : scaleFrac s ∈ Icc (0:ℝ) 1 := by
  have hp : 0 < s^2 := by nlinarith
  exact ⟨div_nonneg (by norm_num) hp.le,(div_le_one hp).mpr (by nlinarith)⟩

lemma tail_point {s A : ℝ} {n : ℕ} (hn : 400 ≤ (n:ℝ)) (hs : 2 ≤ s)
    (he : s^2 = (n:ℝ)*step A) {y : ℝ} (hy : y ∈ Icc (-1:ℝ) 1) :
    (1-scaleFrac s)*cap 400 0 (1/100) y + scaleFrac s*cap 400 1 (1/100) y ≤
      curve A n (2/s*y) := by
  have hp : 0 < (n:ℝ) := by linarith
  have hsp : 0 < s := by linarith
  have hq : y^2 ≤ 1 := by nlinarith [hy.1,hy.2]
  have h := sf hs
  have ht : step A = s^2/(n:ℝ) := (eq_div_iff hp.ne').mpr (by linarith)
  have hl : (2/s*y)^2 = scaleFrac s*y^2 := by unfold scaleFrac;ring
  have hr : step A*(2/s*y)^2 = 4*y^2/n := by
    rw [ht]
    field_simp
    ring
  rw [model]
  simp only [cap,one_mul,zero_mul,sub_zero,hr]
  rw [hl]
  have hnn : 0 ≤ 1-scaleFrac s*y^2 :=
    sub_nonneg.mpr ((mul_le_of_le_one_right h.1 hq).trans h.2)
  rw [← mul_assoc (scaleFrac s),← add_mul,show 1-scaleFrac s+scaleFrac s*(1-y^2) =
    1-scaleFrac s*y^2 by ring]
  exact mul_le_mul_of_nonneg_left (tail_power hn hq) hnn

def tailJ (a : ℝ) := 2 * total 400 43 0 a (1/100)

lemma tailJ_le {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) :
    tailJ a ≤ 2*(∫ y in (-1:ℝ)..1, cap 400 a (1/100) y) := by
  have h := lower 400 0 ha (show (1/100:ℝ) ∈ Icc (0:ℝ) 1 from ⟨by norm_num,by norm_num⟩)
  simp only [integral,mul_zero,pow_zero,one_mul] at h
  exact mul_le_mul_of_nonneg_left h (by norm_num)

lemma tail_mass {A s : ℝ} {n : ℕ} (hA : 1 < A) (hn : 400 ≤ (n:ℝ)) (hs : 2 ≤ s)
    (he : s^2 = (n:ℝ)*step A) :
    (1-scaleFrac s)*tailJ 0 + scaleFrac s*tailJ 1 ≤ s*den A n := by
  have hsp : 0 < s := by linarith
  have hc := div_pos (by norm_num : (0:ℝ)<2) hsp
  have hq := (div_le_one hsp).mpr hs
  have h₀ := ((cap_cont 400 0 (1/100)).intervalIntegrable (-1) 1 (μ:=volume)).const_mul
    (1-scaleFrac s)
  have h₁ := ((cap_cont 400 1 (1/100)).intervalIntegrable (-1) 1 (μ:=volume)).const_mul
    (scaleFrac s)
  have hf : Continuous (fun y => curve A n (2/s*y)) :=
    (curve_cont A n).comp (continuous_const.mul continuous_id')
  have hm := intervalIntegral.integral_mono_on (by norm_num : (-1:ℝ) ≤ 1)
    (h₀.add h₁) (hf.intervalIntegrable ..) (fun _ hy => tail_point hn hs he hy)
  rw [intervalIntegral.integral_add h₀ h₁,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_left _ hc.ne',
    smul_eq_mul,mul_neg_one,mul_one] at hm
  have hp : 0 ≤ᵐ[volume.restrict (Ioc (-1:ℝ) 1)] curve A n := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy using
      curve_nonneg hA n ⟨hy.1.le,hy.2⟩
  have ht := intervalIntegral.integral_mono_interval (neg_le_neg hq) (neg_le_self hc.le) hq
    hp ((curve_cont A n).intervalIntegrable ..)
  have hd := sf hs
  have hle := add_le_add (mul_le_mul_of_nonneg_left (tailJ_le (a:=0) ⟨le_rfl,zero_le_one⟩)
    (sub_nonneg.mpr hd.2)) (mul_le_mul_of_nonneg_left (tailJ_le (a:=1) ⟨zero_le_one,le_rfl⟩) hd.1)
  have ht' := hm.trans (mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr hc.le))
  change _ ≤ (2/s)⁻¹*den A n at ht'
  rw [inv_div] at ht'
  linarith only [hle,ht']

lemma tail_height {A s X : ℝ} {n : ℕ} (hA : 1 < A) (hs : 2 ≤ s)
    (he : s^2 = (n:ℝ)*step A) (hx : X/s ∈ Icc (0:ℝ) 1) :
    (1-scaleFrac s)*(1-exp (-(X^2))) +
      scaleFrac s*(1-(1-X^2/4)*exp (-(X^2))) ≤ 1-curve A n (X/s) := by
  have hp : 0 < s := by linarith
  have h := base_pos (step_mem hA) (y:=X/s) ⟨by linarith [hx.1],hx.2⟩
  have hm : 1-step A*(X/s)^2 ≤ exp (-(step A*(X/s)^2)) := by
    rw [sub_eq_neg_add]
    exact Real.add_one_le_exp _
  have hpow := pow_le_pow_left₀ h.le hm n
  have heq : (n:ℝ)*(-(step A*(X/s)^2)) = -(X^2) := by
    rw [mul_neg,← mul_assoc,← he,div_pow,mul_div_cancel₀ _ (sq_pos_of_pos hp).ne']
  rw [← Real.exp_nat_mul,heq] at hpow
  have hi : (X/s)^2 = scaleFrac s*(X^2/4) := by
    rw [div_pow,scaleFrac]
    ring
  have hb := mul_le_mul_of_nonneg_left hpow (show 0 ≤ 1-(X/s)^2 by nlinarith [hx.1,hx.2])
  rw [model,cap,one_mul]
  rw [hi] at hb ⊢
  linarith only [hb]

def X : ℝ := 529/500
def rate : ℝ := 895/1000
def tailTrial : V := 529/500
def tailC : V := 895/1000
def massV (a : V) : V := 2 * boundV 400 43 0 a (1/100)
def tx := V.exp (-(tailTrial^2))

def margins : Bool :=
  V.lt 0 (massV 1) && V.lt (massV 1) (massV 0) &&
  V.lt tailTrial (tailC*massV 0*(1-tx)) &&
  V.lt tailTrial (tailC*massV 1*(1-(1-tailTrial^2/4)*tx))

set_option maxRecDepth 12000 in
lemma margins_ok : margins := by decide +kernel

lemma tv : tailTrial.v = X := by
  rw [tailTrial,V.div_v]
  change ((529:ℕ):ℝ) / ((500:ℕ):ℝ) = _
  norm_num [X]

lemma rv : tailC.v = rate := by
  rw [tailC,V.div_v]
  change ((895:ℕ):ℝ) / ((1000:ℕ):ℝ) = _
  norm_num [rate]

lemma mv (a : V) : (massV a).v = tailJ a.v := by
  rw [massV,V.mul_v,V.v2,boundV_v,V.div_v,V.one_v]
  change 2*total 400 43 0 a.v (1/((100:ℕ):ℝ)) = _
  norm_num [tailJ]

lemma tail_constants :
    0 < tailJ 1 ∧ tailJ 1 ≤ tailJ 0 ∧
    X < rate * tailJ 0 * (1-exp (-(X^2))) ∧
    X < rate * tailJ 1 * (1-(1-X^2/4)*exp (-(X^2))) := by
  have h := margins_ok
  simp only [margins,Bool.and_eq_true] at h
  obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ := h
  have he : tx.v = exp (-(X^2)) := by rw [tx,V.exp_v,V.neg_v,V.pow_v,tv]
  have h4 : (4:V).v = 4 := by change ((4:ℕ):ℝ) = _; norm_num
  have hres := And.intro (V.lt_of h₁)
    (And.intro (V.lt_of h₂).le (And.intro (V.lt_of h₃) (V.lt_of h₄)))
  simpa only [V.mul_v,V.sub_v,V.zero_v,V.one_v,mv,tv,he,rv,V.pow_v,V.div_v,h4] using hres

lemma tail_meets {A s : ℝ} {n : ℕ} (hA : 1 < A) (hn : 400 ≤ (n:ℝ)) (hs : 2 ≤ s)
    (he : s^2 = (n:ℝ)*step A) :
    ∀ z ∈ tents A n, score A n z < rate := by
  have hsp : 0 < s := by linarith
  have hx : 0 < X/s := div_pos (by norm_num [X]) hsp
  have hx' : X/s ≤ 1 := (div_le_one hsp).mpr (by unfold X;linarith)
  have hc : 0 < rate := by norm_num [rate]
  have ht : (n:ℝ)*step A*(X/s)^2 = X^2 := by
    rw [← he,div_pow,mul_div_cancel₀ _ (sq_pos_of_pos hsp).ne']
  have hg : 1 ≤ 3*(X/s)^2 + 2*((n:ℝ)*step A)*(X/s)^2*(1-(X/s)^2) := by
    rw [mul_assoc 2 _ ((X/s)^2),ht]
    have hi : (X/s)^2 ≤ 1 := by nlinarith
    nlinarith [mul_nonneg (show 0 ≤ X^2-1 by norm_num [X]) (sub_nonneg.mpr hi)]
  refine below hA hc hx hx' hg ?_
  obtain ⟨hK,hJ,h₀,h₁⟩ := tail_constants
  have hf : 1-exp (-(X^2)) ≤ 1-(1-X^2/4)*exp (-(X^2)) :=
    sub_le_sub_left (mul_le_of_le_one_left (Real.exp_pos _).le
      (sub_le_self _ (by positivity))) _
  have hf₀ := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg X)))
  have hi := mix_test hc (sf hs) hJ hK hf hf₀ h₀ h₁
    (tail_mass hA hn hs he) (tail_height hA hs he ⟨hx.le,hx'⟩)
  rw [div_lt_iff₀ hsp]
  linarith only [hi]

theorem tail {A : ℝ} {n : ℕ} (ha : 10 ≤ A) (hn : 4*A^2 ≤ n) :
    ∀ z ∈ tents A n, score A n z < rate := by
  have hA : 1 < A := by linarith
  have hb : 4 ≤ (n:ℝ)*step A := by
    rw [step,← mul_div_assoc,mul_one,le_div_iff₀ (by nlinarith : 0 < A^2)]
    exact hn
  have hp : 0 ≤ (n:ℝ)*step A := by linarith
  have he := Real.sq_sqrt hp
  exact tail_meets hA (by nlinarith) (by nlinarith [Real.sqrt_nonneg ((n:ℝ)*step A)]) he

end Lobe.Fixed.IntegerOpt
end
