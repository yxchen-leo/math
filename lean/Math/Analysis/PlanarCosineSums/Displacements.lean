module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Analysis.PlanarCosineSums.PeriodLattice

-- Reorganized for Lean 4.35.0. See NOTICE for sources and credits.

@[expose] public section

-- 13. Rational bounds on sine and cosine by iterating the derivative test.
noncomputable section
namespace HexWave
open Real Set Filter Finset
open scoped Topology

lemma derive_nn (f g : ℝ → ℝ) (h : ∀ t, HasDerivAt f (g t) t)
    (h0 : f 0 = 0) (p : ∀ t : ℝ, 0 ≤ t → 0 ≤ g t) : ∀ t : ℝ, 0 ≤ t → 0 ≤ f t := by
  have hm : MonotoneOn f (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun t _ => (h t).continuousAt.continuousWithinAt)
    (fun t _ => (h t).differentiableAt.differentiableWithinAt)
    (fun t ht => by rw [(h t).deriv]; exact p t (interior_subset ht))
  intro t ht
  exact h0.ge.trans (hm (show (0:ℝ) ∈ Set.Ici 0 by simp) ht ht)

def err0 (t : ℝ) := 1 - Real.cos t

lemma err0_nn (t : ℝ) (_ : 0 ≤ t) : 0 ≤ err0 t := sub_nonneg.mpr (cos_le_one _)

def err1 (t : ℝ) := (1 * t) / 1 - Real.sin t

set_option maxHeartbeats 800000 in
lemma err1_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ err1 t := by
  refine derive_nn err1 err0 ?_ (by norm_num [err1]) err0_nn
  intro t
  have e := (((hasDerivAt_id' t).const_mul (1:ℝ)).div_const (1:ℝ)).sub (Real.hasDerivAt_sin t)
  convert e using 1
  all_goals first | rfl | (unfold err0; ring)

def err2 (t : ℝ) := Real.cos t - (2 - 1 * t ^ 2) / 2

set_option maxHeartbeats 800000 in
lemma err2_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ err2 t := by
  refine derive_nn err2 err1 ?_ (by norm_num [err2]) err1_nn
  intro t
  have e := (Real.hasDerivAt_cos t).sub (((hasDerivAt_const (x := t) (2 : ℝ)).sub
    (((hasDerivAt_id' t).pow 2).const_mul (1:ℝ))).div_const (2:ℝ))
  convert e using 1
  all_goals first | rfl | (unfold err1; ring)

def err3 (t : ℝ) := Real.sin t - (6 * t - 1 * t ^ 3) / 6

set_option maxHeartbeats 800000 in
lemma err3_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ err3 t := by
  refine derive_nn err3 err2 ?_ (by norm_num [err3]) err2_nn
  intro t
  have e := (Real.hasDerivAt_sin t).sub ((((hasDerivAt_id' t).const_mul (6:ℝ)).sub
    (((hasDerivAt_id' t).pow 3).const_mul (1:ℝ))).div_const (6:ℝ))
  convert e using 1
  all_goals first | rfl | (unfold err2; ring)

def err4 (t : ℝ) := (24 - 12 * t ^ 2 + 1 * t ^ 4) / 24 - Real.cos t

set_option maxHeartbeats 800000 in
lemma err4_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ err4 t := by
  refine derive_nn err4 err3 ?_ (by norm_num [err4]) err3_nn
  intro t
  have e := ((((hasDerivAt_const (x := t) (24 : ℝ)).sub
    (((hasDerivAt_id' t).pow 2).const_mul (12:ℝ))).add
    (((hasDerivAt_id' t).pow 4).const_mul (1:ℝ))).div_const (24:ℝ)).sub (Real.hasDerivAt_cos t)
  convert e using 1
  all_goals first | rfl | (unfold err3; ring)

def err5 (t : ℝ) := (120 * t - 20 * t ^ 3 + 1 * t ^ 5) / 120 - Real.sin t

set_option maxHeartbeats 800000 in
lemma err5_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ err5 t := by
  refine derive_nn err5 err4 ?_ (by norm_num [err5]) err4_nn
  intro t
  have e := (((((hasDerivAt_id' t).const_mul (120:ℝ)).sub
    (((hasDerivAt_id' t).pow 3).const_mul (20:ℝ))).add
    (((hasDerivAt_id' t).pow 5).const_mul (1:ℝ))).div_const (120:ℝ)).sub (Real.hasDerivAt_sin t)
  convert e using 1
  all_goals first | rfl | (unfold err4; ring)

def err6 (t : ℝ) := Real.cos t - (720 - 360 * t ^ 2 + 30 * t ^ 4 - 1 * t ^ 6) / 720

set_option maxHeartbeats 800000 in
lemma err6_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ err6 t := by
  refine derive_nn err6 err5 ?_ (by norm_num [err6]) err5_nn
  intro t
  have e := (Real.hasDerivAt_cos t).sub (((((hasDerivAt_const (x := t) (720 : ℝ)).sub
    (((hasDerivAt_id' t).pow 2).const_mul (360:ℝ))).add
    (((hasDerivAt_id' t).pow 4).const_mul (30:ℝ))).sub
    (((hasDerivAt_id' t).pow 6).const_mul (1:ℝ))).div_const (720:ℝ))
  convert e using 1
  all_goals first | rfl | (unfold err5; ring)

def err7 (t : ℝ) := Real.sin t - (5040 * t - 840 * t ^ 3 + 42 * t ^ 5 - 1 * t ^ 7) / 5040

set_option maxHeartbeats 800000 in
lemma err7_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ err7 t := by
  refine derive_nn err7 err6 ?_ (by norm_num [err7]) err6_nn
  intro t
  have e := (Real.hasDerivAt_sin t).sub ((((((hasDerivAt_id' t).const_mul (5040:ℝ)).sub
    (((hasDerivAt_id' t).pow 3).const_mul (840:ℝ))).add
    (((hasDerivAt_id' t).pow 5).const_mul (42:ℝ))).sub
    (((hasDerivAt_id' t).pow 7).const_mul (1:ℝ))).div_const (5040:ℝ))
  convert e using 1
  all_goals first | rfl | (unfold err6; ring)

def err8 (t : ℝ) := (40320 - 20160 * t ^ 2 + 1680 * t ^ 4 - 56 * t ^ 6 + 1 * t ^ 8) / 40320 - Real.cos t

set_option maxHeartbeats 800000 in
lemma err8_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ err8 t := by
  refine derive_nn err8 err7 ?_ (by norm_num [err8]) err7_nn
  intro t
  have e := ((((((hasDerivAt_const (x := t) (40320 : ℝ)).sub
    (((hasDerivAt_id' t).pow 2).const_mul (20160:ℝ))).add
    (((hasDerivAt_id' t).pow 4).const_mul (1680:ℝ))).sub
    (((hasDerivAt_id' t).pow 6).const_mul (56:ℝ))).add
    (((hasDerivAt_id' t).pow 8).const_mul (1:ℝ))).div_const (40320:ℝ)).sub (Real.hasDerivAt_cos t)
  convert e using 1
  all_goals first | rfl | (unfold err7; ring)

def err9 (t : ℝ) := (362880 * t - 60480 * t ^ 3 + 3024 * t ^ 5 - 72 * t ^ 7 + 1 * t ^ 9) / 362880 - Real.sin t

set_option maxHeartbeats 800000 in
lemma err9_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ err9 t := by
  refine derive_nn err9 err8 ?_ (by norm_num [err9]) err8_nn
  intro t
  have e := (((((((hasDerivAt_id' t).const_mul (362880:ℝ)).sub
    (((hasDerivAt_id' t).pow 3).const_mul (60480:ℝ))).add
    (((hasDerivAt_id' t).pow 5).const_mul (3024:ℝ))).sub
    (((hasDerivAt_id' t).pow 7).const_mul (72:ℝ))).add
    (((hasDerivAt_id' t).pow 9).const_mul (1:ℝ))).div_const (362880:ℝ)).sub (Real.hasDerivAt_sin t)
  convert e using 1
  all_goals first | rfl | (unfold err8; ring)

def err10 (t : ℝ) := Real.cos t - (3628800 - 1814400 * t ^ 2 + 151200 * t ^ 4 - 5040 * t ^ 6 + 90 * t ^ 8 - 1 * t ^ 10) / 3628800

set_option maxHeartbeats 800000 in
lemma err10_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ err10 t := by
  refine derive_nn err10 err9 ?_ (by norm_num [err10]) err9_nn
  intro t
  have e := (Real.hasDerivAt_cos t).sub (((((((hasDerivAt_const (x := t) (3628800 : ℝ)).sub
    (((hasDerivAt_id' t).pow 2).const_mul (1814400:ℝ))).add
    (((hasDerivAt_id' t).pow 4).const_mul (151200:ℝ))).sub
    (((hasDerivAt_id' t).pow 6).const_mul (5040:ℝ))).add
    (((hasDerivAt_id' t).pow 8).const_mul (90:ℝ))).sub
    (((hasDerivAt_id' t).pow 10).const_mul (1:ℝ))).div_const (3628800:ℝ))
  convert e using 1
  all_goals first | rfl | (unfold err9; ring)

def err11 (t : ℝ) := Real.sin t - (39916800 * t - 6652800 * t ^ 3 + 332640 * t ^ 5 - 7920 * t ^ 7 + 110 * t ^ 9 - 1 * t ^ 11) / 39916800

set_option maxHeartbeats 800000 in
lemma err11_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ err11 t := by
  refine derive_nn err11 err10 ?_ (by norm_num [err11]) err10_nn
  intro t
  have e := (Real.hasDerivAt_sin t).sub ((((((((hasDerivAt_id' t).const_mul (39916800:ℝ)).sub
    (((hasDerivAt_id' t).pow 3).const_mul (6652800:ℝ))).add
    (((hasDerivAt_id' t).pow 5).const_mul (332640:ℝ))).sub
    (((hasDerivAt_id' t).pow 7).const_mul (7920:ℝ))).add
    (((hasDerivAt_id' t).pow 9).const_mul (110:ℝ))).sub
    (((hasDerivAt_id' t).pow 11).const_mul (1:ℝ))).div_const (39916800:ℝ))
  convert e using 1
  all_goals first | rfl | (unfold err10; ring)

def err12 (t : ℝ) := (479001600 - 239500800 * t ^ 2 + 19958400 * t ^ 4 - 665280 * t ^ 6 + 11880 * t ^ 8 - 132 * t ^ 10 + 1 * t ^ 12) / 479001600 - Real.cos t

set_option maxHeartbeats 800000 in
lemma err12_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ err12 t := by
  refine derive_nn err12 err11 ?_ (by norm_num [err12]) err11_nn
  intro t
  have e := ((((((((hasDerivAt_const (x := t) (479001600 : ℝ)).sub
    (((hasDerivAt_id' t).pow 2).const_mul (239500800:ℝ))).add
    (((hasDerivAt_id' t).pow 4).const_mul (19958400:ℝ))).sub
    (((hasDerivAt_id' t).pow 6).const_mul (665280:ℝ))).add
    (((hasDerivAt_id' t).pow 8).const_mul (11880:ℝ))).sub
    (((hasDerivAt_id' t).pow 10).const_mul (132:ℝ))).add
    (((hasDerivAt_id' t).pow 12).const_mul (1:ℝ))).div_const (479001600:ℝ)).sub (Real.hasDerivAt_cos t)
  convert e using 1
  all_goals first | rfl | (unfold err11; ring)

def err13 (t : ℝ) := (6227020800 * t - 1037836800 * t ^ 3 + 51891840 * t ^ 5 - 1235520 * t ^ 7 + 17160 * t ^ 9 - 156 * t ^ 11 + 1 * t ^ 13) / 6227020800 - Real.sin t

set_option maxHeartbeats 800000 in
lemma err13_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ err13 t := by
  refine derive_nn err13 err12 ?_ (by norm_num [err13]) err12_nn
  intro t
  have e := (((((((((hasDerivAt_id' t).const_mul (6227020800:ℝ)).sub
    (((hasDerivAt_id' t).pow 3).const_mul (1037836800:ℝ))).add
    (((hasDerivAt_id' t).pow 5).const_mul (51891840:ℝ))).sub
    (((hasDerivAt_id' t).pow 7).const_mul (1235520:ℝ))).add
    (((hasDerivAt_id' t).pow 9).const_mul (17160:ℝ))).sub
    (((hasDerivAt_id' t).pow 11).const_mul (156:ℝ))).add
    (((hasDerivAt_id' t).pow 13).const_mul (1:ℝ))).div_const (6227020800:ℝ)).sub (Real.hasDerivAt_sin t)
  convert e using 1
  all_goals first | rfl | (unfold err12; ring)

lemma atR : -32330/100000 < cos (19/10) ∧ cos (19/10) < -32328/100000 ∧
    94629/100000 < sin (19/10) ∧ sin (19/10) < 94631/100000 := by
  have a := err10_nn (19/10) (by norm_num)
  have b := err11_nn (19/10) (by norm_num)
  have c := err12_nn (19/10) (by norm_num)
  have d := err13_nn (19/10) (by norm_num)
  norm_num [err10,err11,err12,err13] at a b c d
  refine ⟨?_,?_,?_,?_⟩ <;> linarith
def cubic (t : ℝ) : ℝ :=
  (5284718494769082753 - 1591826344467747147 * t + 270600740354304936 * t ^ 2 - 35413038705058576 * t ^ 3) / 1871100000000000000

def quadCos (t : ℝ) : ℝ :=
  (369600000000000000 - 2081321056136768583 * t + 1468397329201633205 * t ^ 2) / 369600000000000000

set_option maxHeartbeats 5500000 in
lemma cubic_pos (t : ℝ) (hl : 0 ≤ t) (hu : t ≤ 1) :
    0 < cubic t := by
  have a : 0 ≤ t - 0 := sub_nonneg.mpr hl
  have b : 0 ≤ 1 - t := sub_nonneg.mpr hu
  have e : cubic t = 1964039925975290983/1871100000000000000 +
        (3320678568793791770 * (1 - t) ^ 3
        + 8370209361913628163 * (t - 0) * (1 - t) ^ 2
        + 7048983757800185952 * (t - 0) ^ 2 * (1 - t)
        + 1964039925975290983 * (t - 0) ^ 3) / 1871100000000000000 := by
    unfold cubic
    ring
  rw [e]
  positivity

set_option maxHeartbeats 2000000 in
lemma dir_cos (a : ℝ) (ha : a^2 ≤ 1) :
    cos (19/5*a) ≤ quadCos (a^2) := by
  have h := err12_nn |19/5*a| (abs_nonneg _)
  unfold err12 at h
  rw [Real.cos_abs,show |19/5*a|^12 = (19/5*a)^12 from Even.pow_abs (by decide) _,
    show |19/5*a|^10 = (19/5*a)^10 from Even.pow_abs (by decide) _,
    show |19/5*a|^8 = (19/5*a)^8 from Even.pow_abs (by decide) _,
    show |19/5*a|^6 = (19/5*a)^6 from Even.pow_abs (by decide) _,
    show |19/5*a|^4 = (19/5*a)^4 from Even.pow_abs (by decide) _,sq_abs] at h
  have b := mul_nonneg (mul_nonneg (sq_nonneg a) (sq_nonneg (a^2-3/4)))
    (cubic_pos _ (sq_nonneg a) ha).le
  unfold cubic at b
  unfold quadCos
  linarith only [h,b]

lemma dir_mean (a b c : ℝ) (h : a^2+b^2+c^2=3/2) (h' : a^4+b^4+c^4=9/8) :
    quadCos (a^2)+quadCos (b^2)+quadCos (c^2) ≤ -(3*13/40) := by
  unfold quadCos
  linarith

end HexWave
end

-- 14. Comparison of the three displacements at distance 19/5.
noncomputable section
namespace HexWave
open Real Set Filter Finset
open scoped Topology

def hop (u : Plane) : Plane := (-(19/5):ℝ) • u

lemma three_cos {v u : Plane} (hv : dot v v = 1) (hu : dot u u = 1) :
    cos (dot v (hop u)) + cos (dot v (hop (rot u))) + cos (dot v (hop (rot (rot u))))
      ≤ -(3*13/40) := by
  have h := dot_rot_form v u
  rw [hv,hu] at h
  have hs : dot v u + dot v (rot u) + dot v (rot (rot u)) = 0 := by
    rw [← dot_add,← dot_add,rot_total,dot_zero]
  have hr : dot v (rot (rot u)) = -(dot v u + dot v (rot u)) :=
    eq_neg_of_add_eq_zero_right hs
  have h2 : (dot v u)^2+(dot v (rot u))^2+(dot v (rot (rot u)))^2 = 3/2 := by
    rw [hr]
    linarith only [h]
  have h4 : (dot v u)^4+(dot v (rot u))^4+(dot v (rot (rot u)))^4 = 9/8 := by
    have hh := congrArg (fun x : ℝ => x^2) h2
    rw [hr] at hh ⊢
    linarith only [hh]
  have hu' (w : Plane) (hw : dot w w = 1) :
      cos (dot v (hop w)) ≤ quadCos ((dot v w)^2) := by
    rw [hop,dot_smul,neg_mul,Real.cos_neg]
    apply dir_cos
    simpa only [hv,hw,mul_one] using dot_sq_le v w
  exact (add_le_add (add_le_add (hu' u hu) (hu' _ (by rw [rot_dot,hu])))
    (hu' _ (by rw [rot_dot,rot_dot,hu]))).trans (dir_mean _ _ _ h2 h4)

lemma corr_sum (s : Finset Plane) (h : Shell s) (c : Coefs) {u : Plane}
    (hu : dot u u = 1) :
    corr s c (hop u)+corr s c (hop (rot u))+corr s c (hop (rot (rot u))) ≤
      -(3*13/40)*mass s c := by
  unfold corr mass
  rw [← sum_add_distrib,← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro v hv
  rw [← mul_add,← mul_add,mul_comm (-(3*13/40))]
  exact mul_le_mul_of_nonneg_left (three_cos (h.unit _ hv) hu) (sq_nonneg _)

def axR := cos (19/5)+2*cos (19/10)
def ayR := 2*sin (19/10)-sin (19/5)
def betaR := (axR+√3*ayR)/3
def gammaR := (ayR-√3*axR)/3

lemma bounds_R : 193/200 < betaR ∧ betaR < 1 ∧ 83/50 < gammaR ∧ gammaR < √3 := by
  obtain ⟨ht,ht',hv,hv'⟩ := atR
  have a : -(14376/10000) ≤ axR ∧ axR ≤ -(14374/10000) := by
    unfold axR
    rw [show (19:ℝ)/5=2*(19/10) from by norm_num,cos_two_mul]
    constructor <;> nlinarith
  have b : 25044/10000 ≤ ayR ∧ ayR ≤ 25047/10000 := by
    unfold ayR
    rw [show (19:ℝ)/5=2*(19/10) from by norm_num,sin_two_mul]
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hv.le) (sub_nonneg.mpr ht'.le),
      mul_nonneg (sub_nonneg.mpr hv'.le) (sub_nonneg.mpr ht.le)]
  have f1 := mul_le_mul rt_lo.le b.1 (by norm_num) (sqrt_nonneg 3)
  have f2 := mul_le_mul rt_hi.le b.2 (by linarith [b.1]) (by norm_num)
  have f3 := mul_le_mul rt_lo.le (neg_le_neg a.2) (by norm_num) (sqrt_nonneg 3)
  have f4 := mul_le_mul rt_hi.le (neg_le_neg a.1) (by linarith [a.2]) (by norm_num)
  unfold betaR gammaR
  refine ⟨?_,?_,?_,?_⟩ <;> linarith [a.1,a.2,b.1,b.2,rt_lo]

lemma angle_cos (d : ℝ) :
    2*cos (2*π/3+d) = -(cos d+√3*sin d) := by
  rw [show 2*π/3 = π-π/3 from by ring,cos_add,cos_pi_sub,sin_pi_sub,
    cos_pi_div_three,sin_pi_div_three]
  ring

lemma angle_sum (d : ℝ) :
    2*(cos (2*π/3+d+-(19/5))+2*cos (2*π/3+d+19/10)) =
    -3*(betaR*cos d-gammaR*sin d) := by
  unfold betaR gammaR axR ayR
  rw [show 2*π/3 = π-π/3 from by ring,cos_add,cos_add (π-π/3+d),cos_add,sin_add,
    cos_pi_sub,sin_pi_sub,cos_pi_div_three,sin_pi_div_three,cos_neg,sin_neg]
  ring

set_option maxHeartbeats 800000 in
lemma polar_bnd {p C S : ℝ} (hp : 2/5 ≤ p) (hp' : p ≤ 1)
    (hc : 1/2 ≤ C) (hs : 0 ≤ S) (hcs : S^2+C^2=1) :
    (1-p*(C+√3*S))*(1-p*(betaR*C-gammaR*S)) ≤ (1-p)*(1-193/200*p) := by
  obtain ⟨b0,b1,c0,c1⟩ := bounds_R
  have hc' : C ≤ 1 := by nlinarith [sq_nonneg S]
  have a : 0 ≤ p*C := mul_nonneg (by linarith) (by linarith)
  have a' : p*C ≤ 1 := by nlinarith
  have f : gammaR-√3+p*C*(√3*betaR-gammaR) ≤ 0 := by
    have e := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr a') (sub_nonpos.mpr c1.le)
    have t := mul_nonpos_of_nonneg_of_nonpos a (mul_nonpos_of_nonneg_of_nonpos (sqrt_nonneg 3)
      (sub_nonpos.mpr b1.le))
    linarith only [e,t]
  have h : 3*(1-C) ≤ 2*S^2 := by nlinarith
  have g : 4/3 ≤ p*(betaR+√3*gammaR) := by
    have k := mul_le_mul rt_lo.le c0.le (by norm_num) (sqrt_nonneg _)
    have h' : (10/3:ℝ) ≤ betaR+√3*gammaR := by linarith
    exact (show (4:ℝ)/3=2/5*(10/3) from by norm_num).trans_le
      (mul_le_mul hp h' (by norm_num) (by linarith))
  have t : (1+betaR)*(1-C)-p*(betaR+√3*gammaR)*S^2+
      S*(gammaR-√3+p*C*(√3*betaR-gammaR)) ≤ 0 := by
    linarith only [mul_le_mul_of_nonneg_right (show 1+betaR ≤ 2 by linarith)
      (sub_nonneg.mpr hc'),h,mul_le_mul_of_nonneg_right g (sq_nonneg S),
      mul_nonpos_of_nonneg_of_nonpos hs f]
  calc
    _ ≤ (1-p)*(1-betaR*p) := by
      have e := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ p by linarith) t
      linear_combination e + (p^2*betaR)*hcs
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hp')
      exact sub_le_sub_left (mul_le_mul_of_nonneg_right b0.le (by linarith)) _

lemma angle_bnd {p d U : ℝ} (hp : p ≤ 1) (hd : 0 ≤ d) (hd' : d ≤ π/3)
    (hu : U ≤ 13/60)
    (h : U ≤ (1-p*(cos d+√3*sin d))*(1-p*(betaR*cos d-gammaR*sin d))) :
    U ≤ (1-p)*(1-193/200*p) := by
  by_cases hb : p ≤ 2/5
  · nlinarith
  have hc : 1/2 ≤ cos d := by
    rw [← Real.cos_pi_div_three]
    exact cos_le_cos_of_nonneg_of_le_pi hd (by linarith [pi_pos]) hd'
  have hs := sin_nonneg_of_nonneg_of_le_pi hd (show d ≤ π by linarith [pi_pos])
  exact h.trans (polar_bnd (le_of_not_ge hb) hp hc hs (sin_sq_add_cos_sq _))

end HexWave
end
