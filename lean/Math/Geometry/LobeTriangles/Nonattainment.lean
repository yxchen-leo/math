module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.LobeTriangles.Survey

-- Reorganized for Lean 4.35.0. See NOTICE for sources and credits.

@[expose] public section

/-!
# Nonattainment of the sharp ratio in MathOverflow 441947

The comparison in MO441947 is strict for every individual polynomial.
Equality would force a nonzero polynomial to be the product of a polynomial
and a nonconstant Gaussian on an interval. Differentiating and comparing
degrees rules this out, without any bound on the degree of the original lobe.
-/

noncomputable section
namespace Lobe.Dual.Strict
open Set Real Polynomial MeasureTheory Filter
open OMA.S_mo_441947 (ratios shoulder familyRatios)
open scoped Interval Topology

/-- A nonzero polynomial times a polynomial cannot acquire an extra factor
of X while both of the summands on the other side involve derivatives. -/
lemma degree_obstruction {a b : ℝ[X]} {d : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0) :
    a * derivative b - derivative a * b ≠ C d * (X * (a*b)) := by
  intro h
  have h₁ : (a * derivative b).natDegree ≤ a.natDegree + b.natDegree :=
    natDegree_mul_le.trans (Nat.add_le_add_left
      ((natDegree_derivative_le b).trans (Nat.sub_le ..)) _)
  have h₂ : (derivative a * b).natDegree ≤ a.natDegree + b.natDegree :=
    natDegree_mul_le.trans (Nat.add_le_add_right
      ((natDegree_derivative_le a).trans (Nat.sub_le ..)) _)
  have he := natDegree_sub_le_of_le h₁ h₂
  rw [h,natDegree_C_mul hd,natDegree_X_mul (mul_ne_zero ha hb),natDegree_mul ha hb,max_self] at he
  exact (Nat.not_succ_le_self _) he

lemma no_gaussian {a b : ℝ[X]} (ha : a.eval 0 ≠ 0)
    (h : ∀ x ∈ Ioo (-1:ℝ) 1, a.eval x = b.eval x * exp (-D.v*x^2)) : False := by
  have h₁ : a ≠ 0 := fun he => ha (by simp [he])
  have h₂ : b ≠ 0 := by
    intro e
    exact ha (by rw [h 0 (by norm_num),e]; simp)
  apply degree_obstruction h₁ h₂ (mul_pos (by norm_num : (0:ℝ)<2) dp).ne'
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.Ioo_infinite (show (-1:ℝ) < 1 by norm_num)).mono
  intro x hx
  have he : (fun y => a.eval y) =ᶠ[𝓝 x] (fun y => b.eval y * exp (-D.v*y^2)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy using h y hy
  have hd : HasDerivAt (fun y : ℝ => exp (-D.v*y^2))
      (exp (-D.v*x^2) * (-2*D.v*x)) x := by
    apply HasDerivAt.exp
    convert! (hasDerivAt_pow 2 x).const_mul (-D.v) using 1
    norm_num
    ring
  have he' := (a.hasDerivAt x).unique (((b.hasDerivAt x).mul hd).congr_of_eventuallyEq he)
  change eval x _ = eval x _
  simp only [eval_sub,eval_mul,eval_C,eval_X,he',h x hx]
  ring

def poly (p : Trial) : ℝ[X] :=
  C p.a.v + C p.b.v * X + C p.c.v * X^2 + C p.d.v * X^3

lemma eval_poly (p : Trial) (x : ℝ) : (poly p).eval x = p.val x := by
  simp [poly,Trial.val]

lemma no_polynomial (g : ℝ[X]) (c r v : ℝ) (p : Trial) (hv : 0 < v)
    (h₀ : 0 < g.eval c)
    (h : ∀ x ∈ Ioo (-1:ℝ) 1, v * g.eval (c+r*x) = (p.val x)^2 * ker D.v x) :
    False := by
  let a := C v * g.comp (C c + C r * X)
  let b := (poly p)^2 * (1-X^2)
  apply no_gaussian (a:=a) (b:=b)
  · simp only [a,eval_mul,eval_C,eval_comp,eval_add,eval_X,mul_zero,add_zero]
    exact (mul_pos hv h₀).ne'
  · intro x hx
    simp only [a,b,eval_mul,eval_C,eval_comp,eval_add,eval_X,eval_pow,eval_sub,eval_one,eval_poly]
    rw [h x hx,ker,mul_assoc]

/-- If the one-variable loss vanishes, varying its positive argument
forces that argument to equal the square of the trial value. -/
lemma entropy_equality {x t : ℝ} (hx : -1 ≤ x) (ht : 0 < t)
    (h : t ≤ 1+(2*x-(2/3)*x^3-4/3) + x^2*Real.log t) :
    t = x^2 := by
  let f (v : ℝ) := v - x^2 * Real.log v
  have hs : IsLocalMin f t := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    change t - x^2 * log t ≤ u - x^2 * log u
    linarith only [h,entropy hx (show 0 < u from hu)]
  have hd : HasDerivAt f (1 - x^2 * t⁻¹) t :=
    (hasDerivAt_id' t).sub ((Real.hasDerivAt_log ht.ne').const_mul (x^2))
  have he := hs.hasDerivAt_eq_zero hd
  field_simp at he
  linarith

lemma compare_equality {f F : ℝ → ℝ} {s t x : ℝ} {p : Trial}
    (hp : -1 ≤ p.val x) (hst : s < t) (hx : x ∈ Ioo (-1:ℝ) 1)
    (hf : 0 < f x) (hF : F x = Real.log (f x))
    (h : ker D.v x * compareF p s t F x = (2*W.v/(t-s))*f x) :
    (2*W.v/(t-s))*f x = (p.val x)^2 * ker D.v x := by
  have hk := ker_pos hx
  have hw := wp
  have hr := sub_pos.mpr hst
  have hc : 0 < 2*W.v/(t-s) := by positivity
  have hl : Real.log (ker D.v x) = lg 1 x+lg (-1) x - D.v*x^2 := by
    have h1 : 0 < 1+x := by linarith [hx.1]
    have h2 : 0 < 1-x := by linarith [hx.2]
    simp only [ker,lg,one_mul,neg_one_mul,← sub_eq_add_neg]
    rw [show 1-x^2 = (1+x)*(1-x) by ring,Real.log_mul (mul_pos h1 h2).ne' (Real.exp_pos _).ne',
      Real.log_mul h1.ne' h2.ne',Real.log_exp]
    ring
  have hh : (2*W.v/(t-s))*f x / ker D.v x = compareF p s t F x := by
    rw [← h,mul_comm,mul_div_cancel_right₀ _ hk.ne']
  apply (div_eq_iff hk.ne').mp
  apply entropy_equality hp (div_pos (mul_pos hc hf) hk)
  rw [Real.log_div (mul_pos hc hf).ne' hk.ne',Real.log_mul hc.ne' hf.ne',hl,hh,compareF,hF]
  exact le_of_eq (by ring)

lemma eq_interior {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume (-1:ℝ) 1)
    (hg : IntervalIntegrable g volume (-1:ℝ) 1)
    (cf : ContinuousOn f (Ioo (-1:ℝ) 1)) (cg : ContinuousOn g (Ioo (-1:ℝ) 1))
    (h : ∀ x ∈ Ioo (-1:ℝ) 1, f x ≤ g x) (hr : linI g ≤ linI f) :
    EqOn f g (Ioo (-1:ℝ) 1) := by
  have he := le_antisymm (linI_mono hf hg h) hr
  rw [linI_eq hf,linI_eq hg,intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
    intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
    integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo] at he
  have hm : f ≤ᵐ[volume.restrict (Ioo (-1:ℝ) 1)] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx using h x hx
  have hfi : Integrable f (volume.restrict (Ioo (-1:ℝ) 1)) := hf.1.mono Ioo_subset_Ioc_self le_rfl
  have hgi : Integrable g (volume.restrict (Ioo (-1:ℝ) 1)) := hg.1.mono Ioo_subset_Ioc_self le_rfl
  exact Measure.eqOn_Ioo_of_ae_eq volume ((integral_eq_iff_of_ae_le hfi hgi hm).mp he) cf cg

lemma compare_cont {f F : ℝ → ℝ} (s t : ℝ) (p : Trial)
    (hf : ∀ x ∈ Ioo (-1:ℝ) 1, 0 < f x) (hf' : Continuous f)
    (hF : ∀ x ∈ Ioo (-1:ℝ) 1, F x = Real.log (f x)) :
    ContinuousOn (compareF p s t F) (Ioo (-1:ℝ) 1) := by
  have hlog : ContinuousOn F (Ioo (-1:ℝ) 1) :=
    (hf'.continuousOn.log (fun x hx => (hf x hx).ne')).congr hF
  have h₁ : ContinuousOn (lg 1) (Ioo (-1:ℝ) 1) := by
    apply ContinuousOn.log (by fun_prop)
    intro x hx
    linarith [hx.1]
  have h₂ : ContinuousOn (lg (-1)) (Ioo (-1:ℝ) 1) := by
    apply ContinuousOn.log (by fun_prop)
    intro x hx
    linarith [hx.2]
  have := p.cont
  unfold compareF
  fun_prop

lemma gain_strict {P : ℝ[X]} {c r : ℝ} {F : ℝ → ℝ} {s t : ℝ} {p : Trial}
    (hp : ∀ x ∈ Ioo (-1:ℝ) 1, -1 ≤ p.val x) (hst : s < t)
    (hf : ∀ x ∈ Ioo (-1:ℝ) 1, 0 < P.eval (c+r*x))
    (hF : ∀ x ∈ Ioo (-1:ℝ) 1, F x = Real.log (P.eval (c+r*x))) (hP : Potential F)
    (h : 0 ≤ gain p s t F) :
    J.v < (2*W.v/(t-s))*(∫ x in (-1:ℝ)..1, P.eval (c+r*x)) := by
  let f : ℝ → ℝ := fun x => P.eval (c+r*x)
  have hc : Continuous f := P.continuous.comp (by fun_prop : Continuous (fun x => c+r*x))
  have hi : IntervalIntegrable (compareF p s t F) volume (-1:ℝ) 1 := by
    apply IntervalIntegrable.add
    · have := p.cont
      exact Continuous.intervalIntegrable (by fun_prop) _ _
    · apply IntervalIntegrable.continuousOn_mul _ (p.cont.pow 2).continuousOn
      exact ((((Continuous.intervalIntegrable (u:=fun x : ℝ => D.v*x^2) (by fun_prop) _ _).sub
        (lg_int 1)).sub (lg_int (-1))).add intervalIntegrable_const).add hP.int
  have h1 : 1 ≤ av (compareF p s t F) := by rw [compare_av]; linarith
  rw [av,le_div_iff₀ jp,one_mul] at h1
  have h2 := hi.continuousOn_mul (ker_cont D.v).continuousOn
  have h3 := (hc.intervalIntegrable (-1) 1 (μ:=volume)).const_mul (2*W.v/(t-s))
  have h4 := (ker_cont D.v).continuousOn.mul (compare_cont (f:=f) s t p hf hc hF)
  have h5 := (continuous_const.mul hc : Continuous (fun x => (2*W.v/(t-s))*f x))
  have hw := wp
  have hr := sub_pos.mpr hst
  by_contra! hrev
  have he := eq_interior h2 h3 h4 h5.continuousOn
    (fun _ hx => compare_on (hp _ hx) hst hx (hf _ hx) (hF _ hx)) (by
      rw [linI_eq h3,intervalIntegral.integral_const_mul]
      exact hrev.trans h1)
  apply no_polynomial P c r (2*W.v/(t-s)) p (by positivity)
  · simpa using hf 0 (by norm_num)
  · intro x hx
    exact compare_equality (f:=f) (p:=p) (F:=F) (hp _ hx) hst hx (hf _ hx) (hF _ hx) (he hx)

lemma positive_side {P : ℝ[X]} {c r : ℝ} {i j : Bool} {s t y : ℝ}
    (h : Window i j s t y (fun x => P.eval (c+r*x))) (hy : 0 ≤ y) :
    J.v < 2*W.v/(t-s)*(∫ x in (-1:ℝ)..1, P.eval (c+r*x)) := by
  obtain ⟨f,hf,he,ho⟩ := h.shape
  obtain ⟨p,hp,hg⟩ := Survey.survey Survey.complete Center.center h.s0 h.t1 h.s1 h.t0 h.sl h.tr
    hy ho.yr f hf ho
  exact gain_strict hp (by linarith [h.s1,h.t0]) h.pos he (hf.total i j) hg

lemma integral_strict {P : ℝ[X]} {c r : ℝ} {i j : Bool} {s t y : ℝ}
    (h : Window i j s t y (fun x => P.eval (c+r*x))) :
    J.v < 2*W.v/(t-s)*(∫ x in (-1:ℝ)..1, P.eval (c+r*x)) := by
  rcases le_total 0 y with hy|hy
  · exact positive_side h hy
  have hm : Window j i (-t) (-s) (-y) (fun x => P.eval (c+ -r*x)) := by
    simpa only [neg_mul,mul_neg] using h.mirror
  have he := positive_side hm (neg_nonneg.mpr hy)
  rw [show (fun x => P.eval (c+ -r*x)) = (fun x => P.eval (c+r*(-x))) by
    funext x; rw [mul_neg,neg_mul],
    intervalIntegral.integral_comp_neg (fun x => P.eval (c+r*x)),neg_neg,show -s- -t=t-s by ring] at he
  exact he

lemma compare_lobe_lt {p : ℝ[X]} {a L U : ℝ} (hs : p.Splits)
    (ha : a ∈ Icc (-1:ℝ) 1) (h₁ : L ≤ -1) (h₂ : 1 ≤ U)
    (hL : p.eval L = 0) (hU : p.eval U = 0) (hy : ∀ x ∈ Ioo L U, 0 < p.eval x)
    (hg : 1 ≤ p.eval a)
    (hl : ∀ r ∈ Icc 0 (a-L), shoulder (a+1) r ≤ p.eval (a-r))
    (hr : ∀ r ∈ Icc 0 (U-a), shoulder (1-a) r ≤ p.eval (a+r)) :
    1 / (∫ x in L..U, p.eval x) < W.v/J.v := by
  obtain ⟨w⟩ := frame_exists h₁ h₂
  have hp := w.hp
  have ht : 0 < w.t-w.s := by linarith [w.su,w.tl]
  have hn : 0 ≤ᵐ[volume.restrict (Ioc L U)] (fun x => p.eval x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    change 0 ≤ p.eval x
    rcases hx.2.eq_or_lt with e|h
    · rw [e,hU]
    exact (hy x ⟨hx.1,h⟩).le
  have hm := intervalIntegral.integral_mono_interval w.lower
    (show w.c-w.h ≤ w.c+w.h by linarith) w.upper hn (p.continuous.intervalIntegrable ..)
  have hh := integral_strict (to_window w hs ha hL hU hy hg hl hr)
  have he : 2*W.v/(w.t-w.s)*w.h⁻¹ = W.v := by
    field_simp
    linear_combination W.v*(w.baseL-w.baseR)
  rw [intervalIntegral.integral_comp_add_mul (fun x => p.eval x) hp.ne' w.c,smul_eq_mul,
    show w.c+w.h*(-1) = w.c-w.h by ring,mul_one,← mul_assoc,he] at hh
  have hu := hh.trans_le (mul_le_mul_of_nonneg_left hm wp.le)
  have hpos : 0 < ∫ x in L..U, p.eval x :=
    pos_of_mul_pos_right (jp.trans hu) wp.le
  rw [div_lt_div_iff₀ hpos jp,one_mul]
  exact hu

/-- Every attainable ratio is strictly below the least upper bound. -/
theorem strict_upper {r : ℝ} (hr : r ∈ ratios) : r < sSup ratios := by
  rw [sharp_value.1]
  rcases hr with ⟨p,a,L,U,hs,ha,h₁,h₂,hL,hU,hy,hg,hl,hr,rfl⟩
  exact compare_lobe_lt hs ha h₁ h₂ hL hU hy hg hl hr

theorem not_attained : sSup ratios ∉ ratios := fun h => lt_irrefl _ (strict_upper h)

/-- Each attainable ratio is beaten by an actual triangle from every
sufficiently large member of the proposed family, varying the exponent. -/
theorem eventually_improved {r : ℝ} (hr : r ∈ ratios) :
    ∀ᶠ A : ℝ in atTop, ∃ u ∈ familyRatios A, r < u := by
  have hs : 0 < sSup ratios := (show 0 < (895530951208:ℝ)/10^12 by norm_num).trans sharp_value.2.1
  have hm : max r 0 < sSup ratios := max_lt (strict_upper hr) hs
  have ht := (sharp Survey.complete).2
  rw [← sharp_value.1] at ht
  filter_upwards [ht.eventually (Ioi_mem_nhds hm)] with A hA
  change max r 0 < sSup (familyRatios A) at hA
  by_contra! hn
  rcases (familyRatios A).eq_empty_or_nonempty with he|he
  · rw [he,Real.sSup_empty] at hA
    exact (le_max_right r 0).not_gt hA
  · exact hA.not_ge (csSup_le he fun u hu => (hn u hu).trans (le_max_left _ _))

end Lobe.Dual.Strict
end
