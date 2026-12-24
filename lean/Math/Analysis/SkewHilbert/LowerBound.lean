module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Analysis.SkewHilbert.Moments

-- Adapted and reorganized for Lean 4.35.0. See NOTICE for attribution.

@[expose] public section

noncomputable section
namespace HilbertEdge
open OMA.S_oeis_a076823 Filter Asymptotics
open scoped InnerProductSpace Topology ComplexConjugate
open Complex MeasureTheory intervalIntegral
open scoped Real
variable {R : ℕ}

/-! A one-sided average at a sub-wavelength scale. -/
def mult (h : ℝ) (j : ℕ) : ℂ :=
  (∫ s : ℝ in 0..h, exp (j*I*s)) / h

def whole (x : Vec R) (h : ℝ) (z : ℂ) : ℂ :=
  ∑ j : Fin R, x j * mult h j * exp (((R:ℂ)/2 - j.val)*I*z)

theorem whole_diff (x : Vec R) (h : ℝ) : Differentiable ℂ (whole x h) := by
  unfold whole
  fun_prop

theorem ell1 {x : Vec R} (hx : ‖x‖ = 1) : ∑ j, ‖x j‖ ≤ √(R:ℝ) := by
  apply Real.le_sqrt_of_sq_le
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin R))
    (fun _ => (1:ℝ)) (fun j => ‖x j‖)
  simpa [← EuclideanSpace.norm_sq_eq,hx] using h

theorem mult_le {h : ℝ} (hh : 0 < h) (j : ℕ) : ‖mult h j‖ ≤ 1 := by
  unfold mult
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh,div_le_iff₀ hh,one_mul]
  have e (s : ℝ) (_ : s ∈ Set.uIoc 0 h) : ‖exp (j*I*s)‖ ≤ 1 := by
    simp [Complex.norm_exp,mul_re,mul_im]
  simpa [abs_of_pos hh] using norm_integral_le_of_norm_le_const e

theorem mult_close {h : ℝ} (hh : 0 < h) (j : Fin R) :
    ‖1 - mult h j‖ ≤ R * h := by
  have e (s : ℝ) (hs : s ∈ Set.uIoc 0 h) :
      ‖1 - exp (j.val * I * s)‖ ≤ R * h := by
    rw [Set.uIoc_of_le hh.le] at hs
    rw [norm_sub_rev, mul_comm _ I, mul_assoc, ← ofReal_natCast, ← ofReal_mul,
      norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    apply le_trans (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs two_pos.le)
    rw [abs_of_nonneg (by have := hs.1; positivity), mul_div_cancel₀ _ two_ne_zero]
    exact mul_le_mul (by exact_mod_cast j.isLt.le) hs.2 hs.1.le (by positivity)
  have b := norm_integral_le_of_norm_le_const e
  rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),intervalIntegral.integral_const,
    sub_zero,real_smul,mul_one,abs_of_pos hh] at b
  unfold mult
  rw [← div_self (ofReal_ne_zero.mpr hh.ne'),← sub_div,
    norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh,div_le_iff₀ hh]
  exact b

theorem whole_growth {x : Vec R} (hx : ‖x‖ = 1) {h : ℝ} (hh : 0 < h) (z : ℂ) :
    ‖whole x h z‖ ≤ √(R:ℝ) * Real.exp (R/2 * |z.im|) := by
  refine (norm_sum_le _ _).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right (ell1 hx) (Real.exp_pos _).le)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  rw [norm_mul,norm_mul,norm_exp]
  refine mul_le_mul (mul_le_of_le_one_right (norm_nonneg _) (mult_le hh _))
    (Real.exp_le_exp.mpr ?_) (by positivity) (norm_nonneg _)
  have hj : (j.val:ℝ) ≤ R := by exact_mod_cast j.isLt.le
  have hj0 : 0 ≤ (j.val:ℝ) := by positivity
  have b : |(j.val:ℝ) - R/2| ≤ R/2 := abs_le.mpr (by constructor <;> linarith)
  calc
    _ = ((j.val:ℝ)-R/2) * z.im := by norm_num [mul_re,mul_im,div_ofNat_re,div_ofNat_im]; ring
    _ ≤ _ := (le_abs_self _).trans (by rw [abs_mul]; gcongr)

theorem whole_eq (x : Vec R) (h t : ℝ) :
    ‖whole x h t‖ = ‖∑ j : Fin R, x j * exp (-(j.val:ℂ)*I*t) * mult h j‖ := by
  let u := exp ((R:ℂ)/2*I*t)
  have hu : ‖u‖ = 1 := by norm_num [u,Complex.norm_exp,mul_re,mul_im,div_ofNat_re,div_ofNat_im]
  conv_rhs => rw [← one_mul ‖_‖, ← hu, ← norm_mul,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [show ((R:ℂ)/2 - j.val)*I*t = (R:ℂ)/2*I*t + -(j.val:ℂ)*I*t by ring,exp_add]
  unfold u
  ring

theorem whole_close {x : Vec R} (hx : ‖x‖ = 1) {h : ℝ} (hh : 0 < h)
    (t : ℝ) : ‖P x t‖ ≤ ‖whole x h t‖ + √(R:ℝ) * (R*h) := by
  rw [whole_eq,add_comm]
  apply sub_le_iff_le_add.mp
  refine (norm_sub_norm_le _ _).trans ?_
  unfold P
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right (ell1 hx) (by positivity : 0 ≤ (R:ℝ)*h))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  rw [← mul_one_sub,norm_mul,norm_mul,norm_exp,
    show (-(j.val:ℂ)*I*t).re = 0 by simp [mul_re,mul_im],Real.exp_zero,mul_one]
  exact mul_le_mul_of_nonneg_left (mult_close hh j) (norm_nonneg _)

theorem whole_mean (x : Vec R) {h : ℝ} (hh : 0 < h) (t : ℝ) :
    ‖whole x h t‖ = ‖∫ s in 0..h, P x (t-s)‖ / h := by
  rw [whole_eq]
  have he : (∑ j : Fin R, x j * exp (-(j.val:ℂ)*I*t) * mult h j) =
      (∫ s in 0..h, P x (t-s)) / (h:ℂ) := by
    unfold mult P
    simp_rw [← mul_div_assoc,← intervalIntegral.integral_const_mul]
    rw [← Finset.sum_div,← intervalIntegral.integral_finsetSum
      (fun j _ => Continuous.intervalIntegrable (by fun_prop) _ _)]
    congr 1
    apply intervalIntegral.integral_congr
    intro s _
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_assoc,← exp_add,ofReal_sub]
    congr 2
    ring
  rw [he,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh]

theorem tail_mass {x : Vec R} {T : ℝ} (hl : loss x ≤ T * (2 * π)) :
    (∫ u in π..2*π, density x u) ≤ 2*T := by
  apply le_of_mul_le_mul_left _ Real.pi_pos
  rw [← intervalIntegral.integral_const_mul,show π*(2*T)=T*(2*π) by ring]
  refine (intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
    ((dens_int x _ _).const_mul _) (loss_int x _ _)
    (fun u hu => mul_le_mul_of_nonneg_right hu.1 (dens_nn x u))).trans ?_
  apply le_trans _ hl
  rw [loss,← intervalIntegral.integral_add_adjacent_intervals (loss_int x 0 π)
    (loss_int x π (2*π))]
  exact le_add_of_nonneg_left (intervalIntegral.integral_nonneg Real.pi_pos.le
    (fun u hu => mul_nonneg hu.1 (dens_nn x u)))

theorem sharp_left {x : Vec R} {h t T : ℝ} (hh : 0 < h) (ha : -π ≤ t-h) (hb : t ≤ 0)
    (hl : loss x ≤ T * (2*π)) :
    ‖whole x h t‖ ≤ √(2*T/h) := by
  have hmass : (∫ s in 0..h, density x (t-s)) ≤ 2*T := by
    rw [intervalIntegral.integral_comp_sub_left,sub_zero]
    have hsh := intervalIntegral.integral_comp_add_right (a:=t-h) (b:=t) (density x) (2*π)
    simp_rw [dens_shift] at hsh
    rw [hsh]
    apply le_trans _ (tail_mass hl)
    exact intervalIntegral.integral_mono_interval (by linarith) (by linarith)
      (by linarith) (Filter.Eventually.of_forall (dens_nn x)) (dens_int x _ _)
  rw [whole_mean x hh]
  apply Real.le_sqrt_of_sq_le
  rw [div_pow, div_le_div_iff₀ (by positivity) hh]
  have hc := cauchyInt (f := fun s => P x (t - s)) ((cP x).comp (continuous_const.sub continuous_id)) hh.le
  rw [sub_zero] at hc
  exact (mul_le_mul_of_nonneg_right
    (hc.trans (mul_le_mul_of_nonneg_left hmass hh.le)) hh.le).trans_eq (by ring)


theorem whole_left {x : Vec R} {h t T : ℝ} (hh : 0 < h) (ha : -π ≤ t-h) (hb : t ≤ 0)
    (hl : loss x ≤ T * (2*π)) :
    ‖whole x h t‖ ≤ 1 + 2*T/h := by
  have ht := (intervalIntegral.integral_nonneg
    (by linarith [Real.pi_pos] : π ≤ 2*π) (fun u _ => dens_nn x u)).trans (tail_mass hl)
  have hq := div_nonneg ht hh.le
  apply (sharp_left hh ha hb hl).trans
  exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith only [hq, sq_nonneg (2*T/h)]⟩

/-! Maximum modulus in a rectangle of the inverse cosine plane. -/
private theorem boxmax {f : ℂ → ℂ} (df : Differentiable ℂ f) {C K : ℝ}
    (h : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ π → |z.im| ≤ K →
      (z.re = 0 ∨ z.re = π ∨ |z.im| = K) → ‖f z‖ ≤ C)
    {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ π) (hk : 0 ≤ K) : ‖f x‖ ≤ C := by
  let S : Set ℂ := {z | 0 ≤ z.re ∧ z.re ≤ π ∧ |z.im| ≤ K}
  have cl : IsClosed S := (isClosed_le continuous_const continuous_re).inter
    ((isClosed_le continuous_re continuous_const).inter
      (isClosed_le continuous_im.abs continuous_const))
  have bd : Bornology.IsBounded S := by
    refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨π+K,?_⟩
    rintro z ⟨h0,h1,h2⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (norm_le_abs_re_add_abs_im _).trans
      (add_le_add (by rwa [abs_of_nonneg h0]) h2)
  apply Complex.norm_le_of_forall_mem_frontier_norm_le bd df.diffContOnCl _
    (subset_closure (show (x:ℂ) ∈ S from ⟨hx,hx',by simpa⟩))
  intro z hz
  obtain ⟨h0,h1,h2⟩ := cl.frontier_subset hz
  apply h z h0 h1 h2
  by_contra! he
  apply hz.2
  rw [mem_interior_iff_mem_nhds]
  have op : IsOpen {w : ℂ | 0 < w.re ∧ w.re < π ∧ |w.im| < K} :=
    (isOpen_lt continuous_const continuous_re).inter ((isOpen_lt continuous_re
      continuous_const).inter (isOpen_lt continuous_im.abs continuous_const))
  exact Filter.mem_of_superset (op.mem_nhds (show 0 < z.re ∧ z.re < π ∧ |z.im| < K from
    ⟨h0.lt_of_ne (Ne.symm he.1),h1.lt_of_ne he.2.1,h2.lt_of_ne he.2.2⟩))
    (fun _ hw => ⟨hw.1.le,hw.2.1.le,hw.2.2.le⟩)

theorem sinRe (z : ℂ) : (sin z).re = Real.sin z.re * Real.cosh z.im := by
  conv_lhs => rw [← re_add_im z,sin_add,cos_mul_I,sin_mul_I,← ofReal_sin,← ofReal_cos,
    ← ofReal_sinh,← ofReal_cosh]
  simp only [add_re,mul_re,mul_im,ofReal_re,ofReal_im,I_re,I_im]
  ring

def slitMap (b : ℝ) (z : ℂ) := (b:ℂ) * (1 + cos z)

theorem slitIm (b : ℝ) (z : ℂ) :
    (slitMap b z).im = -(b * Real.sin z.re * Real.sinh z.im) := by
  unfold slitMap
  conv_lhs => rw [← re_add_im z,cos_add,cos_mul_I,sin_mul_I,← ofReal_sin,← ofReal_cos,
    ← ofReal_sinh,← ofReal_cosh]
  simp only [add_re,add_im,sub_im,mul_re,mul_im,ofReal_re,ofReal_im,I_re,I_im,one_im]
  ring

theorem slitEnd (b : ℝ) {z : ℂ} (he : z.re = π) :
    slitMap b z = ↑(b * (1-Real.cosh z.im)) := by
  unfold slitMap
  conv_lhs => rw [← re_add_im z,he,cos_add,cos_mul_I,sin_mul_I,← ofReal_sin,← ofReal_cos,
    ← ofReal_sinh,← ofReal_cosh]
  simp [Real.cos_pi,Real.sin_pi,sub_eq_add_neg]

theorem slitBound {z : ℂ} (h0 : 0 ≤ z.re) (h1 : z.re ≤ π) {b : ℝ} (hb : 0 ≤ b) :
    |(slitMap b z).im| ≤ b * (sin z).re := by
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi h0 h1
  have ha : |Real.sinh z.im| ≤ Real.cosh z.im := by
    rw [abs_le']
    exact ⟨(Real.sinh_lt_cosh _).le,by simpa using (Real.sinh_lt_cosh (-z.im)).le⟩
  rw [slitIm,abs_neg,abs_mul,abs_of_nonneg (mul_nonneg hb hs),sinRe,← mul_assoc]
  gcongr

def barrier (r b l d : ℝ) (z : ℂ) : ℂ :=
  -((r:ℂ)/2*b) * sin z + l*z + d*(z^2-(π:ℂ)^2)

theorem barrierRe (r b l d : ℝ) (z : ℂ) :
    (barrier r b l d z).re = -(r/2*b) * (sin z).re + l*z.re +
      d*(z.re^2-z.im^2-π^2) := by
  unfold barrier
  norm_num [mul_re,mul_im,div_ofNat_re,div_ofNat_im,pow_two]

theorem peak {v : Vec R} (hv : ‖v‖ = 1) {h T : ℝ} (hh : 0 < h) (hs : h ≤ π/2)
    (hl : loss v ≤ T * (2*π)) {l d K b : ℝ} (hn : 0 ≤ l) (hd : 0 ≤ d)
    (hk : 0 ≤ K) (hcorner : l*π ≤ d*K^2) (hb : 0 ≤ b) (ht : b*Real.cosh K ≤ π/2)
    (hside : (1+2*T/h) * Real.exp (l*π) ≤ √(R:ℝ))
    {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ π) :
    ‖whole v h ↑(b*(1+Real.cos x))‖ *
      Real.exp (-((R:ℝ)/2*b)*Real.sin x + l*x + d*(x^2-π^2)) ≤ √(R:ℝ) := by
  let f (z : ℂ) := whole v h (slitMap b z) * exp (barrier R b l d z)
  have df : Differentiable ℂ f := by
    have hw := whole_diff v h
    unfold f slitMap barrier
    fun_prop
  have hbd (z : ℂ) (h0 : 0 ≤ z.re) (h1 : z.re ≤ π) (h2 : |z.im| ≤ K)
      (he : z.re = 0 ∨ z.re = π ∨ |z.im| = K) : ‖f z‖ ≤ √(R:ℝ) := by
    unfold f
    rw [norm_mul,norm_exp,barrierRe]
    have hnz : z.re^2 ≤ π^2 := by gcongr
    by_cases ez : z.re = π
    · have hc : Real.cosh z.im ≤ Real.cosh K :=
        Real.cosh_le_cosh.mpr (by rwa [abs_of_nonneg hk])
      have ha : -π ≤ b * (1-Real.cosh z.im) - h := by
        nlinarith [mul_le_mul_of_nonneg_left hc hb]
      have ho : b * (1-Real.cosh z.im) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hb (sub_nonpos.mpr (Real.one_le_cosh _))
      rw [slitEnd b ez]
      apply le_trans _ hside
      apply mul_le_mul (whole_left hh ha ho hl) _ (Real.exp_pos _).le
        ((norm_nonneg _).trans (whole_left hh ha ho hl))
      rw [Real.exp_le_exp,sinRe,ez,Real.sin_pi]
      nlinarith [mul_nonneg hd (sq_nonneg z.im)]
    have hln : l*z.re + d*(z.re^2-z.im^2-π^2) ≤ 0 := by
      rcases he with e|e|e
      · rw [e,mul_zero,zero_add]
        exact mul_nonpos_of_nonneg_of_nonpos hd (by nlinarith [sq_nonneg z.im,sq_nonneg π])
      · exact (ez e).elim
      · rw [← sq_abs z.im,e]
        nlinarith [mul_le_mul_of_nonneg_left hnz hd,mul_le_mul_of_nonneg_left h1 hn]
    apply le_trans (mul_le_mul_of_nonneg_right (whole_growth hv hh _) (Real.exp_pos _).le)
    rw [mul_assoc,← Real.exp_add]
    apply mul_le_of_le_one_right (by positivity)
    rw [Real.exp_le_one_iff]
    linarith [mul_le_mul_of_nonneg_left (slitBound h0 h1 hb)
      (show 0 ≤ (R:ℝ)/2 by positivity)]
  have res := boxmax df hbd hx hx' hk
  unfold f at res
  rw [norm_mul,norm_exp,barrierRe,sinRe] at res
  simpa [slitMap] using res

theorem peak_params (c : ℝ) (hc : 0 < c) (hc' : c < 2/π) :
    ∃ x u a g K : ℝ, 0 ≤ x ∧ x ≤ π ∧ 0 < 1+Real.cos x ∧ 0 < u ∧
      c = u*(1+Real.cos x) ∧ 0 < a ∧ 0 < g ∧ 0 ≤ K ∧ a*π ≤ g*K^2 ∧
      2*g + a*π ≤ 1/2 ∧ g + u/2*Real.sin x + g*π^2 ≤ a*x := by
  have he : ∀ᶠ x : ℝ in 𝓝[>] 0, c*π < 1+Real.cos x :=
    (continuous_const.add Real.continuous_cos).continuousWithinAt.eventually
      (lt_mem_nhds (by simp only [Pi.add_apply,Real.cos_zero]; linarith [(lt_div_iff₀ Real.pi_pos).mp hc']))
  have hq : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  have hr : ∀ᶠ x : ℝ in 𝓝[>] 0, x < π :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds Real.pi_pos)
  obtain ⟨x,hx,hx',hx''⟩ := (he.and (hq.and hr)).exists
  have hp : 0 < 1+Real.cos x := (mul_pos hc Real.pi_pos).trans hx
  let u := c/(1+Real.cos x)
  have hu : 0 < u := div_pos hc hp
  have huv : u/2 < 1/(2*π) := by
    unfold u
    field_simp
    linarith
  obtain ⟨a,ha,ha'⟩ := exists_between huv
  have ha0 : 0 < a := by linarith
  have hs : 0 < a*x-u/2*Real.sin x := by
    nlinarith [mul_lt_mul_of_pos_right ha hx',mul_le_mul_of_nonneg_left (Real.sin_le hx'.le) hu.le]
  have ht : 0 < 1/2-a*π := by linarith [(lt_div_iff₀ (by positivity)).mp ha']
  let g := min ((1/2-a*π)/2) ((a*x-u/2*Real.sin x)/(1+π^2))
  have hg : 0 < g := by unfold g; positivity
  let K := √(a*π/g)
  refine ⟨x,u,a,g,K,hx'.le,hx''.le,hp,hu,(div_mul_cancel₀ c hp.ne').symm,ha0,hg,
    Real.sqrt_nonneg _,?_,?_,?_⟩
  · unfold K
    rw [Real.sq_sqrt (by positivity),mul_div_cancel₀ _ hg.ne']
  · have h0 : g ≤ (1/2-a*π)/2 := min_le_left _ _
    linarith
  · have h0 : g ≤ (a*x-u/2*Real.sin x)/(1+π^2) := min_le_right _ _
    linarith [(le_div_iff₀ (by positivity)).mp h0]

def L (R : ℕ) := Real.log (R:ℝ)

theorem Ltop : Tendsto L atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem Lsmall (g : ℝ) (hg : 0 < g) (n : ℕ) :
    Tendsto (fun R => L R ^ n / Real.exp (g * L R)) atTop (𝓝 0) := by
  have hu := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
    (Ltop.const_mul_atTop hg)
  convert (hu.div_const (g^n)) using 2 with R
  · simp only [Function.comp_apply,Real.exp_neg,mul_pow]
    field_simp
  · simp

theorem Ldiv : Tendsto (fun R => L R / R) atTop (𝓝 0) := by
  apply (Lsmall 1 one_pos 1).congr'
  filter_upwards [eventually_gt_atTop 0] with R hR
  simp [L,Real.exp_log (by exact_mod_cast hR : 0 < (R:ℝ))]

theorem peak_scale {c a g : ℝ} (hg : 0 < g) (hs : 2*g+a*π ≤ 1/2)
    {r l : ℝ} (hr : 0 < r) (hl : 0 ≤ l) (he : Real.exp l = r)
    (hx : 1+2*c*l ≤ Real.exp (g*l)) :
    (1+2*(c*(l/r))/(1/(r*Real.exp (g*l)))) * Real.exp (a*l*π) ≤ √r := by
  have h1 := Real.one_le_exp (mul_nonneg hg.le hl)
  calc
    _ ≤ (Real.exp (g*l)*Real.exp (g*l))*Real.exp (a*l*π) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      rw [show 2*(c*(l/r))/(1/(r*Real.exp (g*l))) = 2*c*l*Real.exp (g*l) by field_simp]
      nlinarith [mul_le_mul_of_nonneg_right hx (Real.exp_pos (g*l)).le]
    _ = Real.exp (g*l+g*l+a*l*π) := by rw [Real.exp_add,Real.exp_add]
    _ ≤ Real.exp (l/2) := Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_right hs hl])
    _ = √r := by rw [Real.exp_half,he]

theorem peak_uniform {c a g u x K : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ π) (hp : 0 < 1+Real.cos x) (hu : 0 < u)
    (he : c = u*(1+Real.cos x)) (ha : 0 < a) (hg : 0 < g) (hk : 0 ≤ K)
    (hK : a*π ≤ g*K^2) (hs : 2*g+a*π ≤ 1/2)
    (he' : g+u/2*Real.sin x+g*π^2 ≤ a*x)
    (hr : 0 < (R:ℝ)) (hl : 0 < L R) (hn : 1+2*c*L R ≤ Real.exp (g*L R))
    (hm : 1/(R:ℝ) ≤ π/2) (hb : u*(L R/R)*Real.cosh K ≤ π/2)
    {v : Vec R} (hv : ‖v‖ = 1) (hloss : loss v ≤ c*(L R/R)*(2*π))
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ c*(L R/R)) :
    density v t ≤ 4 * R / Real.exp (2*g*L R) := by
  let M := Real.exp (g*L R)
  let h := 1/((R:ℝ)*M)
  have m1 : 1 ≤ M := Real.one_le_exp (by positivity)
  have m0 : 0 < M := Real.exp_pos _
  have hh : 0 < h := by unfold h; positivity
  have h1 : (R:ℝ)*h = 1/M := by unfold h; field_simp
  have h2 : (R:ℝ)*h ≤ 1 := by rw [h1]; exact one_div_le_one_div_of_le one_pos m1 |>.trans_eq (by norm_num)
  have h3 : h ≤ π/2 := (show h ≤ 1/(R:ℝ) from (le_div_iff₀ hr).mpr
    (by rwa [mul_comm])).trans hm
  let b := t/(1+Real.cos x)
  have hb0 : 0 ≤ b := div_nonneg ht hp.le
  have hb1 : b ≤ u*(L R/R) := by
    apply (div_le_iff₀ hp).mpr
    rw [he] at ht'
    linarith
  have hh1 := peak hv hh h3 hloss (l:=a*L R) (d:=g*L R) (by positivity) (by positivity)
    hk (by linarith [mul_le_mul_of_nonneg_right hK hl.le]) hb0
    ((mul_le_mul_of_nonneg_right hb1 (by linarith [Real.one_le_cosh K])).trans hb)
    (peak_scale hg hs hr hl.le (Real.exp_log hr) hn) hx hx'
  rw [show b*(1+Real.cos x) = t by exact div_mul_cancel₀ _ hp.ne'] at hh1
  have h4 : R*b ≤ u*L R := by
    apply (mul_le_mul_of_nonneg_left hb1 hr.le).trans
    exact le_of_eq (by field_simp)
  have h5 : M ≤ Real.exp (-((R:ℝ)/2*b)*Real.sin x + a*L R*x + g*L R*(x^2-π^2)) := by
    apply Real.exp_le_exp.mpr
    have se := Real.sin_nonneg_of_nonneg_of_le_pi hx hx'
    linarith [mul_le_mul_of_nonneg_right he' hl.le, mul_le_mul_of_nonneg_right h4 se,
      show 0 ≤ g*L R*x^2 by positivity]
  have h6 : ‖whole v h ↑t‖ ≤ √(R:ℝ)/M := (le_div_iff₀ m0).mpr
    ((mul_le_mul_of_nonneg_left h5 (norm_nonneg _)).trans hh1)
  have h7 := whole_close hv hh t
  rw [h1] at h7
  have h8 : ‖P v t‖ ≤ 2 * √(R:ℝ)/M := by
    simp only [div_eq_mul_inv] at h6 h7 ⊢
    linarith only [h6,h7]
  unfold density
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _) h8 2)
  rw [div_pow,mul_pow,Real.sq_sqrt hr.le,show Real.exp (2*g*L R) = M^2 by
    unfold M; rw [show 2*g*L R = g*L R+g*L R by ring,Real.exp_add,sq]]
  norm_num

theorem loss_floor {v : Vec R} (hv : ‖v‖ = 1) {T B : ℝ} (ht : 0 ≤ T) (ht' : T ≤ 2*π)
    (h : ∀ t : ℝ, 0 ≤ t → t ≤ T → density v t ≤ B) :
    T*(2*π-T*B) ≤ loss v := by
  have hlow : (∫ t in 0..T, density v t) ≤ T*B := by
    have hb := intervalIntegral.integral_mono_on ht (dens_int v 0 T)
      (continuous_const.intervalIntegrable _ _) (g:=fun _ => B) (fun t ht => h t ht.1 ht.2)
    simpa using hb
  have he := parseval v
  rw [hv,one_pow,mul_one,← intervalIntegral.integral_add_adjacent_intervals
    (dens_int v 0 T) (dens_int v T _)] at he
  have au : 2*π-T*B ≤ ∫ t in T..2*π, density v t := by linarith
  apply (mul_le_mul_of_nonneg_left au ht).trans
  rw [← intervalIntegral.integral_const_mul,loss,← intervalIntegral.integral_add_adjacent_intervals
    (loss_int v 0 T) (loss_int v T _)]
  exact (intervalIntegral.integral_mono_on ht' ((dens_int v _ _).const_mul _) (loss_int v _ _)
    (fun t ht => mul_le_mul_of_nonneg_right ht.1 (dens_nn v _))).trans
    (le_add_of_nonneg_left (intervalIntegral.integral_nonneg ht
      (fun t ht => mul_nonneg ht.1 (dens_nn v _))))

theorem eventually_scaled {g : ℝ} (hg : 0 < g) (c : ℝ) :
    ∀ᶠ R in atTop, 1+2*c*L R ≤ Real.exp (g*L R) := by
  have hf : Tendsto (fun R => (1+2*c*L R)/Real.exp (g*L R)) atTop (𝓝 0) := by
    simpa [pow_one,add_div,mul_div_assoc] using
      (Lsmall g hg 0).add ((Lsmall g hg 1).const_mul (2*c))
  filter_upwards [hf.eventually (gt_mem_nhds zero_lt_one)] with R hr
  exact (div_lt_one (Real.exp_pos _)).mp hr |>.le

/-- The rectangle estimate on the real segment. -/
theorem rectangle (hR : 0 < R) {v : Vec R} (hv : ‖v‖ = 1) {h T : ℝ}
    (hh : 0 < h) (hs : h ≤ π / 2) (hl : loss v / (2 * π) ≤ T)
    {a g K b : ℝ} (ha : 0 < a) (hg : 0 < g) (hk : 0 < K)
    (hcorner : a * π ≤ g * K^2) (hb : 0 ≤ b) (ht : b * Real.cosh K ≤ π / 2)
    (hside : (1 + 2 * T / h) * Real.exp (a * π * L R) ≤ √(R : ℝ))
    {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ π) :
    ‖whole v h ↑(b * (1 + Real.cos x))‖ ≤ √(R : ℝ) *
      Real.exp ((R : ℝ) * b / 2 * Real.sin x - a * x * L R + g * L R * (π^2 - x^2)) := by
  have hn : 0 ≤ L R := Real.log_nonneg (by exact_mod_cast hR)
  have hp := peak hv hh hs ((div_le_iff₀ (by positivity : 0 < 2*π)).mp hl)
    (mul_nonneg ha.le hn) (mul_nonneg hg.le hn) hk.le
    (by linarith only [mul_le_mul_of_nonneg_right hcorner hn]) hb ht
    ((mul_right_comm a (L R) π).symm ▸ hside) hx hx'
  rw [show (R : ℝ) * b / 2 * Real.sin x - a * x * L R + g * L R * (π^2 - x^2) =
      -(-((R : ℝ) / 2 * b) * Real.sin x + a * L R * x + g * L R * (x^2 - π^2)) by ring,
    Real.exp_neg, ← div_eq_mul_inv]
  exact (le_div_iff₀ (Real.exp_pos _)).mpr hp

/-- Pointwise form of Proposition 2.2, with the same factor 2 as in the paper. -/
theorem evacuation {c : ℝ} (hc : 0 < c) (hc' : c < 2 / π) :
    ∃ g : ℝ, 0 < g ∧ ∀ᶠ R : ℕ in atTop, ∀ v : Vec R, ‖v‖ = 1 →
      loss v / (2 * π) ≤ c * (Real.log R / R) →
      ∀ t : ℝ, 0 ≤ t → t ≤ c * (Real.log R / R) →
        ‖P v t‖ ≤ 2 * (R : ℝ) ^ ((1:ℝ) / 2 - g) := by
  obtain ⟨x,u,a,g,K,hx,hx',hp,hu,he,ha,hg,hk,hK,hs,he'⟩ := peak_params c hc hc'
  refine ⟨g, hg, ?_⟩
  have hi : Tendsto (fun R : ℕ => 1 / (R : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hb : Tendsto (fun R => u * (L R / R) * Real.cosh K) atTop (𝓝 0) := by
    simpa using (Ldiv.const_mul u).mul_const (Real.cosh K)
  filter_upwards [eventually_gt_atTop 0, Ltop.eventually (eventually_gt_atTop 0),
    eventually_scaled hg c, hi.eventually (gt_mem_nhds (by positivity : 0 < π/2)),
    hb.eventually (gt_mem_nhds (by positivity : 0 < π/2))]
    with R hR hL hn h0 h1
  intro v hv hl t ht ht'
  have hr : 0 < (R : ℝ) := by exact_mod_cast hR
  have hz := (div_le_iff₀ (by positivity : 0 < 2*π)).mp hl
  have h := peak_uniform hx hx' hp hu he ha hg hk hK hs he' hr hL hn h0.le h1.le hv hz ht ht'
  apply le_of_sq_le_sq _ (by positivity)
  apply h.trans
  rw [Real.rpow_def_of_pos hr, mul_pow, sq (Real.exp _), ← Real.exp_add]
  rw [show Real.log R * (1/2 - g) + Real.log R * (1/2 - g) =
      Real.log R - 2 * g * Real.log R by ring, Real.exp_sub, Real.exp_log hr]
  norm_num [L, ← mul_div_assoc]

theorem step3 : H3 := by
  intro ε hε
  let k := (1-ε)*(2/π)
  have hk : max 0 k < 2/π := max_lt (by positivity)
    (mul_lt_of_lt_one_left (by positivity) (by linarith))
  obtain ⟨c,hc,hc'⟩ := exists_between hk
  obtain ⟨hc0,hc1⟩ := max_lt_iff.mp hc
  obtain ⟨x,u,a,g,K,hx,hx',hp,hu,he,ha,hg,hk,hK,hs,he'⟩ := peak_params c hc0 hc'
  have hi : Tendsto (fun R : ℕ => 1/(R:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hb : Tendsto (fun R => u*(L R/R)*Real.cosh K) atTop (𝓝 0) := by
    simpa using (Ldiv.const_mul u).mul_const (Real.cosh K)
  have ht : Tendsto (fun R => c*(L R/R)) atTop (𝓝 0) := by simpa using Ldiv.const_mul c
  have hm : Tendsto (fun R => c*(2*π - 4*c*(L R / Real.exp (2*g*L R))))
      atTop (𝓝 (c*(2*π))) := by
    simpa using (tendsto_const_nhds (x:=2*π) |>.sub
      ((Lsmall (2*g) (by positivity) 1).const_mul (4*c))).const_mul c
  filter_upwards [eventually_gt_atTop 0,Ltop.eventually (eventually_gt_atTop 0),
    eventually_scaled hg c,hi.eventually (gt_mem_nhds (by positivity : 0 < π/2)),
    hb.eventually (gt_mem_nhds (by positivity : 0 < π/2)),
    ht.eventually (gt_mem_nhds (by positivity : 0 < 2*π)),
    hm.eventually (lt_mem_nhds (mul_lt_mul_of_pos_right hc1 (by positivity : 0 < 2*π)))]
    with R hR hL hn h0 h1 h2 h3
  apply gain_bound
  intro v hv
  have hr : 0 < (R:ℝ) := by exact_mod_cast hR
  change 0 < L R at hL
  change k*(2*π) < c*(2*π - 4*c*(L R / Real.exp (2*g*L R))) at h3
  have hlr : 0 < L R / R := by positivity
  rw [show (1-ε) * (2/π * Real.log R / R) = k*(L R/R) by unfold k L; ring]
  by_cases hz : loss v ≤ c*(L R/R)*(2*π)
  · apply le_trans _ (loss_floor hv (mul_pos hc0 hlr).le h2.le
      (fun t => peak_uniform hx hx' hp hu he ha hg hk hK hs he' hr hL hn h0.le h1.le hv hz))
    rw [show c*(L R/R)*(4*R/Real.exp (2*g*L R)) = 4*c*(L R/Real.exp (2*g*L R)) by field_simp]
    linarith only [mul_le_mul_of_nonneg_right h3.le hlr.le]
  · exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc1.le hlr.le)
      (by positivity)) (le_of_not_ge hz)

end HilbertEdge
end
