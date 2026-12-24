module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Analysis.SkewHilbert.Moments

-- Adapted and reorganized for Lean 4.35.0. The general estimates are new. See NOTICE for attribution.

@[expose] public section

noncomputable section
namespace HilbertEdge
open OMA.S_oeis_a076823 Filter Asymptotics
open scoped InnerProductSpace Topology ComplexConjugate
open Complex MeasureTheory intervalIntegral
open scoped Real
variable {R : ℕ}

/-! The grid and its increments on the unit interval. -/

def grid (R : ℕ) (f : ℝ → ℂ) (u : ℝ) : Vec R :=
  WithLp.toLp 2 (fun j : Fin R => f ((j.val+u)/R))
def diff (R : ℕ) (f : ℝ → ℂ) (u : ℝ) := grid R f u - grid R f 0

theorem partition {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (hr : 0 < (R:ℝ))
    {f : ℝ → E} (hf : Continuous f) :
    (∑ j : Fin R, ∫ x in (j.val:ℝ)/R..((j.val:ℝ)+1)/R, f x) =
      ∫ x in (0:ℝ)..1, f x := by
  have h := intervalIntegral.sum_integral_adjacent_intervals (μ:=volume) (n:=R)
    (a:=fun n => (n:ℝ)/R) (fun _ _ => hf.intervalIntegrable _ _)
  rw [← Fin.sum_univ_eq_sum_range] at h
  simpa [div_self hr.ne'] using h

theorem sum_cell {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (hr : 0 < (R:ℝ))
    {f : ℝ → E} (hf : Continuous f) :
    (∫ u in (0:ℝ)..1, ∑ j : Fin R, f ((j.val+u)/R)) =
      (R:ℝ) • ∫ x in (0:ℝ)..1, f x := by
  rw [← partition hr hf,intervalIntegral.integral_finsetSum
    (fun j _ => Continuous.intervalIntegrable (by fun_prop) _ _),Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have h := intervalIntegral.integral_comp_add_left (a:=0) (b:=1) (fun u => f (u/R)) (j.val:ℝ)
  rw [h,add_zero,intervalIntegral.integral_comp_div _ hr.ne']

theorem cgrid {f : ℝ → ℂ} (hf : Continuous f) : Continuous (grid R f) := by
  unfold grid
  apply (PiLp.continuous_toLp _ _).comp
  exact continuous_pi (fun j => by fun_prop)

section

/-- A continuously differentiable function on the interval, represented by
continuous extensions of the function and its derivative. -/
def COneOnUnit (f d : ℝ → ℂ) : Prop :=
  Continuous f ∧ Continuous d ∧ ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f (d t) t

def energy (f : ℝ → ℂ) := ∫ t in (0 : ℝ)..1, ‖f t‖ ^ 2

variable {f d : ℝ → ℂ}

theorem grid_energy (hr : 0 < (R : ℝ)) (hf : Continuous f) :
    (∫ u in (0:ℝ)..1, ‖grid R f u‖^2) = R * energy f := by
  simp only [EuclideanSpace.norm_sq_eq, grid]
  exact sum_cell hr (hf.norm.pow 2)

theorem energy_nn (f : ℝ → ℂ) : 0 ≤ energy f :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _

theorem increment (hf : COneOnUnit f d) {l u r : ℝ}
    (hl : 0 ≤ l) (hu : l ≤ u) (hv : u ≤ r) (hr : r ≤ 1) :
    ‖f u - f l‖^2 ≤ (r - l) * ∫ t in l..r, ‖d t‖^2 := by
  have e : (∫ t in l..u, d t) = f u - f l :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu hf.1.continuousOn
      (fun x hx => hf.2.2 x ⟨hl.trans_lt hx.1, hx.2.trans_le (hv.trans hr)⟩)
      (hf.2.1.intervalIntegrable _ _)
  rw [← e]
  exact (cauchyInt hf.2.1 hu).trans (mul_le_mul (sub_le_sub_right hv l)
    (intervalIntegral.integral_mono_interval le_rfl hu hv
      (Eventually.of_forall fun _ => sq_nonneg _) ((hf.2.1.norm.pow 2).intervalIntegrable l r))
    (intervalIntegral.integral_nonneg hu fun _ _ => sq_nonneg _)
    (sub_nonneg.mpr (hu.trans hv)))

theorem all_increments (hr : 0 < (R : ℝ)) (hf : COneOnUnit f d)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) : ‖diff R f u‖^2 ≤ energy d / R := by
  rw [EuclideanSpace.norm_sq_eq, energy, ← partition hr (f := fun t => ‖d t‖^2) (hf.2.1.norm.pow 2), div_eq_inv_mul,
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have h1 : (j.val : ℝ) + 1 ≤ R := by exact_mod_cast j.isLt
  simp only [diff, grid, PiLp.sub_apply, add_zero]
  have e := increment hf (l := (j.val : ℝ) / R) (by positivity)
    (div_le_div_of_nonneg_right (le_add_of_nonneg_right hu.1) hr.le)
    (div_le_div_of_nonneg_right (by linarith [hu.2] : (j.val : ℝ) + u ≤ j.val + 1) hr.le)
    ((div_le_one hr).mpr h1)
  rw [← sub_div, add_sub_cancel_left, one_div] at e
  exact e

theorem grid_accuracy (hr : 0 < (R : ℝ)) (hf : COneOnUnit f d) :
    |‖grid R f 0‖ / √(R : ℝ) - √(energy f)| ≤ √(energy d) / R := by
  let s := √(R : ℝ)
  let E := √(energy d) / s
  let v := grid R f 0
  have hs : 0 < s := Real.sqrt_pos.mpr hr
  have hE : 0 ≤ E := by unfold E; positivity
  have herr (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
      |‖grid R f u‖ - ‖v‖| ≤ E := by
    apply (abs_norm_sub_norm_le _ _).trans
    apply le_of_sq_le_sq _ hE
    simp only [E, s, div_pow, Real.sq_sqrt hr.le, Real.sq_sqrt (energy_nn d)]
    exact all_increments hr hf hu
  have hi : IntervalIntegrable (fun u => ‖grid R f u‖^2) volume 0 1 :=
    ((cgrid hf.1).norm.pow 2).intervalIntegrable _ _
  have h₁ := intervalIntegral.integral_mono_on (μ := volume) zero_le_one hi
    (g := fun _ => (‖v‖ + E)^2) (continuous_const.intervalIntegrable _ _)
    (fun t ht => pow_le_pow_left₀ (norm_nonneg _) (sub_le_iff_le_add'.mp (abs_le.mp (herr t ht)).2) 2)
  have h₂ := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    (f := fun _ => (max 0 (‖v‖ - E))^2) (continuous_const.intervalIntegrable _ _) hi
    (fun t ht => pow_le_pow_left₀ (le_max_left _ _) (max_le (norm_nonneg _)
      (by linarith [(abs_le.mp (herr t ht)).1])) 2)
  rw [grid_energy hr hf.1, intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] at h₁ h₂
  have hsq : (√(energy f) * s)^2 = R * energy f := by
    rw [mul_pow, Real.sq_sqrt (energy_nn f), Real.sq_sqrt hr.le, mul_comm]
  rw [← hsq] at h₁ h₂
  have hup := le_of_sq_le_sq h₁ (add_nonneg (norm_nonneg _) hE)
  have hlo := (le_max_right _ _).trans (le_of_sq_le_sq h₂ (by positivity))
  have hmul : √(energy d) / R * s = E := by
    rw [← show s^2 = (R : ℝ) from Real.sq_sqrt hr.le]
    change √(energy d) / s^2 * s = √(energy d) / s
    field_simp
  apply le_of_mul_le_mul_right _ hs
  rw [hmul, ← abs_of_pos hs, ← abs_mul, sub_mul, div_mul_cancel₀ _ hs.ne']
  exact abs_sub_le_iff.mpr ⟨sub_le_comm.mp hlo, sub_le_iff_le_add'.mpr hup⟩

theorem energy_pos_of_samples (hr : 0 < (R : ℝ)) (hf : COneOnUnit f d)
    (hz : f 0 = 0) (hv : grid R f 0 ≠ 0) : 0 < energy d := by
  by_contra! h
  apply hv
  ext j
  change f (((j.val : ℝ) + 0) / R) = 0
  have h1 : (j.val : ℝ) ≤ R := by exact_mod_cast j.isLt.le
  have e := increment hf (l := 0) (u := (j.val : ℝ) / R) le_rfl (by positivity)
    ((div_le_one hr).mpr h1) le_rfl
  rw [hz, sub_zero, sub_zero, one_mul] at e
  simpa only [add_zero] using norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (e.trans h) (sq_nonneg _)))

end

def chord (t : ℝ) := ‖exp (I*t)-1‖

theorem chord_eq {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ π) :
    chord t = 2*Real.sin (t/2) := by
  have h0 : 0 ≤ t/2 := by positivity
  have h1 : t/2 ≤ π/2 := by gcongr
  have hs := Real.mul_le_sin h0 h1
  rw [chord,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg two_pos.le ((by positivity : 0 ≤ 2/π*(t/2)).trans hs))]

theorem chord_lower {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ π) :
    2/π * t ≤ chord t := by
  rw [chord_eq ht ht']
  linarith only [Real.mul_le_sin (by positivity : 0 ≤ t/2) (by gcongr : t/2 ≤ π/2)]

theorem chord_side {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ π) :
    t / 2 ≤ chord t ∧ t ≤ chord t + chord t ^ 2 := by
  have h0 : 0 ≤ t/2 := by positivity
  have h2 : (1:ℝ)/2 ≤ 2/π := by
    rw [le_div_iff₀ Real.pi_pos]; linarith [Real.pi_lt_four]
  have h3 : t/2 ≤ chord t := by
    linarith only [mul_le_mul_of_nonneg_right h2 ht, chord_lower ht ht']
  refine ⟨h3,?_⟩
  have h4 : t-(chord t) ≤ t^3/24 := by rw [chord_eq ht ht']; linarith [Real.sin_ge_sub_cube h0]
  linarith [pow_le_pow_left₀ h0 h3 2,mul_le_mul_of_nonneg_left (ht'.trans Real.pi_lt_four.le)
    (sq_nonneg t),sq_nonneg t]

theorem Psub (v w : Vec R) (t : ℝ) : P (v-w) t = P v t - P w t := by
  simp [P,PiLp.sub_apply,sub_mul,Finset.sum_sub_distrib]

theorem Pdiff {f : ℝ → ℂ} (h0 : f 0 = 0) (h1 : f 1 = 0) (hr : 0 < (R:ℝ)) (t : ℝ) :
    P (diff R f 1) t = (exp (I*t)-1)*P (grid R f 0) t := by
  let g (j : ℕ) := f (j/R) * exp (-(j:ℂ)*I*t)
  have ge : (∑ j ∈ Finset.range R, g (j+1)) = ∑ j ∈ Finset.range R, g j := by
    have s := Finset.sum_range_succ g R
    rw [Finset.sum_range_succ'] at s
    have g0 : g 0 = 0 := by simp [g,h0]
    have gR : g R = 0 := by simp [g,div_self hr.ne',h1]
    rwa [g0,gR,add_zero,add_zero] at s
  rw [diff,Psub,sub_mul,one_mul]
  congr 1
  have p0 : P (grid R f 0) t = ∑ j ∈ Finset.range R, g j := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp [P,grid,g]
  rw [p0,← ge,← Fin.sum_univ_eq_sum_range,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [grid,PiLp.toLp_apply,g,Nat.cast_add,Nat.cast_one]
  rw [mul_left_comm,← exp_add]
  congr 2
  ring

theorem loss_est {v w : Vec R} (he : ∀ t : ℝ, P w t = (exp (I*t)-1)*P v t)
    {s : ℝ} (hs : 0 < s) (hd : ‖w‖^2 ≤ s^2 * ‖v‖^2) :
    loss v ≤ 2*π * ((s+s^2)*‖v‖^2 + (∫ t in 0..π, density v (-t))) := by
  let B (t : ℝ) := s/2 * density v t + (1+1/(2*s))*density w t
  have hb : Continuous B := by unfold B; fun_prop
  have hb0 (t : ℝ) : 0 ≤ B t := add_nonneg (mul_nonneg (by positivity) (dens_nn _ _))
    (mul_nonneg (by positivity) (dens_nn _ _))
  have hl (t : ℝ) (ht : t ∈ Set.Icc 0 π) : t*density v t ≤ B t := by
    have q := (chord_side ht.1 ht.2).2
    have h : t ≤ s/2 + (1+1/(2*s))*chord t^2 := by
      apply q.trans
      field_simp
      nlinarith [sq_nonneg (s-chord t)]
    have e : density w t = chord t ^ 2 * density v t := by
      rw [density,he,norm_mul,mul_pow]; rfl
    unfold B
    rw [e,← mul_assoc,← add_mul]
    exact mul_le_mul_of_nonneg_right h (dens_nn v _)
  have hf : (∫ t in 0..π, t * density v t) ≤ ∫ t in 0..2*π, B t := by
    apply (intervalIntegral.integral_mono_on Real.pi_pos.le (loss_int v _ _)
      (hb.intervalIntegrable _ _) hl).trans
    exact intervalIntegral.integral_mono_interval le_rfl Real.pi_pos.le (by linarith [Real.pi_pos])
      (Filter.Eventually.of_forall hb0) (hb.intervalIntegrable _ _)
  have ht : (∫ t in π..2*π, t * density v t) ≤ 2*π * (∫ t in π..2*π, density v t) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on (by linarith [Real.pi_pos]) (loss_int v _ _)
      ((dens_int v _ _).const_mul _) (fun t ht => mul_le_mul_of_nonneg_right ht.2 (dens_nn v _))
  rw [loss,← intervalIntegral.integral_add_adjacent_intervals (loss_int v 0 π)
    (loss_int v π _),← flipped_integral,mul_add (2*π)]
  refine add_le_add (hf.trans ?_) ht
  unfold B
  rw [intervalIntegral.integral_add ((dens_int v _ _).const_mul _) ((dens_int w _ _).const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,parseval,parseval]
  apply le_trans (b:=s/2 * (2*π * ‖v‖^2) + (1+1/(2*s))*(2*π*(s^2 * ‖v‖^2)))
  · gcongr
  · exact le_of_eq (by field_simp; ring)

def factor (t : ℝ) := ∫ u in (0:ℝ)..1, exp (I*t*u)
def residue (R : ℕ) (f : ℝ → ℂ) (t : ℝ) :=
    ∫ u in (0:ℝ)..1, exp (I*t*u) * P (diff R f u) (-t)
def err (R : ℕ) (f : ℝ → ℂ) (t u : ℝ) := density (diff R f u) (-t)

theorem factor_sharp {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ π) : 2/π ≤ ‖factor t‖ := by
  rcases ht.eq_or_lt with h|h
  · subst t
    norm_num [factor, div_le_one Real.pi_pos]
    linarith [Real.pi_gt_three]
  have hd (u : ℝ) : HasDerivAt (fun u : ℝ => exp (I*t*u)) (I*t*exp (I*t*u)) u := by
    convert ((ofRealCLM.hasDerivAt (x:=u)).const_mul (I*t)).cexp using 1 <;> try rfl
    simp [mul_comm]
  have he : I*t*factor t = exp (I*t)-1 := by
    unfold factor
    rw [← intervalIntegral.integral_const_mul,intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ => hd u) (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp
  have hn := chord_lower ht ht'
  rw [chord,← he,norm_mul,norm_mul,norm_I,one_mul,norm_real,Real.norm_eq_abs,abs_of_pos h] at hn
  exact le_of_mul_le_mul_left (by linarith : t*(2/π) ≤ t*‖factor t‖) h

theorem factor_lower {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ π) : 1/2 ≤ ‖factor t‖ :=
  le_trans (by rw [le_div_iff₀ Real.pi_pos]; linarith [Real.pi_lt_four]) (factor_sharp ht ht')

theorem cerr {f : ℝ → ℂ} (hf : Continuous f) : Continuous (Function.uncurry (err R f)) := by
  unfold Function.uncurry err density P diff
  simp only [grid,PiLp.sub_apply]
  fun_prop

theorem residue_bound {f : ℝ → ℂ} (hf : Continuous f) (t : ℝ) :
    ‖residue R f t‖^2 ≤ ∫ u in (0:ℝ)..1, err R f t u := by
  have hc : Continuous (fun u : ℝ => exp (I*t*u) * P (diff R f u) (-t)) := by
    unfold P diff
    simp only [grid,PiLp.sub_apply]
    fun_prop
  have h := cauchyInt hc zero_le_one
  have hn (u : ℝ) : ‖exp (I*t*u)‖ = 1 := by simp [norm_exp,mul_re,mul_im]
  simpa only [residue,err,density,norm_mul,hn,one_mul,sub_zero] using h

theorem sampling {f : ℝ → ℂ} (hf : Continuous f) (hr : 0 < (R:ℝ)) (t : ℝ) :
    factor t * P (grid R f 0) (-t) + residue R f t =
      (R:ℂ) * ∫ x : ℝ in (0:ℝ)..1, f x * exp (I*↑((R:ℝ)*t)*x) := by
  rw [← ofReal_natCast,← real_smul,← sum_cell hr (f:=fun x => f x * exp (I*↑((R:ℝ)*t)*x)) (by fun_prop)]
  unfold factor residue
  rw [← intervalIntegral.integral_mul_const]
  have hc : Continuous (fun u : ℝ => exp (I*t*u) * P (diff R f u) (-t)) := by
    unfold P diff
    simp only [grid,PiLp.sub_apply]
    fun_prop
  rw [← intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (hc.intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro u _
  simp only [diff,Psub,← mul_add,add_sub_cancel]
  unfold P
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [grid,PiLp.toLp_apply]
  rw [mul_left_comm,← exp_add]
  congr 2
  have hr' : (R:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  push_cast
  field_simp
  ring

theorem bound_err {f : ℝ → ℂ} (hf : Continuous f) {D : ℝ}
    (hd : ∀ u ∈ Set.Icc (0:ℝ) 1, ‖diff R f u‖^2 ≤ D) :
    (∫ t in 0..π, ∫ u in (0:ℝ)..1, err R f t u) ≤ 2*π*D := by
  rw [swapBox Real.pi_pos.le zero_le_one _ (cerr hf).continuousOn]
  have hc : Continuous (Function.uncurry (fun u t => err R f t u)) :=
    by
      unfold Function.uncurry err density P diff
      simp only [grid,PiLp.sub_apply]
      fun_prop
  have hi := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ:=volume)
    hc 0 π
  have h (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) :
      (∫ t in 0..π, err R f t u) ≤ 2*π*D := by
    unfold err
    rw [← flipped_integral]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hd u hu) (by positivity : 0 ≤ 2*π))
    rw [← parseval]
    exact intervalIntegral.integral_mono_interval Real.pi_pos.le (by linarith [Real.pi_pos]) le_rfl
      (Filter.Eventually.of_forall (dens_nn _)) (dens_int _ _ _)
  have h' := intervalIntegral.integral_mono_on (μ:=volume) zero_le_one (hi.intervalIntegrable _ _)
    (g:=fun _ => 2*π*D) (continuous_const.intervalIntegrable _ _) h
  simpa using h'

def tailFun (r B t : ℝ) := (r*B/(1+r*t))^2
theorem tail_cts {r : ℝ} (hr : 0 < r) (B : ℝ) :
    IntervalIntegrable (tailFun r B) volume 0 π := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le Real.pi_pos.le]
  have h : ∀ t ∈ Set.Icc (0:ℝ) π, 1+r*t ≠ 0 :=
    fun t ht => (add_pos_of_pos_of_nonneg one_pos (mul_nonneg hr.le ht.1)).ne'
  unfold tailFun
  exact (continuousOn_const.div (by fun_prop) h).pow _

theorem tail_int {r : ℝ} (hr : 0 < r) (B : ℝ) :
    (∫ t in 0..π, tailFun r B t) ≤ r*B^2 := by
  let F (t : ℝ) := -(r*B^2)*(1+r*t)⁻¹
  have hd (t : ℝ) (ht : t ∈ Set.uIcc 0 π) : HasDerivAt F (tailFun r B t) t := by
    rw [Set.uIcc_of_le Real.pi_pos.le] at ht
    have h : 1+r*t ≠ 0 := (add_pos_of_pos_of_nonneg one_pos (mul_nonneg hr.le ht.1)).ne'
    convert ((((hasDerivAt_id' t).const_mul r).const_add 1).inv h).const_mul (-(r*B^2))
      using 1
    unfold tailFun
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (tail_cts hr B)]
  unfold F
  rw [mul_zero,add_zero,inv_one,mul_one,neg_mul,sub_neg_eq_add]
  exact add_le_of_nonpos_left (neg_nonpos.mpr (by positivity))

theorem sampled_neg {f : ℝ → ℂ} (hf : Continuous f) (hr : 0 < (R:ℝ)) {B D : ℝ}
    (hd : ∀ u ∈ Set.Icc (0:ℝ) 1, ‖diff R f u‖^2 ≤ D)
    (hB : ∀ k : ℝ, 0 ≤ k → ‖∫ x in (0:ℝ)..1, f x * exp (I*k*x)‖ ≤ B/(1+k)) :
    (∫ t in 0..π, density (grid R f 0) (-t)) ≤ 8*(R*B^2+2*π*D) := by
  let E (t : ℝ) := ∫ u in (0:ℝ)..1, err R f t u
  have hc : Continuous E :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (cerr hf) _ _
  have hi := (tail_cts hr B).add (hc.intervalIntegrable 0 π)
  have hb (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) π) :
      density (grid R f 0) (-t) ≤ 8 * (tailFun R B t + E t) := by
    have e := sampling hf hr t
    have s := norm_sub_le ((R:ℂ) * ∫ x in (0:ℝ)..1, f x * exp (I*↑((R:ℝ)*t)*x))
      (residue R f t)
    rw [← e,add_sub_cancel_right,norm_mul,e,norm_mul,norm_natCast] at s
    have a := mul_le_mul_of_nonneg_left (hB (R*t) (mul_nonneg hr.le ht.1)) hr.le
    rw [← mul_div_assoc] at a
    have d := mul_le_mul_of_nonneg_right (factor_lower ht.1 ht.2)
      (norm_nonneg (P (grid R f 0) (-t)))
    have hq : ‖P (grid R f 0) (-t)‖ ≤ 2*(R*B/(1+R*t)+‖residue R f t‖) := by
      linarith only [s,a,d]
    have g : ‖residue R f t‖^2 ≤ E t := residue_bound hf _
    unfold density tailFun
    linarith only [g,pow_le_pow_left₀ (norm_nonneg _) hq 2,
      sq_nonneg (R*B/(1+R*t)-‖residue R f t‖)]
  apply le_trans (intervalIntegral.integral_mono_on Real.pi_pos.le
    (Continuous.intervalIntegrable (by fun_prop) _ _) (hi.const_mul _) hb)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
    (tail_cts hr B) (hc.intervalIntegrable _ _)]
  exact mul_le_mul_of_nonneg_left (add_le_add (tail_int hr _) (bound_err hf hd)) (by norm_num)

/-- The sampling lemma with no restriction to the logarithmic phases. -/
theorem sampling_lemma {f d : ℝ → ℂ} (hr : 0 < (R : ℝ)) (hf : COneOnUnit f d) (hz : f 0 = 0)
    (ho : f 1 = 0) {B : ℝ}
    (hB : ∀ k : ℝ, 0 ≤ k → ‖∫ x in (0:ℝ)..1, f x * exp (I*k*x)‖ ≤ B/(1+k)) :
    let v := grid R f 0
    let D := √(energy d)
    let s := D / (√(R : ℝ) * ‖v‖)
    |‖v‖ / √(R : ℝ) - √(energy f)| ≤ D / R ∧
    (∫ t in 0..π, density v (-t)) ≤ 8 * (R * B^2 + 2 * π * (D^2 / R)) ∧
    (v ≠ 0 → loss v / (2 * π) ≤ (s + s^2) * ‖v‖^2 + (∫ t in 0..π, density v (-t))) := by
  dsimp only
  rw [Real.sq_sqrt (energy_nn d)]
  refine ⟨grid_accuracy hr hf, sampled_neg hf.1 hr (fun _ hu => all_increments hr hf hu) hB, ?_⟩
  intro hv
  have hd := energy_pos_of_samples hr hf hz hv
  have hv' := norm_pos_iff.mpr hv
  rw [div_le_iff₀ (by positivity), mul_comm _ (2 * π)]
  apply loss_est (Pdiff hz ho hr) (by positivity)
  rw [div_pow, mul_pow, Real.sq_sqrt hd.le, Real.sq_sqrt hr.le, ← div_div,
    div_mul_cancel₀ _ (pow_ne_zero 2 hv'.ne')]
  exact all_increments hr hf (u := 1) ⟨zero_le_one, le_rfl⟩

end HilbertEdge
end
