module

-- Math collection. Rebased imports where needed and qualified the shared name OMA.solution as OMA.S_oeis_a076823.solution. See notices/sources.json.

public import Math.Analysis.SkewHilbert.Grid
public import Math.Analysis.SkewHilbert.LowerBound
public import Math.Analysis.SkewHilbert.LogPhase

-- Adapted and reorganized for Lean 4.35.0. See NOTICE for attribution.

@[expose] public section

noncomputable section
namespace HilbertEdge
open OMA.S_oeis_a076823 Filter Asymptotics
open scoped InnerProductSpace Topology ComplexConjugate
open Complex MeasureTheory intervalIntegral
open scoped Real
variable {R : ℕ}

/-! Energies of the beta weights. -/
def mass (n : ℕ) : ℝ := ∫ x in (0:ℝ)..1, bump x ^ n

theorem mass_step (n : ℕ) :
    (n+1:ℝ)*mass n = (4*((n:ℝ)+1)+2)*mass (n+1) := by
  let f (x : ℝ) := (1-2*x)*bump x^(n+1)
  have hd (x : ℝ) : HasDerivAt f
      (((n:ℝ)+1)*bump x^n - (4*((n:ℝ)+1)+2)*bump x^(n+1)) x := by
    convert (((hasDerivAt_id' x).const_mul 2).const_sub 1).mul
      ((bumpDer x).pow (n+1)) using 1
    simp only [Pi.pow_apply,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,pow_succ,bump]
    ring
  unfold mass
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul]
  apply sub_eq_zero.mp
  rw [← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp [f,bump]

theorem mass_pos (n : ℕ) : 0 < mass n := by
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    have h : 0 < (4*((n:ℝ)+1)+2)*mass (n+1) := by rw [← mass_step]; positivity
    exact pos_of_mul_pos_right h (by positivity)

theorem mass_ratio (n : ℕ) :
    mass n / mass (n+1) = 4 + 2 / (n+1:ℝ) := by
  have h := mass_step n
  field_simp [(mass_pos (n+1)).ne']
  linarith only [h]

theorem mass_limit :
    Tendsto (fun m : ℕ => √(mass (2*m) / mass (2*(m+1)))) atTop (𝓝 4) := by
  have h : Tendsto (fun n : ℕ => mass n / mass (n+1)) atTop (𝓝 4) := by
    simp_rw [mass_ratio]
    simpa using ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)).const_add 4
  have ha : Tendsto (fun m : ℕ => 2*m) atTop atTop :=
    tendsto_atTop_mono (f := id) (by intro m; change m ≤ 2*m; omega) tendsto_id
  have hb : Tendsto (fun m : ℕ => 2*m + 1) atTop atTop :=
    tendsto_atTop_mono (f := id) (by intro m; change m ≤ 2*m+1; omega) tendsto_id
  have hs := ((h.comp ha).mul (h.comp hb)).sqrt
  rw [show Real.sqrt (4 * 4) = 4 from Real.sqrt_mul_self (by norm_num)] at hs
  apply hs.congr'
  filter_upwards with m
  simp only [Function.comp_apply, Nat.mul_add, Nat.mul_one]
  rw [div_mul_div_cancel₀ (mass_pos _).ne']

theorem mass_slope {b : ℝ} (hb : 4 < b) :
    ∃ m : ℕ, 0 < m ∧ √(mass (2*m)) < b * √(mass (2*(m+1))) := by
  obtain ⟨m, hm, h⟩ :=
    ((eventually_gt_atTop (0 : ℕ)).and (mass_limit.eventually (gt_mem_nhds hb))).exists
  change √(mass (2*m) / mass (2*(m+1))) < b at h
  rw [Real.sqrt_div (mass_pos _).le] at h
  exact ⟨m, hm, (div_lt_iff₀ (Real.sqrt_pos.mpr (mass_pos _))).mp h⟩

def phaseDerivative (m : ℕ) (A x : ℝ) :=
  wave m A x * (((m : ℂ) + 1)*(1 - 2*x) + (A : ℂ)*I)

theorem phase_bound (m : ℕ) {A : ℝ} (ha : 0 ≤ A) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    ‖phaseDerivative m A x‖^2 ≤ ((m:ℝ)+1+A)^2 * bump x^(2*m) := by
  obtain ⟨h0,h1⟩ := hx
  have hp := bump_nn ⟨h0,h1⟩
  have hn : ‖((m:ℂ)+1)*(1-2*x) + (A:ℂ)*I‖ ≤ (m:ℝ)+1+A := by
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs,abs_of_nonneg ha]
    have h2 : ‖1-2*(x:ℂ)‖ ≤ 1 := by
      rw [show (1:ℂ)-2*x = ↑(1-2*x:ℝ) by push_cast; rfl,norm_real,Real.norm_eq_abs]
      exact abs_le.mpr (by constructor <;> linarith)
    exact add_le_add (le_trans (mul_le_of_le_one_right (norm_nonneg _) h2)
      (by simpa using norm_add_le (m:ℂ) 1)) le_rfl
  unfold phaseDerivative
  rw [norm_mul,wave_norm,abs_of_nonneg hp,mul_pow,mul_comm 2 m,pow_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hn _) (sq_nonneg _)

theorem phase_cont {m : ℕ} (hm : 0 < m) (A : ℝ) :
    Continuous (phaseDerivative m A) :=
  (cwave hm A).mul (by fun_prop)

theorem phase_c1 {m : ℕ} (hm : 0 < m) (A : ℝ) :
    COneOnUnit (wave (m+1) A) (phaseDerivative m A) :=
  ⟨cwave (Nat.succ_pos m) A, phase_cont hm A, fun _ hx => waveDer m A hx⟩

theorem phase_mass (m : ℕ) (A : ℝ) :
    energy (wave m A) = mass (2*m) := by
  simp only [energy, mass, wave_norm, ← pow_mul, mul_comm m 2, Even.pow_abs (even_two_mul m)]

theorem phase_energy {m : ℕ} (hm : 0 < m) {A : ℝ} (ha : 0 ≤ A) :
    energy (phaseDerivative m A) ≤ ((m:ℝ)+1+A)^2 * mass (2*m) := by
  rw [energy, mass, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on zero_le_one (((phase_cont hm A).norm.pow 2).intervalIntegrable _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) (fun _ hx => phase_bound m ha hx)

theorem phase_norm {m : ℕ} (hm : 0 < m) {A : ℝ} (ha : 0 ≤ A) :
    √(energy (phaseDerivative m A)) ≤ ((m:ℝ)+1+A) * √(mass (2*m)) := by
  apply Real.sqrt_le_iff.mpr
  rw [mul_pow, Real.sq_sqrt (mass_pos _).le]
  exact ⟨by positivity, phase_energy hm ha⟩

theorem cell_energy {m : ℕ} (hm : 0 < m) {A : ℝ} (ha : 0 ≤ A)
    {l r u e : ℝ} (hl : 0 ≤ l) (hr : r ≤ 1) (hu : l ≤ u) (hu' : u ≤ r) (he : r-l ≤ e) :
    ‖wave (m+1) A u - wave (m+1) A l‖^2 ≤
      e * (((m:ℝ)+1+A)^2 * ∫ x in l..r, bump x ^ (2*m)) := by
  apply (increment (phase_c1 hm A) hl hu hu' hr).trans
  rw [← intervalIntegral.integral_const_mul (((m:ℝ)+1+A)^2)]
  exact mul_le_mul he (intervalIntegral.integral_mono_on (μ := volume)
    (g := fun x => ((m:ℝ)+1+A)^2 * bump x^(2*m)) (hu.trans hu')
    (((phase_cont hm A).norm.pow 2).intervalIntegrable _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (fun _ hx => phase_bound m ha ⟨hl.trans hx.1, hx.2.trans hr⟩))
    (intervalIntegral.integral_nonneg (hu.trans hu') fun _ _ => sq_nonneg _)
    ((sub_nonneg.mpr (hu.trans hu')).trans he)

theorem diff_bound {m : ℕ} (hm : 0 < m) {A : ℝ} (ha : 0 ≤ A)
    (hr : 0 < (R:ℝ)) {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) :
    ‖diff R (wave (m+1) A) u‖^2 ≤ ((m:ℝ)+1+A)^2 * mass (2*m) / R :=
  (all_increments hr (phase_c1 hm A) hu).trans
    (div_le_div_of_nonneg_right (phase_energy hm ha) hr.le)

theorem grid_mass (hr : 0 < (R:ℝ)) (m : ℕ) (A : ℝ) :
    (∫ u in (0:ℝ)..1, ‖grid R (wave m A) u‖^2) = R*mass (2*m) := by
  have e (u : ℝ) : ‖grid R (wave m A) u‖^2 =
      ∑ j : Fin R, bump ((j.val+u)/R)^(2*m) := by
    rw [EuclideanSpace.norm_sq_eq]
    apply Finset.sum_congr rfl
    intro j _
    simp only [grid,PiLp.toLp_apply,wave_norm,← pow_mul,mul_comm m 2,Even.pow_abs (even_two_mul m)]
  simp_rw [e]
  rw [sum_cell hr (f:=fun t => bump t^(2*m)) (by fun_prop),smul_eq_mul]
  rfl

theorem grid_lower (hr : 0 < (R:ℝ)) {m : ℕ} (hm : 0 < m) {A : ℝ} (ha : 0 ≤ A) :
    √(mass (2*(m+1))) - ((m:ℝ)+1+A)*√(mass (2*m))/R ≤
      ‖grid R (wave (m+1) A) 0‖ / √(R:ℝ) := by
  have h := grid_accuracy hr (phase_c1 hm A)
  rw [phase_mass] at h
  exact sub_le_comm.mp ((abs_sub_le_iff.mp h).2.trans
    (div_le_div_of_nonneg_right (phase_norm hm ha) hr.le))

/-! Putting the trial estimates together. -/
theorem trial_params {d : ℝ} (hd : 2/π < d) :
    ∃ (c a p : ℝ) (m : ℕ), 0 < c ∧ c < d ∧ 0 < a ∧ 0 < p ∧ p < π ∧ 1 < 2*a*p ∧
      0 < m ∧ a*√(mass (2*m)) < c*√(mass (2*(m+1))) := by
  obtain ⟨c,hc,hc'⟩ := exists_between hd
  have hc0 : 0 < c := lt_trans (by positivity) hc
  have h : 1/(2*π) < c/4 := by
    field_simp
    linarith [(div_lt_iff₀ Real.pi_pos).mp hc]
  obtain ⟨a,ha,ha'⟩ := exists_between h
  have ha0 : 0 < a := lt_trans (by positivity) ha
  have h' : 1/(2*a) < π := by
    rw [div_lt_iff₀ (by positivity)]
    linarith [(div_lt_iff₀ (by positivity)).mp ha]
  obtain ⟨p,hp,hp'⟩ := exists_between h'
  obtain ⟨m,hm,hm'⟩ := mass_slope (b:=c/a) (by rw [lt_div_iff₀ ha0]; linarith)
  refine ⟨c,a,p,m,hc0,hc',ha0,lt_trans (by positivity) hp,hp',?_,hm,?_⟩
  · linarith [(div_lt_iff₀ (by positivity)).mp hp]
  · rw [div_mul_eq_mul_div, lt_div_iff₀ ha0] at hm'
    linarith

theorem vanish {a p : ℝ} (hp : 1 < 2*a*p) (C : ℝ) :
    Tendsto (fun R : ℕ => (R:ℝ) * (C * Real.exp (-(a*L R*p)))^2) atTop (𝓝 0) := by
  have h := (Lsmall (2*a*p-1) (by linarith) 0).const_mul (C^2)
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with R hR
  have he : Real.exp (L R) = R := Real.exp_log (by exact_mod_cast hR)
  rw [pow_zero,one_div,← Real.exp_neg,show -((2*a*p-1)*L R) = L R+
      (-(a*L R*p) + -(a*L R*p)) by ring,Real.exp_add,he,Real.exp_add]
  ring

theorem Ldiv2 : Tendsto (fun R => L R^2 / R) atTop (𝓝 0) := by
  apply (Lsmall 1 one_pos 2).congr'
  filter_upwards [eventually_gt_atTop 0] with R hR
  simp [L,Real.exp_log (by exact_mod_cast hR : 0 < (R:ℝ))]

theorem trial_limits {a c d p N M : ℝ} (b C : ℝ)
    (hp : 1 < 2*a*p) (hn : 0 < N) (hm : a*M < c*N) (hcd : c < d) :
    ∀ᶠ R : ℕ in atTop, ∃ W : ℝ, 0 < W ∧
      W = N - (b + a*L R)*M/R ∧
      (b+a*L R)*M ≤ c*L R*W ∧
      8*(R*(C*Real.exp (-(a*L R*p)))^2 + 2*π*((b+a*L R)^2 * M^2/R)) ≤
        (d-c-c^2*(L R/R))*W^2 := by
  let W (R : ℕ) := N - (b+a*L R)*M/R
  let q (R : ℕ) := b / L R + a
  have hq : Tendsto q atTop (𝓝 a) := by
    simpa [q] using ((tendsto_const_nhds (x:=b)).div_atTop Ltop).add_const a
  have hw : Tendsto W atTop (𝓝 N) := by
    have h := (((tendsto_const_nhds (x:=b)).div_atTop
      (tendsto_natCast_atTop_atTop (R:=ℝ))).add (Ldiv.const_mul a)).mul_const M
    have h' := (tendsto_const_nhds (x:=N)).sub h
    simp only [zero_mul,mul_zero,add_zero,sub_zero] at h'
    apply h'.congr'
    filter_upwards with R
    unfold W
    ring
  have h1 : Tendsto (fun R => (b+a*L R)^2 * M^2/R) atTop (𝓝 0) := by
    have h := (((hq.pow 2).mul Ldiv2).mul_const (M^2))
    rw [mul_zero,zero_mul] at h
    apply h.congr'
    filter_upwards [Ltop.eventually (eventually_gt_atTop 0)] with R hR
    change 0 < L R at hR
    unfold q
    field_simp
  have h2 := ((vanish hp C).add (h1.const_mul (2*π))).const_mul 8
  have h3 := ((tendsto_const_nhds (x:=d-c)).sub (Ldiv.const_mul (c^2))).mul (hw.pow 2)
  simp only [mul_zero,add_zero,sub_zero] at h2 h3
  filter_upwards [hw.eventually (lt_mem_nhds hn),Ltop.eventually (eventually_gt_atTop 0),
    (hq.mul_const M).eventually_lt (hw.const_mul c) hm,
    h2.eventually_lt h3 (mul_pos (sub_pos.mpr hcd) (pow_pos hn 2))] with R hW hL h4 h5
  refine ⟨W R,hW,rfl,?_,h5.le⟩
  change 0 < L R at hL
  change (b / L R + a)*M < c*W R at h4
  field_simp at h4
  linarith

theorem assemble {v w : Vec R} {r b c d B W H : ℝ}
    (hr : 0 < r) (hb : 0 < b) (hc : 0 < c) (hl : 1 ≤ H)
    (hW : 0 < W) (hv : W ≤ ‖v‖/√r) (hw : ‖w‖^2 ≤ b^2/r)
    (hg : b ≤ c*H*W)
    (he : ∀ t : ℝ, P w t = (exp (I*t)-1)*P v t)
    (hn : (∫ t in 0..π, density v (-t)) ≤ 8*(r*B^2 + 2*π*(b^2/r)))
    (ht : 8*(r*B^2+2*π*(b^2/r)) ≤ (d-c-c^2*(H/r))*W^2) :
    ∃ y : Vec R, ‖y‖ = 1 ∧ π - d*(H/r) ≤ gain y := by
  have hH : 0 < H := by linarith
  have hv0 : 0 < ‖v‖ := by
    simpa using (lt_div_iff₀ (by positivity)).mp (hW.trans_le hv)
  have hvs := pow_le_pow_left₀ hW.le hv 2
  rw [div_pow,Real.sq_sqrt hr.le] at hvs
  have hs : 0 < c*(H/r) := by positivity
  have hd : ‖w‖^2 ≤ (c*(H/r))^2 * ‖v‖^2 := by
    apply hw.trans
    have h1 := pow_le_pow_left₀ hb.le hg 2
    rw [mul_pow (c*H)] at h1
    apply le_trans (div_le_div_of_nonneg_right h1 hr.le)
    apply le_trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hvs (sq_nonneg (c*H))) hr.le)
    exact le_of_eq (by ring)
  have hdn : 0 ≤ d-c-c^2*(H/r) := by
    exact nonneg_of_mul_nonneg_left (le_trans (by positivity) ht) (by positivity)
  have htail := ((hn.trans ht).trans (mul_le_mul_of_nonneg_left hvs hdn)).trans
    (le_mul_of_one_le_left (by positivity) hl)
  have hloss : loss v ≤ d*(H/r)*‖v‖^2*(2*π) := by
    apply le_trans (loss_est he hs hd)
    apply le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl htail)
      (by positivity : 0 ≤ 2*π))
    exact le_of_eq (by ring)
  obtain ⟨y,hy,ee⟩ := unit_gain v (norm_pos_iff.mp hv0)
  refine ⟨y,hy,?_⟩
  rw [ee,le_div_iff₀ (by positivity),gain_eq,sub_mul,sub_le_sub_iff_left,
    div_le_iff₀ (by positivity)]
  exact hloss

theorem step4 : H4 := by
  intro ε hε
  let d := (1+ε)*(2/π)
  have hd : 2/π < d := lt_mul_of_one_lt_left (by positivity) (by linarith)
  obtain ⟨c,a,p,m,hc,hcd,ha,hp,hp',hap,hm,hma⟩ := trial_params hd
  obtain ⟨C,hC,hF⟩ := negFourier m hp hp'
  have hN := Real.sqrt_pos.mpr (mass_pos (2*(m+1)))
  have hM := Real.sqrt_pos.mpr (mass_pos (2*m))
  filter_upwards [eventually_gt_atTop 0,Ltop.eventually (eventually_ge_atTop 1),
    trial_limits ((m:ℝ)+1) C hap hN hma hcd] with R hR hl h
  have hr : 0 < (R:ℝ) := by exact_mod_cast hR
  change 1 ≤ L R at hl
  obtain ⟨W,hW,he,hg,ht⟩ := h
  let A := a*L R
  let f := wave (m+1) A
  have ha0 : 0 ≤ A := mul_nonneg ha.le (by linarith)
  have hh {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) := diff_bound hm ha0 hr hu
  have hb : 0 < ((m:ℝ)+1+A)*√(mass (2*m)) := by positivity
  have hn := sampled_neg (cwave (Nat.succ_pos m) A) hr (fun _ hu => hh hu) (hF A)
  rw [show (1+ε)*(2/π * Real.log R / R) = d*(L R/R) by unfold d L; ring]
  refine assemble (v:=grid R f 0) (w:=diff R f 1) (B:=C*Real.exp (-(A*p)))
    hr hb hc hl hW (he.symm ▸ grid_lower hr hm ha0) ?_ hg
    (Pdiff (wave0 (Nat.succ_pos m) A) (wave1 (Nat.succ_pos m) A) hr) ?_ ?_
  · rw [mul_pow ((m:ℝ)+1+A),Real.sq_sqrt (mass_pos _).le]
    exact hh ⟨zero_le_one,le_rfl⟩
  · rw [mul_pow ((m:ℝ)+1+A), Real.sq_sqrt (mass_pos _).le]
    exact hn
  · rw [mul_pow ((m:ℝ)+1+A)]
    exact ht

end HilbertEdge

theorem OMA.S_oeis_a076823.solution : OMA.S_oeis_a076823.Target := by
  exact HilbertEdge.finish HilbertEdge.step1 HilbertEdge.step2 HilbertEdge.step3 HilbertEdge.step4

end
