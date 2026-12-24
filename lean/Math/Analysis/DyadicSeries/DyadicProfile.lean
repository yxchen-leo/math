module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Analysis.DyadicSeries.Series
public import Math.Analysis.DyadicSeries.ProfileSpec

-- Reorganized for Lean 4.35.0. See NOTICE for sources and credits.

@[expose] public section

/-!
# The optimal logarithmic offset in MathOverflow 94143

This supplement works directly with a Poisson approximation P, whose sum B
satisfies B(2x) = 1 + (1 - exp(-x)) B(x).  The accumulated errors of this
doubling formula give a continuous periodic correction. No choice of a
numerical minimizer is needed.
-/

noncomputable section
namespace MO94143.Dyadic
open Real Filter Finset
open scoped Topology

lemma factor {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ 1-exp (-x) ∧ 1-exp (-x) ≤ 1 ∧ 1-exp (-x) ≤ x := by
  exact ⟨sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith)),
    sub_le_self _ (exp_pos _).le,by linarith [add_one_le_exp (-x)]⟩

lemma P_unit {x : ℝ} (hx : 0 ≤ x) (k : ℕ) : 0 ≤ P x k ∧ P x k ≤ 1 := by
  induction k with
  | zero => simp [P]
  | succ k ih =>
    obtain ⟨h₀,h₁,_⟩ := factor (show 0 ≤ x / 2^(k+1) by positivity)
    rw [P,neg_div]
    exact ⟨mul_nonneg ih.1 h₀,(mul_le_of_le_one_left h₀ ih.2).trans h₁⟩

lemma P_le {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    P x (k+1) ≤ x * (2:ℝ)⁻¹^(k+1) := by
  obtain ⟨h₀,_,h⟩ := factor (show 0 ≤ x / 2^(k+1) by positivity)
  rw [P,neg_div,inv_pow,← div_eq_mul_inv]
  exact (mul_le_of_le_one_left h₀ (P_unit hx k).2).trans h

lemma sum_geom : Summable fun k : ℕ => (2:ℝ)⁻¹^k :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

lemma geo_eq : (∑' k : ℕ, (2:ℝ)⁻¹^k) = 2 := by
  rw [tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ (2:ℝ)⁻¹) (by norm_num)]
  norm_num

lemma P_sum {x : ℝ} (hx : 0 ≤ x) : Summable (P x) := by
  apply Summable.of_nonneg_of_le (fun k => (P_unit hx k).1) _ (sum_geom.mul_left (1+x))
  intro k
  cases k with
  | zero => simp [P,hx]
  | succ k =>
    exact (P_le hx k).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

lemma B_bounds {x : ℝ} (hx : 0 ≤ x) : 1 ≤ B x ∧ B x ≤ 1+x := by
  rw [B,(P_sum hx).tsum_eq_zero_add,show P x 0 = 1 by rfl]
  refine ⟨le_add_of_nonneg_right (tsum_nonneg fun k => (P_unit hx (k+1)).1),?_⟩
  gcongr
  have h := ((P_sum hx).comp_injective (add_left_injective 1)).tsum_le_tsum
    (fun k => P_le hx k) ((sum_geom.comp_injective (add_left_injective 1)).mul_left x)
  have hg := geo_eq
  rw [sum_geom.tsum_eq_zero_add] at hg
  have he : (∑' k : ℕ, (2:ℝ)⁻¹^(k+1)) = 1 := by rw [pow_zero] at hg; linarith only [hg]
  simpa only [Function.comp_apply,tsum_mul_left,he,mul_one] using h

lemma P_shift (x : ℝ) (k : ℕ) :
    P (2*x) (k+1) = (1-exp (-x))*P x k := by
  induction k with
  | zero => simp [P,show -(2*x)/2 = -x by ring]
  | succ k ih =>
    rw [P,ih,P,show -(2*x)/2^(k+1+1) = -x/2^(k+1) by
      rw [pow_succ _ (k+1)]; field_simp]
    ring

lemma doubling {x : ℝ} (hx : 0 ≤ x) : B (2*x) = 1 + (1-exp (-x))*B x := by
  unfold B
  rw [(P_sum (by positivity : 0 ≤ 2*x)).tsum_eq_zero_add,show P (2*x) 0 = 1 by rfl]
  simp only [P_shift, tsum_mul_left]

lemma loss_pos {x : ℝ} (hx : 0 < x) (k : ℕ) : 0 < loss x k :=
  mul_pos (exp_pos _) (zero_lt_one.trans_le (B_bounds (by positivity)).1)

lemma loss_le {x : ℝ} (hx : 0 < x) (k : ℕ) :
    loss x k ≤ 4 / x * (2:ℝ)⁻¹^k := by
  let a := (2:ℝ)^k * x
  have ha : 0 < a := by unfold a; positivity
  have ht := add_one_le_exp (a/2)
  have h : a * (1+a) ≤ 4 * exp a := by
    have hb : 1+a ≤ 2 * exp (a/2) := by linarith
    have hh := mul_le_mul (show a ≤ 2 * exp (a/2) by linarith) hb (by positivity) (by positivity)
    rw [show 2*exp (a/2)*(2*exp (a/2)) = 4*(exp (a/2)*exp (a/2)) by ring,
      ← exp_add,add_halves] at hh
    exact hh
  change exp (-a)*B a ≤ _
  rw [show 4/x*(2:ℝ)⁻¹^k = 4/a by rw [inv_pow];unfold a;field_simp,
      exp_neg,inv_mul_eq_div,div_le_div_iff₀ (exp_pos _) ha,mul_comm]
  exact (mul_le_mul_of_nonneg_left (B_bounds ha.le).2 ha.le).trans h

lemma loss_sum {x : ℝ} (hx : 0 < x) : Summable (loss x) :=
  Summable.of_nonneg_of_le (fun i => (loss_pos hx i).le) (loss_le hx)
    (sum_geom.mul_left (4/x))

lemma loss_bounds {x : ℝ} (hx : 0 < x) :
    0 < (∑' k, loss x k) ∧ (∑' k, loss x k) ≤ 8/x := by
  constructor
  · exact (loss_pos hx 0).trans_le ((loss_sum hx).le_tsum 0 fun i _ => (loss_pos hx i).le)
  have h := (loss_sum hx).tsum_le_tsum (loss_le hx) (sum_geom.mul_left (4/x))
  rw [tsum_mul_left,geo_eq] at h
  exact h.trans_eq (by ring)

lemma periodic {x : ℝ} (hx : 0 < x) : F (2*x) = F x := by
  have hlog : 0 < log 2 := log_pos (by norm_num)
  have he (k : ℕ) : loss x (k+1) = loss (2*x) k := by
    simp only [loss,pow_succ,mul_assoc]
  rw [F,F,doubling hx.le,(loss_sum hx).tsum_eq_zero_add,log_mul (by norm_num) hx.ne']
  simp only [he,show loss x 0 = exp (-x)*B x by simp [loss]]
  field_simp
  ring

lemma periodic_pow {x : ℝ} (hx : 0 < x) (n : ℕ) : F (2^n*x) = F x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',mul_assoc,periodic (by positivity),ih]

lemma P_cont (k : ℕ) : Continuous (fun x => P x k) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    simp only [P]
    exact ih.mul (by fun_prop)

lemma B_cont (a : ℝ) : ContinuousOn B (Set.Icc 0 a) := by
  apply continuousOn_tsum (f:=fun k x => P x k)
    (fun k => (P_cont k).continuousOn) (sum_geom.mul_left (1+a))
  intro k x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (P_unit hx.1 k).1]
  cases k with
  | zero => simp [P,hx.1.trans hx.2]
  | succ k =>
    exact (P_le hx.1 k).trans
      (mul_le_mul_of_nonneg_right (by linarith [hx.2]) (by positivity))

lemma F_cont : ContinuousOn F (Set.Icc 1 2) := by
  have hl (k : ℕ) : ContinuousOn (fun x => loss x k) (Set.Icc 1 2) := by
    apply ContinuousOn.mul (by fun_prop : ContinuousOn
      (fun x : ℝ => exp (-(2^k*x))) (Set.Icc 1 2))
    apply (B_cont (2^k * 2)).comp (by fun_prop : ContinuousOn
      (fun x : ℝ => 2^k*x) (Set.Icc 1 2))
    intro x hx
    exact ⟨by have := hx.1; positivity,mul_le_mul_of_nonneg_left hx.2 (by positivity)⟩
  have ht : ContinuousOn (fun x => ∑' k, loss x k) (Set.Icc 1 2) := by
    apply continuousOn_tsum (f:=fun k x => loss x k) hl (sum_geom.mul_left 4)
    intro k x hx
    have hp : 0 < x := zero_lt_one.trans_le hx.1
    rw [Real.norm_eq_abs,abs_of_pos (loss_pos hp k)]
    exact (loss_le hp k).trans (mul_le_mul_of_nonneg_right
      (div_le_self (by norm_num) hx.1) (by positivity))
  have hb : ContinuousOn B (Set.Icc 1 2) :=
    (B_cont 2).mono (Set.Icc_subset_Icc_left zero_le_one)
  exact (hb.sub ht).sub ((continuousOn_id.log
    (fun _ hx => (zero_lt_one.trans_le hx.1).ne')).div_const _)

/-! ## Uniform de-Poissonization

A weight on the product discrepancy pays for all future terms.
The local errors then telescope against y ↦ 1024 / (1+y).
-/
lemma P_le_term (s k : ℕ) : P s k ≤ term s k := by
  induction k with
  | zero => simp [P]
  | succ k ih =>
    rw [P,term_next]
    rw [neg_div]
    apply mul_le_mul ih _ (factor (by positivity)).1 (term_unit _ _).1
    exact sub_le_sub_left (by rw [← neg_div]; exact defect_exp s _) _

lemma single_defect (s : ℕ) {u : ℝ} (hu' : u ≤ 1/2) :
    exp (-(s:ℝ)*u) - (1-u)^s ≤ 2*(s:ℝ)*u^2 * exp (-(s:ℝ)*u) := by
  have ha : 0 < 1-u := by linarith
  have hb : -u-2*u^2 ≤ log (1-u) := by
    apply le_trans _ (one_sub_inv_le_log_of_pos ha)
    rw [le_sub_comm,inv_eq_one_div,div_le_iff₀ ha]
    nlinarith [mul_nonneg (sq_nonneg u) (show 0 ≤ 1-2*u by linarith)]
  have h : exp (-(s:ℝ)*u)*(-2*(s:ℝ)*u^2 + 1) ≤ (1-u)^s := by
    apply le_trans (mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos _).le)
    rw [← exp_add,← exp_log (pow_pos ha s),log_pow,exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) s)]
  linarith

lemma defect_error (s k : ℕ) :
    (s:ℝ)*(exp (-(s:ℝ)/2^(k+1))-defect s (k+1)) ≤
      2*((s:ℝ)/2^(k+1))^2 * exp (-(s:ℝ)/2^(k+1)) := by
  have h : (2:ℝ)⁻¹^(k+1) ≤ 1/2 := by
    rw [pow_succ,one_div]
    exact mul_le_of_le_one_left (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
  have hm := mul_le_mul_of_nonneg_left (single_defect s h)
    (Nat.cast_nonneg (α:=ℝ) s)
  unfold defect
  rw [inv_pow,← div_eq_mul_inv] at hm
  rw [inv_pow]
  apply hm.trans_eq
  simp only [div_eq_mul_inv]
  ring

lemma weighted_bound {y : ℝ} (hy : 0 ≤ y) :
    (1+y) * (2*y^2*exp (-y)) ≤ 1024 / (1+y) - 1024 / (1+2*y) := by
  have h : 1+y ≤ 4 * exp (y/4) := by linarith [add_one_le_exp (y/4)]
  have h1 : y * (1+y)^2 * (1+2*y) ≤ 512 * exp y := by
    have ha : y * (1+y)^2 * (1+2*y) ≤ (4*exp (y/4)) * (4*exp (y/4))^2 * (8*exp (y/4)) := by
      gcongr <;> linarith
    apply ha.trans_eq
    rw [show (4*exp (y/4)) * (4*exp (y/4))^2 * (8*exp (y/4)) =
            512 * exp (y/4)^4 by ring,← Real.exp_nat_mul]
    norm_num
    ring
  rw [exp_neg]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left h1 hy]

lemma step_factor (s k : ℕ) :
    (1+(s:ℝ)/2^(k+1)) * (1-defect s (k+1)) ≤ (s:ℝ)/2^k := by
  let y := (s:ℝ)/2^(k+1)
  have hy : 0 ≤ y := by unfold y; positivity
  have h : 1-defect s (k+1) ≤ y := by
    have h₁ : (2:ℝ)⁻¹^(k+1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h₂ := one_add_mul_le_pow (show -2 ≤ -((2:ℝ)⁻¹^(k+1)) by linarith) s
    unfold defect y
    rw [sub_eq_add_neg 1 ((2:ℝ)⁻¹^(k+1))]
    rw [inv_pow] at h₂ ⊢
    simp only [div_eq_mul_inv]
    linarith
  rw [show (s:ℝ)/2^k = 2*y by unfold y;rw [pow_succ];field_simp]
  change (1+y) * (1-defect s (k+1)) ≤ 2*y
  rcases le_total y 1 with hl|hl
  · exact (mul_le_mul_of_nonneg_left h (by positivity)).trans (by nlinarith)
  · exact (mul_le_of_le_one_right (by positivity)
      (sub_le_self _ (defect_unit _ _).1)).trans (by linarith)

def err (s k : ℕ) := (s:ℝ) * (term s k - P s k)
lemma err_nonneg (s k : ℕ) : 0 ≤ err s k :=
  mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (P_le_term s k))

lemma err_succ (s k : ℕ) :
    err s (k+1) ≤ (1-defect s (k+1)) * err s k +
       2*((s:ℝ)/2^(k+1))^2 * exp (-(s:ℝ)/2^(k+1)) := by
  have hp := (P_unit (Nat.cast_nonneg (α:=ℝ) s) k).2
  have hd := mul_le_of_le_one_right
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) s) (sub_nonneg.mpr (defect_exp s (k+1)))) hp
  have he := hd.trans (defect_error s k)
  unfold err
  rw [term_next,P]
  linarith only [he]

def cost (s k : ℕ) := (1+(s:ℝ)/2^k) * err s k
def pot (s k : ℕ) := 1024 / (1+(s:ℝ)/2^k)

lemma step (s k : ℕ) :
    err s k + cost s (k+1) ≤ cost s k + pot s (k+1) - pot s k := by
  have he := mul_le_mul_of_nonneg_left (err_succ s k) (by positivity :
    (0:ℝ) ≤ 1+(s:ℝ)/2^(k+1))
  have hf := mul_le_mul_of_nonneg_right (step_factor s k) (err_nonneg s k)
  have hw := weighted_bound (show (0:ℝ) ≤ s/2^(k+1) by positivity)
  rw [show 2*((s:ℝ)/2^(k+1)) = (s:ℝ)/2^k by rw [pow_succ];field_simp,← neg_div] at hw
  unfold cost pot
  linarith only [he,hf,hw]

lemma partial_bound (s N : ℕ) : ∑ k ∈ range N, err s k ≤ 1024 := by
  have h (n : ℕ) : ∑ k ∈ range n, err s k + cost s n ≤ pot s n := by
    induction n with
    | zero => simp only [sum_range_zero,zero_add,cost,err,term_zero,P,sub_self,mul_zero,pot]
              positivity
    | succ n ih =>
      rw [sum_range_succ]
      linarith only [ih,step s n]
  have hc : 0 ≤ cost s N :=
    mul_nonneg (by positivity) (err_nonneg _ _)
  exact (le_add_of_nonneg_right hc).trans ((h N).trans
    (div_le_self (by norm_num) (le_add_of_nonneg_right (by positivity))))

lemma error_bound {s : ℕ} (hs : 1 ≤ s) : series s - B s ≤ 1024 / s := by
  have hp : (0:ℝ) < s := by exact_mod_cast (show 0<s by omega)
  have he : Summable (err s) :=
    ((summable_terms hs).sub (P_sum hp.le)).mul_left (s:ℝ)
  have hu := le_of_tendsto he.hasSum.tendsto_sum_nat
    (Eventually.of_forall (partial_bound s))
  unfold err at hu
  rw [tsum_mul_left,(summable_terms hs).tsum_sub (P_sum hp.le)] at hu
  rw [le_div_iff₀ hp,mul_comm]
  exact hu

/-! ## The sharp uniform additive constant. -/

lemma compare {s : ℕ} (hs : 1 ≤ s) :
    F s < offset s ∧ offset s ≤ F s + 1032/s := by
  have hp : (0:ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hlo : B s ≤ series s :=
    (P_sum hp.le).tsum_le_tsum (P_le_term s) (summable_terms hs)
  have hu := error_bound hs
  obtain ⟨hl,hr⟩ := loss_bounds hp
  have he : (1032:ℝ)/s = 1024/s+8/s := by ring
  unfold offset F
  constructor <;> linarith

def indices (x : ℝ) (k : ℕ) : ℕ := ⌊x * 2^k⌋₊

lemma indices_top {x : ℝ} (hx : x ∈ Set.Icc 1 2) :
    Tendsto (indices x) atTop atTop :=
  tendsto_nat_floor_atTop.comp (Tendsto.const_mul_atTop
    (zero_lt_one.trans_le hx.1)
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)))

lemma indices_range {x : ℝ} (hx : x ∈ Set.Icc 1 2) (k : ℕ) :
    (indices x k : ℝ)/2^k ∈ Set.Icc 1 2 := by
  have h1 : 2^k ≤ indices x k := by
    apply Nat.le_floor
    push_cast
    exact le_mul_of_one_le_left (by positivity) hx.1
  have h2 : (indices x k : ℝ) ≤ x*2^k := Nat.floor_le
    (mul_nonneg (zero_le_one.trans hx.1) (by positivity))
  constructor
  · rw [one_le_div (by positivity)]
    exact_mod_cast h1
  · exact (div_le_iff₀ (by positivity)).mpr (h2.trans
      (mul_le_mul_of_nonneg_right hx.2 (by positivity)))

lemma normalized {s : ℕ} (hs : 1 ≤ s) :
    F s ∈ F '' Set.Icc 1 2 := by
  let n := Nat.log 2 s
  let x := (s:ℝ)/2^n
  have h0 : 1 ≤ x := by
    apply (one_le_div (by positivity : (0:ℝ)<2^n)).mpr
    exact_mod_cast (Nat.pow_log_le_self 2 (show s ≠ 0 by omega))
  have hu : x ≤ 2 := by
    apply (div_le_iff₀ (by positivity : (0:ℝ)<2^n)).mpr
    rw [mul_comm, ← pow_succ]
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) s).le
  refine ⟨x,⟨h0,hu⟩,?_⟩
  rw [← periodic_pow (zero_lt_one.trans_le h0) n]
  unfold x
  rw [mul_div_cancel₀ _ (by positivity)]

/-- Every value of the periodic profile is approached by the integer sequence. -/
theorem subsequence {x : ℝ} (hx : x ∈ Set.Icc 1 2) :
    Tendsto (fun k => offset (indices x k)) atTop (𝓝 (F x)) := by
  have htop := indices_top hx
  have hnorm : Tendsto (fun k : ℕ => (indices x k:ℝ)/2^k) atTop (𝓝 x) :=
    (tendsto_nat_floor_mul_div_atTop (zero_le_one.trans hx.1)).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))
  have hw : Tendsto (fun k : ℕ => (indices x k:ℝ)/2^k) atTop
      (𝓝[Set.Icc 1 2] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨hnorm,Eventually.of_forall (indices_range hx)⟩
  have hf : Tendsto (fun k => F (indices x k)) atTop (𝓝 (F x)) := by
    apply ((F_cont x hx).tendsto.comp hw).congr'
    filter_upwards with k
    change F ((indices x k:ℝ)/2^k) = _
    rw [← periodic_pow (zero_lt_one.trans_le (indices_range hx k).1) k]
    rw [mul_div_cancel₀ _ (by positivity)]
  have hz : Tendsto (fun k => (1032:ℝ) / indices x k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp htop)
  have hu := hf.add hz
  rw [add_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hf hu
  · filter_upwards [htop.eventually (eventually_ge_atTop 1)] with k hk
    exact (compare hk).1.le
  · filter_upwards [htop.eventually (eventually_ge_atTop 1)] with k hk
    exact (compare hk).2

/-- Largest c for which S(s) ≥ log₂(s)+c holds for every positive integer s.
Every individual instance is strict at this optimal c. -/
theorem best_constant :
    ∃ x ∈ Set.Icc (1:ℝ) 2,
      IsLeast (F '' Set.Icc 1 2) (F x) ∧
      IsGreatest {c : ℝ | ∀ s : ℕ, 1 ≤ s → log s / log 2 + c ≤ series s} (F x) ∧
      (∀ s : ℕ, 1 ≤ s → log s / log 2 + F x < series s) ∧
      Tendsto (fun k => offset (indices x k)) atTop (𝓝 (F x)) := by
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (by norm_num : (1:ℝ) ≤ 2)) F_cont
  have hlo : IsLeast (F '' Set.Icc 1 2) (F x) := by
    refine ⟨⟨x,hx,rfl⟩,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact hm hy
  have hs (s : ℕ) (hp : 1 ≤ s) : log s / log 2 + F x < series s := by
    have h := (hlo.2 (normalized hp)).trans_lt (compare hp).1
    unfold offset at h
    linarith
  refine ⟨x,hx,hlo,⟨fun s hp => (hs s hp).le,?_⟩,hs,subsequence hx⟩
  intro c hc
  apply ge_of_tendsto (subsequence hx)
  filter_upwards [(indices_top hx).eventually (eventually_ge_atTop 1)] with k hk
  unfold offset
  linarith only [hc (indices x k) hk]

/-! ## A quantitative strict margin. -/

lemma log_quad {u : ℝ} (hu : 0 ≤ u) (hv : u ≤ 1/2) :
    log (1-u) ≤ -u-u^2/2 := by
  let f (x : ℝ) := log (1-x) + x + x^2/2
  let g (x : ℝ) := -1/(1-x) + 1 + x
  have hd (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) (1/2)) : HasDerivAt f (g x) x := by
    have he : 1-x ≠ 0 := by linarith [hx.2]
    have h := hasDerivAt_id' x
    have hd := (((h.const_sub 1).log he).add h).add ((h.pow 2).div_const 2)
    exact hd.congr_deriv (by unfold g; norm_num)
  have hm : AntitoneOn f (Set.Icc (0:ℝ) (1/2)) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f':=g) (convex_Icc _ _)
    · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt
    intro x hx
    have hx' := (interior_subset hx).2
    have hp : 0 < 1-x := by linarith
    unfold g
    have hi : -1/(1-x) ≤ -(1+x) := by rw [div_le_iff₀ hp]; linarith only [sq_nonneg x]
    linarith
  have hh := hm (Set.left_mem_Icc.mpr (by norm_num)) ⟨hu,hv⟩ hu
  simp [f] at hh
  linarith

lemma yexp {y : ℝ} (hy : 1 ≤ y) (hy' : y ≤ 2) :
    1/exp 1 ≤ y^2*exp (-y) := by
  have hp : 0 < y := by linarith
  have hb : y-1 ≤ 2*(1-y⁻¹) := by
    field_simp
    nlinarith
  have hl : -1 ≤ log y + log y + -y := by
    linarith only [hb,one_sub_inv_le_log_of_pos hp]
  have he := Real.exp_le_exp.mpr hl
  rw [exp_neg,exp_add,exp_add,exp_log hp] at he
  simpa only [one_div,sq] using he

lemma defect_gain (s : ℕ) {u : ℝ} (hu : 0 ≤ u) (hv : u ≤ 1/2)
    (hy : 1 ≤ (s:ℝ)*u) (hy' : (s:ℝ)*u ≤ 2) :
    1/(3*exp 1) ≤ (s:ℝ)*(exp (-((s:ℝ)*u)) - (1-u)^s) := by
  let y := (s:ℝ)*u
  let a := (s:ℝ)*u^2/2
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : a ≤ 1/2 := by
    have h := mul_le_mul hy' hv hu (by norm_num)
    unfold a
    nlinarith
  have hz : 0 < 1-u := by linarith
  have ht : (1-u)^s ≤ exp (-y-a) := by
    rw [← exp_log (pow_pos hz s),log_pow,Real.exp_le_exp]
    unfold y a
    linarith only [mul_le_mul_of_nonneg_left (log_quad hu hv) (Nat.cast_nonneg (α:=ℝ) s)]
  rw [exp_sub,le_div_iff₀ (exp_pos _)] at ht
  have hs : (1-u)^s*(a+1) ≤ exp (-y) :=
    (mul_le_mul_of_nonneg_left (add_one_le_exp _) (pow_nonneg hz.le s)).trans ht
  have h₀ : 0 ≤ exp (-y) - (1-u)^s := by nlinarith [pow_pos hz s]
  have h₁ : a * exp (-y) ≤ 3/2 * (exp (-y) - (1-u)^s) := by
    nlinarith only [hs,mul_nonneg (sub_nonneg.mpr hb) h₀]
  have h₂ : 1/exp 1 ≤ 2*(s:ℝ)*(3/2 * (exp (-y) - (1-u)^s)) := by
    calc
      _ ≤ y^2*exp (-y) := yexp hy hy'
      _ = 2*(s:ℝ)*(a*exp (-y)) := by unfold a y; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h₁ (by positivity)
  change 1/(3*exp 1) ≤ (s:ℝ)*(exp (-y)-(1-u)^s)
  rw [show 1/(3*exp 1) = (1/exp 1)/3 by ring]
  linarith only [h₂]

lemma before_contact {s k : ℕ} (hy : 1 ≤ (s:ℝ)/2^(k+1)) :
    5/6 ≤ term s k := by
  let q := exp (-((s:ℝ)/2^(k+1))/8)
  have hp : 0 ≤ q := (exp_pos _).le
  have hq : q ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h : q^16 ≤ 1/7 := by
    unfold q
    rw [← Real.exp_nat_mul]
    apply le_trans (b:=exp (-(1+1)))
    · rw [Real.exp_le_exp]
      push_cast
      linarith
    rw [exp_neg,exp_add,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith [Real.exp_one_gt_d9])
  have hh := before s (k+1) (pow_nonneg hp 16) (show q^16 < 1 by linarith)
    (fun _ hi => gap_bound hi (le_refl q) hq) k (by omega)
  rw [show k+1-k=1 by omega,pow_one] at hh
  have hq' : q^16/(1-q^16) ≤ 1/6 := by
    rw [div_le_iff₀ (by linarith : 0 < 1-q^16)]
    linarith
  linarith

lemma gain {s : ℕ} (hs : 2 ≤ s) : 1/(10*(s:ℝ)) < series s - B s := by
  have hp : 0 < (s:ℝ) := by exact_mod_cast (show 0 < s by omega)
  have h₀ := Nat.pow_log_le_self 2 (show s ≠ 0 by omega)
  have h₁ := Nat.lt_pow_succ_log_self (by decide : 1 < 2) s
  have h₂ : Nat.log 2 s ≠ 0 := by
    intro h; rw [h] at h₁; norm_num at h₁; omega
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero h₂
  rw [hk] at h₀ h₁
  have hl : 1 ≤ (s:ℝ)/2^(k+1) := by
    rw [one_le_div (by positivity)]
    exact_mod_cast h₀
  have hu : (s:ℝ)/2^(k+1) ≤ 2 := by
    rw [div_le_iff₀ (by positivity),mul_comm,← pow_succ]
    exact_mod_cast h₁.le
  have he : (2:ℝ)⁻¹^(k+1) ≤ 1/2 := by
    rw [pow_succ,one_div]
    exact mul_le_of_le_one_left (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
  have hd : 1/(3*exp 1) ≤ (s:ℝ)*(exp (-(s:ℝ)/2^(k+1)) - defect s (k+1)) := by
    have e : (s:ℝ)*((2:ℝ)⁻¹^(k+1)) = (s:ℝ)/2^(k+1) := by rw [inv_pow,← div_eq_mul_inv]
    have ht := defect_gain s (by positivity) he (e.symm ▸ hl) (e.symm ▸ hu)
    rw [e,← neg_div] at ht
    exact ht
  have hmin : 1/10 < 5/6 * (1/(3*exp 1)) := by
    field_simp
    linarith [Real.exp_one_lt_d9]
  have hg := hmin.trans_le (mul_le_mul (before_contact hl) hd (by positivity) (term_unit s k).1)
  have hm : (1:ℝ)/10 < (s:ℝ)*(term s (k+1) - P s (k+1)) := by
    have hx : 0 ≤ 1-exp (-(s:ℝ)/2^(k+1)) := by
      rw [neg_div]; exact (factor (by positivity)).1
    rw [term_next,P]
    linarith only [hg,mul_nonneg hp.le (mul_nonneg (sub_nonneg.mpr (P_le_term s k)) hx)]
  have hsum := (summable_terms (by omega : 1 ≤ s)).sub (P_sum hp.le)
  have hh := hsum.le_tsum (k+1) (fun i _ => sub_nonneg.mpr (P_le_term s i))
  rw [(summable_terms (by omega : 1 ≤ s)).tsum_sub (P_sum hp.le)] at hh
  rw [← div_div,div_lt_iff₀ hp,mul_comm]
  exact hm.trans_le (mul_le_mul_of_nonneg_left hh hp.le)

theorem margin {s : ℕ} (hs : 1 ≤ s) :
    F s + 1/(10*(s:ℝ)) < offset s := by
  have hp : 0 < (s:ℝ) := by exact_mod_cast (show 0 < s by omega)
  have hl := (loss_bounds hp).1
  unfold offset F
  rcases eq_or_lt_of_le hs with h|h
  · subst s
    have he := (loss_sum (show (0:ℝ)<1 by norm_num)).le_tsum 0
      (fun i _ => (loss_pos (by norm_num : (0:ℝ)<1) i).le)
    have hb : (1:ℝ) ≤ B 1 := (B_bounds (by norm_num)).1
    have hh : 1/10 < exp (-1) := by
      rw [exp_neg,← one_div]
      exact one_div_lt_one_div_of_lt (exp_pos _) (by linarith [Real.exp_one_lt_d9])
    have hq : B (1:ℕ) ≤ series 1 :=
      (P_sum (by norm_num : (0:ℝ) ≤ (1:ℕ))).tsum_le_tsum (P_le_term 1)
        (summable_terms (by decide))
    simp only [loss,pow_zero,one_mul] at he
    norm_num only [Nat.cast_one,mul_one] at hq ⊢
    unfold loss
    linarith only [he,hq,hh,mul_le_mul_of_nonneg_left hb (exp_pos (-1)).le]
  linarith only [gain (show 2 ≤ s by omega),hl]

/-- Sharpness persists even if one adds 1/(10s) to the lower bound. -/
theorem uniform_bound_iff (c : ℝ) :
    (∀ s : ℕ, 1 ≤ s → log s / log 2 + c + 1/(10*(s:ℝ)) < series s) ↔
    ∀ x ∈ Set.Icc (1:ℝ) 2, c ≤ F x := by
  constructor
  · intro h x hx
    apply ge_of_tendsto (subsequence hx)
    filter_upwards [(indices_top hx).eventually (eventually_ge_atTop 1)] with k hk
    have hh := h (indices x k) hk
    have hp : 0 ≤ 1/(10*(indices x k:ℝ)) := by positivity
    unfold offset
    linarith only [hh,hp]
  intro h s hs
  obtain ⟨x,hx,he⟩ := normalized hs
  have hc := h x hx
  have hm := margin hs
  unfold offset at hm
  linarith only [hm,hc,he]

theorem liminf_formula :
    IsLeast (F '' Set.Icc 1 2) (liminf offset atTop) := by
  obtain ⟨x,hx,hl,_,_,_⟩ := best_constant
  have he : IsGreatest {a : ℝ | ∀ᶠ s : ℕ in atTop, a ≤ offset s} (F x) := by
    constructor
    · filter_upwards [eventually_ge_atTop 1] with s hs
      exact (hl.2 (normalized hs)).trans (compare hs).1.le
    intro a ha
    exact ge_of_tendsto (subsequence hx) ((indices_top hx).eventually ha)
  rw [liminf_eq,he.csSup_eq]
  exact hl

theorem limsup_formula :
    IsGreatest (F '' Set.Icc 1 2) (limsup offset atTop) := by
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by norm_num : (1:ℝ) ≤ 2)) F_cont
  have hg : IsGreatest (F '' Set.Icc 1 2) (F x) := by
    refine ⟨⟨x,hx,rfl⟩,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact hm hy
  let A := {a : ℝ | ∀ᶠ s : ℕ in atTop, offset s ≤ a}
  have hup (m : ℕ) (hm : 1 ≤ m) : F x + 1032/(m:ℝ) ∈ A := by
    filter_upwards [eventually_ge_atTop m] with s hs
    apply (compare (hm.trans hs)).2.trans
    exact add_le_add (hg.2 (normalized (hm.trans hs))) (div_le_div_of_nonneg_left
      (by norm_num) (by exact_mod_cast (show 0 < m by omega)) (by exact_mod_cast hs))
  have hlow : F x ∈ lowerBounds A := by
    intro a ha
    exact le_of_tendsto (subsequence hx) ((indices_top hx).eventually ha)
  have he : sInf A = F x := by
    apply le_antisymm _ (le_csInf ⟨_,hup 1 le_rfl⟩ hlow)
    have hz : Tendsto (fun m : ℕ => (1032:ℝ)/m) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have he := (tendsto_const_nhds (x:=F x)).add hz
    rw [add_zero] at he
    apply ge_of_tendsto he
    filter_upwards [eventually_ge_atTop 1] with m hm
    exact csInf_le ⟨_,hlow⟩ (hup m hm)
  change IsGreatest _ (sInf A)
  rw [he]
  exact hg

/-! ## Two rigorously separated values of the profile

The doubling recursion makes it sufficient to enclose exp(-u) and B(u)
when u is tiny, and then perform just 48 pairs of squarings and products.
-/

namespace Check
def base : ℕ := 2^96
def val (a : ℕ) : ℝ := a / (base:ℝ)
lemma base_pos : (0:ℝ) < base := by unfold base; positivity
lemma val_mono : Monotone val := by
  intro a b h
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h) base_pos.le
lemma val_nonneg (a : ℕ) : 0 ≤ val a := div_nonneg (by positivity) base_pos.le
lemma val_base : val base = 1 := div_self base_pos.ne'
lemma val_add (a b : ℕ) : val (a+b) = val a + val b := by
  simp only [val,Nat.cast_add,add_div]
lemma val_comp {a : ℕ} (h : a ≤ base) : val (base-a) = 1-val a := by
  rw [val, Nat.cast_sub h, sub_div, div_self base_pos.ne']
  rfl

def down (a b : ℕ) := a*b/base
def up (a b : ℕ) := a*b/base+1
lemma floor_mul (a b : ℕ) : val (down a b) ≤ val a * val b := by
  have h : (↑(down a b):ℝ)*base ≤ (a:ℝ)*b := by
    exact_mod_cast (Nat.div_mul_le_self (a*b) base)
  unfold val
  have hp := base_pos
  field_simp
  exact h
lemma ceil_mul (a b : ℕ) : val a * val b ≤ val (up a b) := by
  have h : (a:ℝ)*b ≤ (base:ℝ)*up a b := by
    exact_mod_cast (Nat.lt_mul_div_succ (a*b) (show base > 0 by unfold base; positivity)).le
  unfold val
  have hp := base_pos
  field_simp
  linarith only [h]

structure Box where
  el : ℕ
  eu : ℕ
  bl : ℕ
  bu : ℕ

def Good (p : Box) (x : ℝ) : Prop :=
  p.eu ≤ base ∧ val p.el ≤ exp (-x) ∧ exp (-x) ≤ val p.eu ∧
  val p.bl ≤ B x ∧ B x ≤ val p.bu

def twice (p : Box) : Box :=
  ⟨down p.el p.el, min base (up p.eu p.eu),
    base + down (base-p.eu) p.bl, base + up (base-p.el) p.bu⟩

lemma twice_good {x : ℝ} (hx : 0 ≤ x) {p : Box} (h : Good p x) :
    Good (twice p) (2*x) := by
  obtain ⟨hu,hl,hr,ha,hb⟩ := h
  have he : exp (-x) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have hle : p.el ≤ base := by
    have hh := hl.trans he
    rw [val,div_le_one base_pos] at hh
    exact_mod_cast hh
  have h₀ := (val_nonneg p.bl).trans ha
  have h₂ : exp (-(2*x)) = exp (-x)*exp (-x) := by rw [← exp_add];congr 1;ring
  unfold Good twice
  dsimp only
  rw [h₂,doubling hx,val_add,val_add,val_base]
  refine ⟨min_le_left _ _,?_,?_,?_,?_⟩
  · exact (floor_mul _ _).trans (mul_self_le_mul_self (val_nonneg _) hl)
  · rw [val_mono.map_min,val_base]
    exact le_min ((mul_le_of_le_one_left (exp_pos _).le he).trans he)
      ((mul_self_le_mul_self (exp_pos _).le hr).trans (ceil_mul _ _))
  · apply add_le_add le_rfl
    apply (floor_mul _ _).trans
    rw [val_comp hu]
    exact mul_le_mul (sub_le_sub_left hr _) ha (val_nonneg _) (sub_nonneg.mpr he)
  · apply add_le_add le_rfl
    apply le_trans _ (ceil_mul _ _)
    rw [val_comp hle]
    exact mul_le_mul (sub_le_sub_left hl _) hb h₀ (sub_nonneg.mpr (hl.trans he))

def init (m : ℕ) : Box :=
  ⟨base-m*2^48,base-m*2^48+m*m,base,base+m*2^48⟩

lemma init_good (m : ℕ) (hm : m ≤ 128) :
    Good (init m) ((m:ℝ)/2^48) := by
  let u := (m:ℝ)/2^48
  have hu : 0 ≤ u := by unfold u; positivity
  have hm' : m * 2^48 ≤ base := by unfold base; norm_num; omega
  have hb : m*m ≤ m*2^48 := Nat.mul_le_mul_left m (by norm_num;omega)
  have hval : val (m*2^48) = u := by
    unfold val u base
    push_cast
    ring
  have hs : val (m*m) = u^2 := by
    unfold val u base
    push_cast
    ring
  change Good _ u
  unfold Good init
  dsimp only
  rw [val_add,val_add,val_comp hm',val_base,hval,hs]
  refine ⟨by omega, by linarith [add_one_le_exp (-u)], ?_, (B_bounds hu).1,(B_bounds hu).2⟩
  rw [exp_neg,← one_div]
  apply (one_div_le_one_div_of_le (show 0 < u+1 by linarith) (add_one_le_exp u)).trans
  rw [div_le_iff₀ (by linarith : 0 < u+1)]
  linarith only [pow_nonneg hu 3]

def run (m : ℕ) : ℕ → Box
  | 0 => init m
  | k+1 => twice (run m k)

lemma run_good (m : ℕ) (hm : m ≤ 128) (k : ℕ) :
    Good (run m k) (2^k * ((m:ℝ)/2^48)) := by
  induction k with
  | zero => simpa only [pow_zero,one_mul,run] using init_good m hm
  | succ k ih =>
    rw [run,pow_succ',mul_assoc]
    exact twice_good (by positivity) ih

lemma enclosed (m : ℕ) (hm : m ≤ 128) :
    val (run m 48).bl ≤ B m ∧ B m ≤ val (run m 48).bu := by
  have h := run_good m hm 48
  rw [mul_div_cancel₀ _ (by positivity)] at h
  exact h.2.2.2

set_option maxRecDepth 4000 in
lemma lower_B : (66295051:ℝ)/10^7 ≤ B 64 := by
  have hl : 66295051*base ≤ (run 64 48).bl * 10^7 := by decide +kernel
  have hh := (enclosed 64 (by decide)).1
  norm_num only [Nat.cast_ofNat] at hh
  apply le_trans _ hh
  rw [val,div_le_div_iff₀ (by norm_num) base_pos]
  exact_mod_cast hl

set_option maxRecDepth 4000 in
lemma upper_B : B 96 ≤ (721446:ℝ)/10^5 := by
  have hu : (run 96 48).bu * 10^5 ≤ 721446*base := by decide +kernel
  have hh := (enclosed 96 (by decide)).2
  norm_num only [Nat.cast_ofNat] at hh
  apply hh.trans
  rw [val, div_le_div_iff₀ base_pos (by norm_num)]
  exact_mod_cast hu

lemma loss_64 : (∑' k, loss 64 k) ≤ 1/10^8 := by
  have h (k : ℕ) : loss 64 k ≤ (2/2^32)*(2:ℝ)⁻¹^k := by
    let y : ℝ := 2^k*64
    have hy : 0 < y := by unfold y; positivity
    have hp : 32+(k:ℝ) ≤ y/2 := by
      have ht : (k:ℝ)+1 ≤ 2^k := by exact_mod_cast Nat.lt_two_pow_self (n:=k)
      unfold y
      linarith only [ht,Nat.cast_nonneg (α:=ℝ) k]
    have he : (2:ℝ)^(32+k) ≤ exp (y/2) := by
      calc
        _ ≤ exp 1 ^ (32+k) := pow_le_pow_left₀ (by norm_num) (by
          linarith [Real.exp_one_gt_d9]) _
        _ ≤ _ := by rw [← Real.exp_nat_mul,exp_le_exp];push_cast;linarith
    have hb : B y ≤ 2*exp (y/2) :=
      (B_bounds hy.le).2.trans (by linarith [add_one_le_exp (y/2)])
    change exp (-y) * B y ≤ _
    apply (mul_le_mul_of_nonneg_left hb (exp_pos _).le).trans
    rw [show exp (-y)*(2*exp (y/2)) = 2 / exp (y/2) by
      rw [div_eq_mul_inv 2 (exp (y/2)),← exp_neg, mul_left_comm,← exp_add];congr 2;ring]
    apply (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) (by positivity) he).trans_eq
    rw [pow_add,inv_pow];field_simp
  have hh := (loss_sum (by norm_num : (0:ℝ)<64)).tsum_le_tsum h
    (sum_geom.mul_left (2/2^32))
  rw [tsum_mul_left,geo_eq] at hh
  exact hh.trans (by norm_num)

lemma log96 : (6:ℝ)+389/665 < log 96 / log 2 := by
  have hn : (2:ℕ)^1054 < 3^665 := by decide +kernel
  have hr : (2:ℝ)^1054 < 3^665 := by exact_mod_cast hn
  have hh := Real.log_lt_log (by positivity) hr
  rw [Real.log_pow,Real.log_pow] at hh
  norm_num only [Nat.cast_ofNat] at hh
  rw [lt_div_iff₀ (log_pos (by norm_num)),
    show (96:ℝ) = 2^5*3 by norm_num,Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
  push_cast
  linarith

lemma log64 : log 64 / log 2 = 6 := by
  rw [show (64:ℝ) = 2^6 by norm_num,Real.log_pow]
  push_cast
  field_simp

end Check

/-- The range of the dyadic profile has width larger than 7·10⁻⁶. -/
theorem separate_values :
    F (3/2) < 629498/10^6 ∧ 629505/10^6 < F 1 := by
  have he := periodic_pow (by norm_num : (0:ℝ) < 3/2) 6
  have hf := periodic_pow (by norm_num : (0:ℝ) < 1) 6
  norm_num only [show (2:ℝ)^6*(3/2) = 96 by norm_num,
    show (2:ℝ)^6*1 = 64 by norm_num] at he hf
  rw [← he,← hf,F,F]
  constructor
  · linarith only [Check.upper_B,Check.log96,(loss_bounds (by norm_num : (0:ℝ)<96)).1]
  · linarith only [Check.lower_B,Check.log64,Check.loss_64]

theorem oscillation :
    liminf offset atTop < 629498/10^6 ∧ 629505/10^6 < limsup offset atTop := by
  exact ⟨(liminf_formula.2 ⟨3/2,by norm_num,rfl⟩).trans_lt separate_values.1,
    separate_values.2.trans_le (limsup_formula.2 ⟨1,by norm_num,rfl⟩)⟩

theorem no_limit (c : ℝ) : ¬ Tendsto offset atTop (𝓝 c) := by
  intro h
  have h1 : (1:ℝ) ∈ Set.Icc 1 2 := by norm_num
  have h2 : (3/2:ℝ) ∈ Set.Icc 1 2 := by norm_num
  have he : c = F 1 := tendsto_nhds_unique (h.comp (indices_top h1)) (subsequence h1)
  have hf : c = F (3/2) := tendsto_nhds_unique (h.comp (indices_top h2)) (subsequence h2)
  linarith only [he,hf,separate_values.1,separate_values.2]
end MO94143.Dyadic
end
