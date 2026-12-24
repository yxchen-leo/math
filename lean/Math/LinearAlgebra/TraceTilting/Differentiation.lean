module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.LinearAlgebra.TraceTilting.Weighted

/-!
# Differentiation of a spectral cutoff away from its breakpoints

The powers are real functional-calculus powers. All integrals over the
positive ray include an integrability statement.
-/

@[expose] public section
noncomputable section

open Matrix MeasureTheory Set TraceStrong Filter Topology Asymptotics
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace TraceBridge

set_option maxHeartbeats 950000

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ

/-- A tangent inequality in the inverse diagonal variable. It supplies the
other side of the derivative estimate after the scalar integrals are taken. -/
private lemma dual_tangent {K D A B : Mat} (hk : K.PosDef) (hd : D.PosDef)
    (ha : A.PosDef) (hb : B.PosDef) (he : B = K+D) :
    B⁻¹ - A⁻¹ ≤ A⁻¹ * ((A-B) + (A-B) * D⁻¹ * (A-B)) * A⁻¹ := by
  let V := (A-B)*A⁻¹
  have hv : Vᴴ = A⁻¹*(A-B) := by
    rw [show V = (A-B)*A⁻¹ from rfl, conjTranspose_mul, ha.inv.isHermitian.eq,
      conjTranspose_sub, ha.isHermitian.eq, hb.isHermitian.eq]
  have heq : (K+D)⁻¹ = B⁻¹ := by rw [he]
  have hpd := inv_drop hd hk.posSemidef
  rw [heq] at hpd
  have hle := (nonneg_iff_posSemidef.mpr (hpd.conjTranspose_mul_mul_same V))
  rw [mul_sub, sub_mul, sub_nonneg] at hle
  have hc : B⁻¹ * V = B⁻¹ - A⁻¹ := by
    dsimp only [V]
    rw [sub_mul, pd_right ha, mul_sub, mul_one, ← mul_assoc, pd_left hb, one_mul]
  have hi : Vᴴ * B⁻¹ * V = B⁻¹ - A⁻¹ - A⁻¹*(A-B)*A⁻¹ := by
    rw [mul_assoc, hc, hv, mul_sub, mul_assoc A⁻¹ (A-B) B⁻¹,
      sub_mul, pd_right hb, mul_sub, ← mul_assoc, pd_left ha, one_mul, mul_one]
  rw [hi, hv, show V = (A-B)*A⁻¹ from rfl] at hle
  rw [mul_add, add_mul, ← mul_assoc A⁻¹ ((A-B)*D⁻¹), ← mul_assoc]
  rw [← mul_assoc _ (A-B) A⁻¹] at hle
  exact sub_le_iff_le_add'.mp hle

private lemma cutoff_dual_factors {x y : n → ℝ} (hy : ∀ i, 0 < y i)
    {u : ℝ} (hu : 0 < u) :
    u • dg x - u • dg y +
        (u • dg x - u • dg y) * (u • dg y)⁻¹ * (u • dg x - u • dg y) =
      u • dg (fun i => (x i - y i) * (x i / y i)) := by
  rw [dg_smul, dg_smul, dg_sub, inv_dg (fun i => mul_pos hu (hy i)),
    dg_mul, dg_mul, dg_add, dg_smul]
  congr 1
  funext i
  have h := hy i
  field_simp
  ring

private lemma upper_level {K : Mat} (hK : K.PosDef) {x y : n → ℝ}
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) {s : ℝ} (hs : s ∈ Ioo 0 1) (j : n) :
    level s K y j - level s K x j ≤
    ∑ i, ((x i-y i) * (x i/y i)) * moment s K x j i := by
  have hm := Mass.sum fun i => (moment_mass hK hx hs j i).mul ((x i-y i)*(x i/y i))
  apply ((level_mass hK hy hs j).1.sub (level_mass hK hx hs j).1).mono hm
  intro u hu
  have hg := dual_tangent hK ((dg_pd hy).smul hu)
    (pd_plus hK hx hu) (pd_plus hK hy hu) rfl
  rw [add_sub_add_left_eq_sub, cutoff_dual_factors hy hu,
    Matrix.mul_smul, Matrix.smul_mul] at hg
  have hh := (Complex.nonneg_iff.mp
    ((nonneg_iff_posSemidef.mp (sub_nonneg.mpr hg)).diag_nonneg (i := j))).1
  simp only [Matrix.sub_apply, Complex.sub_re, sub_nonneg, Matrix.smul_apply,
    Complex.smul_re,smul_eq_mul] at hh
  change (res K y u j j).re - (res K x u j j).re ≤
    u * ((res K x u * dg (fun i => (x i-y i)*(x i/y i)) * res K x u) j j).re at hh
  rw [hentry (res_pos hK hx hu).isHermitian] at hh
  rw [← mul_sub]
  apply le_trans (mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hu.le _))
  rw [← mul_assoc,Real.rpow_sub_one hu.ne',div_mul_cancel₀ _ hu.ne',Finset.mul_sum]
  exact le_of_eq (Finset.sum_congr rfl fun i _ => by ring)

private def cutoffEntries (x : n → ℝ) (t : ℝ) (i : n) := min (x i) t / x i

omit [Fintype n] [DecidableEq n] in
private lemma cutoff_pos {x : n → ℝ} (hx : ∀ i, 0 < x i)
    {t : ℝ} (ht : 0 < t) (i : n) : 0 < cutoffEntries x t i :=
  div_pos (lt_min (hx i) ht) (hx i)

private def highFactor (x : n → ℝ) (t : ℝ) (i : n) :=
  if t < x i then (x i)⁻¹ else 0

private lemma level_squeeze {F : ℝ → ℝ} {t a : ℝ} (ht : 0 < t)
    (hb : ∀ᶠ z in 𝓝 t, (t-z)*a ≤ F z - F t ∧ F z - F t ≤ ((t-z)*(t/z))*a) :
    HasDerivAt F (-a) t := by
  have hd : HasDerivAt (fun z : ℝ => (t-z)*(t/z)*a) (-a) t := by
    have hh := (((hasDerivAt_id' t).const_sub t).fun_mul
      ((hasDerivAt_const t t).div (hasDerivAt_id' t) ht.ne')).mul_const a
    simpa only [Pi.div_apply, sub_self, zero_mul, div_self ht.ne', mul_one, add_zero,
      neg_mul, one_mul] using hh
  refine HasDerivAt.of_isLittleO ((IsBigO.of_bound 1 ?_).trans_isLittleO hd.isLittleO)
  filter_upwards [hb] with z hz
  simp only [Real.norm_eq_abs,smul_eq_mul,sub_self,zero_mul,sub_zero,one_mul]
  have hi : (z-t)*(-a) = (t-z)*a := by ring
  rw [hi, abs_of_nonneg (sub_nonneg.mpr hz.1)]
  exact (sub_le_sub hz.2 le_rfl).trans (le_abs_self _)

omit [DecidableEq n] in
private lemma squeeze_cutoff {x : n → ℝ} (hx : ∀ i, 0 < x i)
    {t : ℝ} (ht : 0 < t) (he : ∀ i, t ≠ x i) (f : ℝ → ℝ) (m : n → ℝ)
    (low : ∀ z, 0 < z →
      ∑ i, (cutoffEntries x t i - cutoffEntries x z i) * m i ≤ f z - f t)
    (high : ∀ z, 0 < z → f z - f t ≤
      ∑ i, ((cutoffEntries x t i - cutoffEntries x z i) *
        (cutoffEntries x t i / cutoffEntries x z i)) * m i) :
    HasDerivAt f (-(∑ i, highFactor x t i * m i)) t := by
  have hnb : ∀ᶠ z in 𝓝 t, ∀ i, (t < x i → z < x i) ∧ (x i < t → x i < z) := by
    apply eventually_all.mpr
    intro i
    rcases lt_or_gt_of_ne (he i) with h | h
    · filter_upwards [eventually_lt_nhds h] with z hz
      exact ⟨fun _ => hz, fun ht' => (ht'.not_ge h.le).elim⟩
    · filter_upwards [eventually_gt_nhds h] with z hz
      exact ⟨fun ht' => (ht'.not_ge h.le).elim, fun _ => hz⟩
  apply level_squeeze ht
  filter_upwards [hnb, eventually_gt_nhds ht] with z hz hz0
  have hall (i : n) :
      cutoffEntries x t i - cutoffEntries x z i = (t-z)*highFactor x t i ∧
      (cutoffEntries x t i - cutoffEntries x z i) *
        (cutoffEntries x t i / cutoffEntries x z i) = ((t-z)*(t/z))*highFactor x t i := by
    rcases lt_or_gt_of_ne (he i) with h | h
    · have hi := hx i
      simp only [cutoffEntries, min_eq_right h.le, min_eq_right ((hz i).1 h).le,
        highFactor, ite_eq_left h]
      constructor <;> field_simp
    · simp [cutoffEntries, min_eq_left h.le, min_eq_left ((hz i).2 h).le, highFactor, h.not_gt]
  rw [Finset.mul_sum,Finset.mul_sum]
  constructor
  · refine le_trans (le_of_eq (Finset.sum_congr rfl ?_))
      (low z hz0)
    intro i _
    rw [(hall i).1, mul_assoc]
  · refine le_trans (high z hz0)
      (le_of_eq (Finset.sum_congr rfl ?_))
    intro i _
    rw [(hall i).2, mul_assoc]

private lemma level_derivative {K : Mat} (hk : K.PosDef) {x : n → ℝ} (hx : ∀ i, 0 < x i)
    {s t : ℝ} (hs : s ∈ Ioo 0 1) (ht : 0 < t) (he : ∀ i, t ≠ x i) (j : n) :
    HasDerivAt (fun z => level s K (cutoffEntries x z) j)
      (-(∑ i, highFactor x t i * moment s K (cutoffEntries x t) j i)) t := by
  exact squeeze_cutoff hx ht he _ _
    (fun _ hz => level_tangent hk (cutoff_pos hx ht) (cutoff_pos hx hz) hs j)
    (fun _ hz => upper_level hk (cutoff_pos hx ht) (cutoff_pos hx hz) hs j)

/-- The diagonal resolvent derivative used just after (3.4). The expression
is scaled by 1/u as in the definition of h in the manuscript. -/
theorem resolvent_derivative {K : Mat} (hk : K.PosDef) {x : n → ℝ} (hx : ∀ i, 0 < x i)
    {t u : ℝ} (hu : 0 < u) (ht : 0 < t) (he : ∀ i, t ≠ x i) (j : n) :
    let R := (K + u • (1 : Mat))⁻¹
    let T := fun z : ℝ =>
      (K + u • diagonal (fun i => ((min (x i) z / x i : ℝ) : ℂ)))⁻¹
    HasDerivAt (fun z => (T z j j - R j j).re / u)
      (-(∑ i, if t < x i then Complex.normSq (T t i j) / x i else 0)) t := by
  let R := (K + u • (1 : Mat))⁻¹
  let T := fun z : ℝ => res K (cutoffEntries x z) u
  let f := fun z => (T z j j - R j j).re / u
  let m := fun i => en (T t j i)
  have hj := cutoff_pos hx ht
  have ha := pd_plus hk hj hu
  have hw := (res_pos hk hj hu).isHermitian
  have hd (z : ℝ) : f z - f t = ((T z j j).re - (T t j j).re) / u := by
    dsimp only [f]
    rw [Complex.sub_re,Complex.sub_re,← sub_div,sub_sub_sub_cancel_right]
  have hl (z : ℝ) (hz : 0 < z) :
      ∑ i, (cutoffEntries x t i - cutoffEntries x z i)*m i ≤ f z - f t := by
    have hh := inv_tangent ha (pd_plus hk (cutoff_pos hx hz) hu) j
    rw [add_sub_add_left_eq_sub, ← smul_sub,dg_sub, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.smul_apply,Complex.smul_re,smul_eq_mul,hentry ha.inv.isHermitian,mul_comm] at hh
    rw [hd,le_div_iff₀ hu]
    exact hh
  have hh (z : ℝ) (hz : 0 < z) : f z - f t ≤
      ∑ i, ((cutoffEntries x t i - cutoffEntries x z i) *
        (cutoffEntries x t i / cutoffEntries x z i)) * m i := by
    have hy := cutoff_pos hx hz
    have hg := dual_tangent hk ((dg_pd hy).smul hu) ha (pd_plus hk hy hu) rfl
    rw [add_sub_add_left_eq_sub, cutoff_dual_factors hy hu,
      Matrix.mul_smul, Matrix.smul_mul] at hg
    have hn := (Complex.nonneg_iff.mp
      ((nonneg_iff_posSemidef.mp (sub_nonneg.mpr hg)).diag_nonneg (i := j))).1
    simp only [Matrix.sub_apply,Complex.sub_re,sub_nonneg,Matrix.smul_apply,
      Complex.smul_re,smul_eq_mul] at hn
    rw [hentry ha.inv.isHermitian, mul_comm] at hn
    rw [hd,div_le_iff₀ hu]
    exact hn
  have hm (i : n) : highFactor x t i * m i =
      if t < x i then Complex.normSq (T t i j) / x i else 0 := by
    dsimp only [m]
    rw [en_symm hw j i]
    by_cases hi : t < x i <;> simp [highFactor,hi, en, T, div_eq_mul_inv, mul_comm]
  have h := squeeze_cutoff hx ht he f m hl hh
  simp_rw [hm] at h
  exact h

private def lowCoefficient (s t a b : ℝ) :=
  if t < a ∧ b ≤ t then t^(s-1) - b^s/a else 0

private def paired (s t a b : ℝ) := if t < a ∧ t < b then t^s/b else 0

private def rising (s t a : ℝ) := if t < a then t^(s-1) else 0

omit [Fintype n] [DecidableEq n] in
private lemma pair_split {s t : ℝ} (ht : 0 < t) {x : n → ℝ} (hx : ∀ i, 0 < x i)
    (i j : n) :
    rising s t (x i) * cutoffEntries x t j - (min (x j) t)^s * highFactor x t i =
    lowCoefficient s t (x i) (x j) + paired s t (x i) (x j) -
      paired s t (x j) (x i) := by
  have hi := hx i
  have hj := hx j
  by_cases ha : t < x i
  · by_cases hb : t < x j
    · simp only [rising,ha,ite_true,cutoffEntries,min_eq_right hb.le,highFactor,
        lowCoefficient,hb.not_ge, and_false,ite_false,paired,hb,and_true]
      rw [Real.rpow_sub_one ht.ne']
      field_simp
      ring
    · have hb' := le_of_not_gt hb
      simp [rising, ha,cutoffEntries, highFactor,lowCoefficient, hb',
        hb,paired,div_self hj.ne',div_eq_mul_inv]
  · simp [rising,ha,highFactor,lowCoefficient,paired]

private lemma min_power_deriv {a t : ℝ} (s : ℝ) (ht : 0 < t) (he : t ≠ a) :
    HasDerivAt (fun z => (min a z)^s) (s * rising s t a) t := by
  rcases lt_or_gt_of_ne he with h | h
  · rw [rising,ite_eq_left h]
    have hd : HasDerivAt (fun z : ℝ => z^s) (s*t^(s-1)) t := by
      simpa only [one_mul] using (hasDerivAt_id' t).rpow_const (p:=s) (.inl ht.ne')
    apply hd.congr_of_eventuallyEq
    filter_upwards [eventually_lt_nhds h] with z hz
    rw [min_eq_right hz.le]
  · rw [rising,ite_eq_right h.not_gt,mul_zero]
    apply (hasDerivAt_const t (a^s)).congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds h] with z hz
    rw [min_eq_left hz.le]

private def cutoffSum (K : Mat) (x : n → ℝ) (s t : ℝ) :=
  ∑ i, (min (x i) t)^s * level s K (cutoffEntries x t) i

private lemma cutoff_deriv_sum {K : Mat} (hk : K.PosDef) {x : n → ℝ} (hx : ∀ i, 0 < x i)
    {s t : ℝ} (hs : s ∈ Ioo 0 1) (ht : 0 < t) (he : ∀ i, t ≠ x i) :
    HasDerivAt (cutoffSum K x s)
      (∑ i, ∑ j, lowCoefficient s t (x i) (x j) * moment s K (cutoffEntries x t) i j) t := by
  let m := moment s K (cutoffEntries x t)
  let d := fun i => s*rising s t (x i)*level s K (cutoffEntries x t) i +
    (min (x i) t)^s * (-(∑ j, highFactor x t j * m i j))
  have hh : HasDerivAt (cutoffSum K x s) (∑ i, d i) t :=
    HasDerivAt.fun_sum (A:=fun i z => (min (x i) z)^s * level s K (cutoffEntries x z) i)
      (fun i _ => (min_power_deriv s ht (he i)).fun_mul (level_derivative hk hx hs ht he i))
  suffices h : (∑ i, d i) = ∑ i, ∑ j, lowCoefficient s t (x i) (x j) * m i j from h ▸ hh
  let r := fun i j => rising s t (x i) * cutoffEntries x t j * m i j
  let v := fun i j => (min (x i) t)^s * highFactor x t j * m i j
  let p := fun i j => paired s t (x i) (x j) * m i j
  have hm (i j : n) : m i j = m j i := moment_symm hk (cutoff_pos hx ht) s i j
  have hd (i : n) : d i = (∑ j, r i j) - ∑ j, v i j := by
    have h₀ : (∑ j, cutoffEntries x t j * m i j) =
        s * level s K (cutoffEntries x t) i := row_level hk (cutoff_pos hx ht) hs i
    dsimp only [d,r,v]
    simp_rw [mul_assoc (rising _ _ _), mul_assoc ((min _ _) ^ s), ← Finset.mul_sum]
    rw [h₀]
    ring
  have hc (i j : n) : r i j - v j i =
      lowCoefficient s t (x i) (x j) * m i j + p i j - p j i := by
    dsimp only [r,v,p]
    rw [hm j i, ← sub_mul, pair_split ht hx, sub_mul, add_mul]
  simp_rw [hd]
  rw [Finset.sum_sub_distrib,Finset.sum_comm (f:=v),← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib,hc,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f:=p),add_sub_cancel_right]

private lemma cut_mass {K : Mat} (hk : K.PosDef) {x : n → ℝ} (hx : ∀ i, 0 < x i)
    {s t : ℝ} (hs : s ∈ Ioo 0 1) (ht : 0 < t) :
    Mass (fun u : ℝ => u^(s-1) *
      rt (dg (fun i => (min (x i) t)^s) * res K (cutoffEntries x t) u))
      (cutoffSum K x s t) := by
  refine (Mass.sum fun i =>
    ((level_mass hk (cutoff_pos hx ht) hs i).1.mul ((min (x i) t)^s))).cong ?_ rfl
  intro u _
  rw [dg_rt, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

private lemma cut_rate_mass {K : Mat} (hk : K.PosDef) {x : n → ℝ} (hx : ∀ i, 0 < x i)
    {s t : ℝ} (hs : s ∈ Ioo 0 1) (ht : 0 < t) :
    Mass (fun u : ℝ => u^s * (∑ i, ∑ j,
      lowCoefficient s t (x i) (x j) * en (res K (cutoffEntries x t) u i j)))
      (∑ i, ∑ j, lowCoefficient s t (x i) (x j) * moment s K (cutoffEntries x t) i j) := by
  refine (Mass.sum fun i => Mass.sum fun j =>
    (moment_mass hk (cutoff_pos hx ht) hs i j).mul (lowCoefficient s t (x i) (x j))).cong ?_ rfl
  intro u _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- Equation (3.3) in the X-eigenbasis. Only a positive cutoff distinct
from every eigenvalue is required. The derivation uses two tangents to the
resolvent to justify the derivative without differentiating under an integral. -/
theorem cutoff_derivative {K : Mat} (hk : K.PosDef) {x : n → ℝ} (hx : ∀ i, 0 < x i)
    {s t : ℝ} (hs : 0 < s) (hs' : s < 1) (ht : 0 < t) (he : ∀ i, t ≠ x i) :
    let β := ∫ u in Ioi (0:ℝ), u^(s-1)/(u+1)
    let R := fun z u : ℝ =>
      (K + u • diagonal (fun i => ((min (x i) z / x i : ℝ) : ℂ)))⁻¹
    let f := fun z u : ℝ => u^(s-1) *
      ((diagonal (fun i => (((min (x i) z)^s : ℝ) : ℂ))) * R z u).trace.re
    let d := fun u : ℝ => u^s * (∑ i, ∑ j,
      (if t < x i ∧ x j ≤ t then t^(s-1) - (x j)^s/(x i) else 0) *
        Complex.normSq (R t u i j))
    0 < β ∧ IntegrableOn (f t) (Ioi 0) ∧ IntegrableOn d (Ioi 0) ∧
      HasDerivAt (fun z => β⁻¹ * (∫ u in Ioi (0:ℝ), f z u))
        (β⁻¹ * ∫ u in Ioi (0:ℝ), d u) t := by
  have h : s ∈ Ioo (0:ℝ) 1 := ⟨hs,hs'⟩
  have hh := cut_mass hk hx h ht
  have hd := cut_rate_mass hk hx h ht
  have hg := cutoff_deriv_sum hk hx h ht he
  let b := (∫ u in Ioi (0:ℝ), u^(s-1)/(u+1))⁻¹
  have hb : 0 < (∫ u in Ioi (0:ℝ), u^(s-1)/(u+1)) := by
    rw [(beta_eq h).2]
    exact beta_pos h
  refine ⟨hb,hh.1,hd.1,?_⟩
  have hp := (hg.const_mul b)
  rw [← hd.2] at hp
  apply hp.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds ht] with z hz
  exact congrArg (b * ·) (cut_mass hk hx h hz).2

/-- Each low--high summand in the cutoff derivative is nonnegative. -/
theorem cutoff_sign {t x y s : ℝ} (hs : 0 < s) (hy : 0 < y) (hyt : y ≤ t)
    (htx : t < x) (v : ℂ) :
    0 ≤ (t^(s-1) - y^s/x) * Complex.normSq v := by
  have ht := hy.trans_le hyt
  apply mul_nonneg _ (Complex.normSq_nonneg _)
  rw [sub_nonneg, Real.rpow_sub_one ht.ne']
  exact div_le_div₀ (Real.rpow_nonneg ht.le s) (Real.rpow_le_rpow hy.le hyt hs.le) ht htx.le


end TraceBridge
end
