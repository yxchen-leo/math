module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.LinearAlgebra.TraceTilting.Weighted
public import Math.LinearAlgebra.TraceTilting.LogGap

/-!
# Identities for positive matrix pencils

The powers are real functional-calculus powers. All integrals over the
positive ray include an integrability statement.
-/

@[expose] public section
noncomputable section

open Matrix MeasureTheory Set TraceStrong
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace TraceBridge

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ

private def spectralColumn (U : unitaryGroup n ℂ) (i : n) : Mat :=
  (U : Mat) * dg (fun j => if i = j then 1 else 0) * (U : Mat)ᴴ

private lemma spectral_sum {A : Mat} {U : unitaryGroup n ℂ} {x : n → ℝ}
    (h : rot U A = dg x) :
    (∑ i : n, x i • spectralColumn U i) = A := by
  have ha (i : n) : x i • spectralColumn U i =
      (U : Mat) * (x i • dg (fun j => if i = j then 1 else 0)) * (U : Mat)ᴴ := by
    rw [Matrix.mul_smul, Matrix.smul_mul, spectralColumn]
  simp_rw [ha, ← Matrix.sum_mul, ← Matrix.mul_sum]
  have he : (∑ i, x i • dg (fun j => if i = j then 1 else 0)) = dg x := by
    ext j k
    by_cases hjk : j = k
    · subst k
      rw [Matrix.sum_apply, Finset.sum_eq_single j]
      · simp [dg, Complex.real_smul]
      · intro i _ hij
        simp [dg, hij]
      · simp
    · simp [Matrix.sum_apply, dg, hjk]
  rw [he, ← h, unrot]

private lemma spectral_mass {F : ℝ → Mat} {A : Mat} {U : unitaryGroup n ℂ}
    {f : n → ℝ → ℝ} {c : n → ℝ}
    (h : ∀ u : ℝ, 0 < u → rot U (F u) = dg (fun i => f i u))
    (ha : rot U A = dg c) (hf : ∀ i, Mass (f i) (c i)) :
    IntegrableOn F (Ioi 0) ∧ (∫ u in Ioi (0:ℝ), F u) = A := by
  let g : n → ℝ → Mat := fun i t => f i t • spectralColumn U i
  have e : F =ᵐ[volume.restrict (Ioi 0)] fun u => ∑ i, g i u := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with u hu
    exact (spectral_sum (h u hu)).symm
  have hh (i : n) (_ : i ∈ Finset.univ) : IntegrableOn (g i) (Ioi 0) :=
    (hf i).1.smul_const _
  refine ⟨(integrable_finsetSum _ hh).congr e.symm, ?_⟩
  rw [integral_congr_ae e, integral_finsetSum _ hh, ← spectral_sum ha]
  apply Finset.sum_congr rfl
  intro i _
  simp only [g, integral_smul_const, (hf i).2]

/-- Equation (3.1) as two Bochner integrals, including the case of an empty index set. -/
theorem spectral_resolvents {P : Mat} (hp : P.PosDef)
    {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    let β := ∫ t in Ioi (0:ℝ), t^(s-1)/(t+1)
    let f := fun t : ℝ => t^(s-1) • (P + t • (1 : Mat))⁻¹
    let g := fun t : ℝ => t^s • ((P + t • (1 : Mat))⁻¹)^2
    0 < β ∧ IntegrableOn f (Ioi 0) ∧ IntegrableOn g (Ioi 0) ∧
    β⁻¹ • (∫ t in Ioi (0:ℝ), f t) = P^(s-1) ∧
    β⁻¹ • (∫ t in Ioi (0:ℝ), g t) = s • P^(s-1) := by
  have h : s ∈ Ioo (0:ℝ) 1 := ⟨hs,hs'⟩
  obtain ⟨U, x, hU, _⟩ := resolve hp.isHermitian
  have hx := pd_values hp hU
  have hr (t : ℝ) (ht : 0 < t) :
      rot U (P + t • (1 : Mat))⁻¹ = dg (fun i => (x i + t)⁻¹) := by
    rw [rot_inv U (hp.add_posSemidef (PosSemidef.one.smul ht.le)),
      rot_add, rot_smul, rot_one, hU, ← dg_const, dg_add, inv_dg (fun i => add_pos (hx i) ht)]
  have hf : IntegrableOn (fun t : ℝ => t^(s-1) • (P + t • (1 : Mat))⁻¹) (Ioi 0) ∧
      (∫ t in Ioi (0:ℝ), t^(s-1) • (P + t • (1 : Mat))⁻¹) = betaC s • P^(s-1) := by
    refine spectral_mass (U := U) ?_ ?_ (fun i => Mass.inv h (hx i))
    · intro t ht
      rw [rot_smul, hr t ht, dg_smul]
    · rw [rot_smul, rot_pow hp.posSemidef hU, dg_smul]
      exact congrArg dg (funext fun i => mul_comm _ _)
  have hg : IntegrableOn (fun t : ℝ => t^s • ((P + t • (1 : Mat))⁻¹)^2) (Ioi 0) ∧
      (∫ t in Ioi (0:ℝ), t^s • ((P + t • (1 : Mat))⁻¹)^2) =
        betaC s • (s • P^(s-1)) := by
    refine spectral_mass (U := U) ?_ ?_ (fun i => Mass.inv_sq h (hx i))
    · intro t ht
      rw [rot_smul, sq, rot_mul, hr t ht, dg_mul, dg_smul]
      simp_rw [sq]
    · rw [rot_smul, rot_smul, rot_pow hp.posSemidef hU, dg_smul, dg_smul]
      congr 1
      funext i
      ring
  dsimp only
  rw [(beta_eq h).2, hf.2, hg.2, inv_smul_smul₀ (beta_pos h).ne',
    inv_smul_smul₀ (beta_pos h).ne']
  exact ⟨beta_pos h, hf.1, hg.1, rfl, rfl⟩

private lemma inverse_tangent {A B : Mat} (ha : A.PosDef) (hb : B.PosDef) :
    A⁻¹ * (A-B) * A⁻¹ ≤ B⁻¹ - A⁻¹ := by
  have he : (A⁻¹-B⁻¹)ᴴ * B * (A⁻¹-B⁻¹) = B⁻¹ - A⁻¹ - A⁻¹ * (A-B) * A⁻¹ := by
    rw [conjTranspose_sub,ha.inv.isHermitian.eq,hb.inv.isHermitian.eq,sub_mul,pd_left hb,
      sub_mul,mul_sub,one_mul,mul_assoc _ B B⁻¹,pd_right hb,mul_one,mul_sub,pd_left ha,
      sub_mul,one_mul]
    abel
  have hh := hb.posSemidef.conjTranspose_mul_mul_same (A⁻¹-B⁻¹)
  rw [he] at hh
  exact sub_nonneg.mp (nonneg_iff_posSemidef.mpr hh)

/-- Equation (3.4). One can use any positive semidefinite E, in particular the
diagonal cutoff with entries min(xᵢ,t)/xᵢ. -/
theorem cutoff_order {K E : Mat} (hk : K.PosDef) (he : E.PosSemidef)
    {u : ℝ} (hu : 0 < u) :
    let R := (K + u • (1 : Mat))⁻¹
    let T := (K + u • E)⁻¹
    let L := 1 - E
    R * L * R ≤ u⁻¹ • (T - R) ∧ u⁻¹ • (T - R) ≤ T * L * T := by
  have ha := hk.add_posSemidef (PosSemidef.one.smul hu.le)
  have hb := hk.add_posSemidef (he.smul hu.le)
  have hg := inverse_tangent ha hb
  have hh := inverse_tangent hb ha
  have hd : (K + u • (1 : Mat)) - (K + u • E) = u • ((1 : Mat) - E) := by
    rw [smul_sub, add_sub_add_left_eq_sub]
  rw [hd, Matrix.mul_smul, Matrix.smul_mul] at hg
  rw [← neg_sub (K + u • (1 : Mat)) _, hd, Matrix.mul_neg, neg_mul,
    Matrix.mul_smul, Matrix.smul_mul, ← neg_sub _ (K + u • (1 : Mat))⁻¹,
    neg_le_neg_iff] at hh
  have h₁ := smul_le_smul_of_nonneg_left hg (inv_pos.mpr hu).le
  have h₂ := smul_le_smul_of_nonneg_left hh (inv_pos.mpr hu).le
  rw [inv_smul_smul₀ hu.ne'] at h₁ h₂
  exact ⟨h₁,h₂⟩

private lemma mean_strict {a b : ℝ} (hb : 0 < b) (hlt : b < a) :
    ld a b < 1 / Real.sqrt (a*b) := by
  have ha : 0 < a := hb.trans hlt
  have h := TraceGap.log_gap hb hlt (le_refl a)
  rw [ld, ite_eq_right hlt.ne']
  exact sub_pos.mp ((show 0 ≤ (a-b)^2 / (24*a^3) by positivity).trans_lt h)

/-- Equation (4.3), including equal endpoints and strictness off the diagonal. -/
theorem reciprocal_means {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let f := fun t : ℝ => 1 / ((a+t)*(b+t))
    let g := fun t : ℝ => 1 / (t*a+(1-t)*b)
    let m := if a = b then 1 / a else (Real.log a - Real.log b) / (a-b)
    IntegrableOn f (Ioi 0) ∧ IntegrableOn g (Ioc 0 1) ∧
    (∫ t in Ioi (0:ℝ), f t) = m ∧ (∫ t in Ioc (0:ℝ) 1, g t) = m ∧
    m ≤ 1 / Real.sqrt (a*b) ∧ (m = 1 / Real.sqrt (a*b) ↔ a = b) := by
  have hf : Mass (fun t : ℝ => 1 / ((a+t)*(b+t))) (ld a b) := by
    refine (Mass.log_mean ha hb).cong ?_ rfl
    intro t _
    rw [one_div, mul_inv]
  have hg := Avg.reciprocal ha hb
  dsimp only
  simp only [one_div]
  refine ⟨by simpa only [one_div] using hf.1, hg.1, by simpa only [one_div, ld] using hf.2,
    hg.2, ?_⟩
  change ld a b ≤ _ ∧ (ld a b = _ ↔ a = b)
  rcases lt_trichotomy b a with h | h | h
  · have hg' := mean_strict hb h
    rw [one_div] at hg'
    exact ⟨hg'.le, iff_of_false hg'.ne h.ne'⟩
  · subst b
    simp [ld, Real.sqrt_mul_self ha.le]
  · have hg' := mean_strict ha h
    rw [ld_swap, mul_comm b a, one_div] at hg'
    exact ⟨hg'.le, iff_of_false hg'.ne h.ne⟩

/-- Equation (4.2) with its spectral expansion. The basis is arbitrary among
unitary diagonalizations of the shifted matrix. -/
theorem trace_kernel {X Y : Mat} (hx : X.PosDef) (hy : Y.PosSemidef)
    (s : ℝ) {r : ℝ} (hr : 0 ≤ r) {U : unitaryGroup n ℂ} {a : n → ℝ}
    (hU : (U : Mat)ᴴ * (X + r • Y) * (U : Mat) = diagonal (fun i => (a i : ℂ))) :
    let W := X^(1+s/2)
    let f := fun t : ℝ =>
      let R := (X + r • Y + t • (1 : Mat))⁻¹
      (W * R * W * R).trace.re
    (∀ i, 0 < a i) ∧ IntegrableOn f (Ioi 0) ∧
      (∫ t in Ioi (0:ℝ), f t) =
        ∑ i, ∑ j, Complex.normSq (((U : Mat)ᴴ * W * (U : Mat)) i j) *
          (if a i = a j then (a i)⁻¹ else (Real.log (a i) - Real.log (a j))/(a i - a j)) := by
  have hp := hx.add_posSemidef (hy.smul hr)
  change rot U (X + r • Y) = dg a at hU
  have hw := (pow_ps X (1+s/2)).isHermitian
  exact ⟨pd_values hp hU, log_spectral hp hw hU⟩

private lemma root_shift {S : Mat} (hs : S.PosDef) :
    let C := S^((1:ℝ)/2)
    C.PosDef ∧ C*C = S ∧ C⁻¹ = S^(-(1:ℝ)/2) := by
  let C := S^((1:ℝ)/2)
  let D := S^(-(1:ℝ)/2)
  have h0 := nonneg_iff_posSemidef.mpr hs.posSemidef
  have hd : C * D = 1 := by
    dsimp only [C,D]
    rw [← CFC.rpow_add hs.isUnit, show (1:ℝ)/2 + -1/2 = 0 by norm_num, CFC.rpow_zero S h0]
  have hc : C.PosDef := (pow_ps S _).posDef_iff_isUnit.mpr
    ⟨⟨C,D,hd,mul_eq_one_comm.mp hd⟩, rfl⟩
  exact ⟨hc, by rw [← CFC.rpow_add hs.isUnit, add_halves, CFC.rpow_one S h0],
    Matrix.inv_eq_right_inv hd⟩

/-- Equation (4.4), together with the commutator correction from (4.5). -/
theorem logarithmic_step {X Y : Mat} (hx : X.PosDef) (hy : Y.PosSemidef)
    (s : ℝ) {M : ℝ} (_hm : 0 < M) (hM : ‖X+Y‖ ≤ M) :
    let W := X^(1+s/2)
    let D := (X+Y)^(-(1:ℝ)/2)
    let A := W*Y-Y*W
    let f := fun t : ℝ =>
      let R := (X + Y + t • (1 : Mat))⁻¹
      (W * R * W * R).trace.re
    IntegrableOn f (Ioi 0) ∧
    (∫ t in Ioi (0:ℝ), f t) ≤ (W*D*W*D).trace.re ∧
    (W*D*W*D).trace.re ≤ (X^(1+s)*D*X*D).trace.re ∧
    (Aᴴ*A).trace.re / (24*M^3) ≤
      (W*D*W*D).trace.re - (∫ t in Ioi (0:ℝ), f t) := by
  let S := X+Y
  let W := X^(1+s/2)
  let C := S^((1:ℝ)/2)
  have hp : S.PosDef := hx.add_posSemidef hy
  obtain ⟨hc,he,hi⟩ := root_shift hp
  have hw : W.IsHermitian := (pow_ps X _).isHermitian
  have hcc : C*C = S := he
  have hpd : (C*C).PosDef := by rw [hcc]; exact hp
  have hle : ‖C*C‖ ≤ M := by rw [hcc]; exact hM
  have hh (k : ℕ) := matrix_gap hc hpd hw hle k
  have h₀ := hh 0
  have h₁ := hh 1
  rw [hcc, hi] at h₀ h₁
  have hxy : W*S-S*W = W*Y-Y*W := by
    rw [show S = X+Y from rfl, mul_add, add_mul, show W*X = X*W from power_self hx.posSemidef _]
    abel
  rw [remSum, Finset.sum_range_zero, add_zero] at h₀
  rw [remSum, Finset.sum_range_one, coeff_zero, show adR W S (0+1) = W*Y-Y*W from hxy,
    one_div, inv_mul_eq_div] at h₁
  refine ⟨(log_mass hp hw).1, h₀, exchange_power hx (pow_ps S _).isHermitian s, ?_⟩
  exact le_sub_iff_add_le'.mpr h₁

/-- Strictness in (4.5) comes from the next positive commutator term.
Only the sum S must be positive definite. -/
theorem strict_remainder {S W : Mat} (hp : S.PosDef) (hw : W.IsHermitian)
    {M : ℝ} (hm : 0 < M) (hM : ‖S‖ ≤ M) (hn : W*S ≠ S*W) :
    let D := S^(-(1:ℝ)/2)
    let A := W*S - S*W
    let f := fun u : ℝ =>
      let R := (S + u • (1 : Mat))⁻¹
      (W*R*W*R).trace.re
    (Aᴴ*A).trace.re / (24*M^3) < (W*D*W*D).trace.re - ∫ u in Ioi (0:ℝ), f u := by
  let C := S^((1:ℝ)/2)
  obtain ⟨hc,he,hi⟩ := root_shift hp
  have hcc : C*C = S := he
  have hpd : (C*C).PosDef := by rw [hcc]; exact hp
  have hle : ‖C*C‖ ≤ M := by rw [hcc]; exact hM
  have hh := matrix_gap hc hpd hw hle 2
  have hz : 0 < hsSq (adR W S 2) :=
    lt_of_le_of_ne (hs_nn _) fun heq => hn (ad_zero_comm hp.isHermitian ((hs_zero _).mp heq.symm))
  have ht := mul_pos (coeff_pos hm 1) hz
  rw [hcc, hi, remSum, Finset.sum_range_succ, Finset.sum_range_one, coeff_zero,
    one_div, inv_mul_eq_div] at hh
  have hlt : hsSq (adR W S 1) / (24*M^3) <
      hsSq (adR W S 1) / (24*M^3) + coeff M 1 * hsSq (adR W S 2) :=
    lt_add_of_pos_right _ ht
  exact hlt.trans_le (le_sub_iff_add_le'.mpr hh)


end TraceBridge
end
