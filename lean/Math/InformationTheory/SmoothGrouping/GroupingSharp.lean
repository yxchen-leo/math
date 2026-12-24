module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.InformationTheory.SmoothGrouping.GroupingBound
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section
/-!
Sharpness for the power inequality on every rectangular array of decreasing
nonnegative masses. Both the coefficient and the family are homogeneous.
-/
noncomputable section
open Finset Filter Topology
namespace EntropyGrouping

variable {B n : ℕ} {d k C : ℝ}

/-- Blocks of size B are indexed by i. The extra row at n is outside the sums.
The last occupied block may be completed with zeroes. -/
def Works (B : ℕ) (d C : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ p : ℕ → Fin B → ℝ, (∀ i j, 0 ≤ p i j) →
    (∀ i, Antitone (p i)) → (∀ i < n, ∀ j k, p (i+1) k ≤ p i j) →
    (∑ i ∈ range n, (∑ j, p i j) ^ (1/d)) ^ d ≤
      (∑ i ∈ range n, ∑ j, p i j) + C * (∑ i ∈ range n, ∑ j, p i j ^ (1/d)) ^ d

theorem works_upper (hB : 0 < B) (hd : 1 < d) :
    Works B d (constantOf d (factor B d)) :=
  fun _ hn p hp _ hs => grouped_bound hB hd hn p hp hs

/-- One heavy entry and a constant remainder. -/
private lemma atom (hB : 0 < B) (hd : 1 < d) (hC : Works B d C)
    (n : ℕ) {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) :
    (a + (n:ℝ) * ((B:ℝ) ^ (1/d) * x)) ^ d ≤
      ((a+x)^d - x^d + (B:ℝ)*x^d) + (n:ℝ)*((B:ℝ)*x^d) +
      C * (a + (B:ℝ)*x + (n:ℝ)*((B:ℝ)*x)) ^ d := by
  let j₀ : Fin B := ⟨0,hB⟩
  let u := fun (i : ℕ) (j : Fin B) => if i = 0 ∧ j = j₀ then a+x else x
  let p := fun i j => u i j ^ d
  have hd0 : 0 < d := by linarith
  have hu (i j) : 0 ≤ u i j := by unfold u; split <;> positivity
  have hp (i j) : 0 ≤ p i j := Real.rpow_nonneg (hu i j) d
  have hanti (i) : Antitone (p i) := by
    intro j l hj
    apply Real.rpow_le_rpow (hu i l) _ hd0.le
    by_cases hl : i = 0 ∧ l = j₀
    · have hj' : j = j₀ := Fin.ext (Nat.eq_zero_of_le_zero (hj.trans hl.2.le))
      simp [u,hl,hj']
    · rw [show u i l = x by simp [u,hl]]
      unfold u
      split <;> linarith
  have hs (i) (_ : i < n+1) (j l : Fin B) : p (i+1) l ≤ p i j := by
    apply Real.rpow_le_rpow (hu _ _) _ hd0.le
    simp only [u, Nat.succ_ne_zero, false_and, ite_false]
    split <;> linarith
  have hb := hC (n+1) (Nat.succ_pos _) p hp hanti hs
  have heq (i j) : p i j ^ (1/d) = u i j := by
    unfold p
    rw [one_div, Real.rpow_rpow_inv (hu i j) hd0.ne']
  have hp0 : (∑ j, p 0 j) = (a+x)^d - x^d + (B:ℝ)*x^d := by
    have h (j) : p 0 j = (if j = j₀ then (a+x)^d - x^d else 0) + x^d := by
      by_cases hj : j = j₀ <;> simp [p,u,hj]
    simp [h,sum_add_distrib]
  have hu0 : (∑ j, u 0 j) = a + (B:ℝ)*x := by
    have h (j) : u 0 j = (if j = j₀ then a else 0) + x := by
      by_cases hj : j = j₀ <;> simp [u,hj]
    simp [h,sum_add_distrib]
  have htail (i) : (∑ j, p (i+1) j) = (B:ℝ)*x^d := by simp [p,u]
  have hutail (i) : (∑ j, u (i+1) j) = (B:ℝ)*x := by simp [u]
  have hl : a ≤ (∑ j, p 0 j) ^ (1/d) := by
    have h := Real.rpow_le_rpow (hp 0 j₀)
      (single_le_sum (f := p 0) (fun j _ => hp 0 j) (mem_univ j₀))
      (show 0 ≤ 1/d by positivity)
    rw [heq] at h
    exact le_trans (by simp [u,hx]) h
  have hroot : ((B:ℝ)*x^d)^(1/d) = (B:ℝ)^(1/d) * x := by
    rw [Real.mul_rpow (by positivity) (by positivity), one_div,
      Real.rpow_rpow_inv hx hd0.ne']
  simp only [heq, sum_range_succ', htail, hutail, hroot, hu0, sum_const, card_range,
    nsmul_eq_mul] at hb
  rw [hp0] at hl hb
  rw [add_comm ((n:ℝ)*((B:ℝ)*x^d)), add_comm ((n:ℝ)*((B:ℝ)*x)),
    add_comm ((n:ℝ)*((B:ℝ)^(1/d)*x))] at hb
  exact (Real.rpow_le_rpow (by positivity) (add_le_add hl le_rfl) hd0.le).trans hb

/-- The power sum of a fixed total split into n equal parts tends to zero. -/
private lemma split_limit (hd : 1 < d) {w : ℝ} (hw : 0 ≤ w) :
    Tendsto (fun n : ℕ => (n:ℝ)*(w/n)^d) atTop (𝓝 0) := by
  have hz : Tendsto (fun n : ℕ => w/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h := (hz.rpow_const (p := d-1) (Or.inr (by linarith))).const_mul w
  rw [Real.zero_rpow (by linarith : d-1 ≠ 0), mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn
  have he : (w/(n:ℝ))^d = (w/(n:ℝ))^(d-1) * (w/(n:ℝ)) := by
    rw [← Real.rpow_add_one' (by positivity) (by linarith : d-1+1 ≠ 0), sub_add_cancel]
  rw [he]
  field_simp


theorem necessary (hB : 0 < B) (hd : 1 < d) (hC : Works B d C)
    {a L : ℝ} (ha : 0 ≤ a) (hL : 0 ≤ L) :
    (a + factor B d * L)^d ≤ a^d + C * (a+L)^d := by
  let w := L/(B:ℝ)
  have hw : 0 ≤ w := by unfold w; positivity
  have hb : 0 < (B:ℝ) := by exact_mod_cast hB
  have hd0 : 0 < d := by linarith
  have h0 : Tendsto (fun n : ℕ => w/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h1 := h0.rpow_const (p := d) (Or.inr hd0.le)
  have h2 := (h0.const_add a).rpow_const (p := d) (Or.inr hd0.le)
  have h3 := (((h0.const_mul (B:ℝ)).const_add a).add_const L).rpow_const
    (p := d) (Or.inr hd0.le)
  have ht := (((h2.sub h1).add (h1.const_mul (B:ℝ))).add
    ((split_limit hd hw).const_mul (B:ℝ))).add (h3.const_mul C)
  simp only [add_zero, Real.zero_rpow hd0.ne', mul_zero, sub_zero] at ht
  apply ge_of_tendsto ht
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn
  have hh := atom hB hd hC n ha (show 0 ≤ w/n by positivity)
  have hnw : (n:ℝ)*(w/n) = w := mul_div_cancel₀ w hn0.ne'
  have heq : ((B:ℝ) ^ (1/d))*w = factor B d * L := by
    unfold factor w
    field_simp
  have heq' : (B:ℝ)*w = L := mul_div_cancel₀ L hb.ne'
  rw [mul_left_comm (n:ℝ) ((B:ℝ)^(1/d)), hnw, heq,
      mul_left_comm (n:ℝ) (B:ℝ), mul_left_comm (n:ℝ) (B:ℝ) (w/n), hnw, heq'] at hh
  exact hh

/-- Equality in the limiting two-coordinate Hölder bound. -/
private lemma force_constant (hd : 1 < d) (hk : 0 < k) (hk' : k ≤ 1)
    (h : ∀ a L : ℝ, 0 ≤ a → 0 ≤ L → (a+k*L)^d ≤ a^d+C*(a+L)^d) :
    constantOf d k ≤ C := by
  let e := Real.conjExponent d
  have he : 0 < e := (Real.HolderConjugate.conjExponent hd).right_pos
  have hd0 : 0 < d := by linarith
  have ha : 0 ≤ 1-k := sub_nonneg.mpr hk'
  let t := (1-k)^((d-1)⁻¹)
  have ht : 0 ≤ t := Real.rpow_nonneg ha _
  have ht1 : t < 1 := Real.rpow_lt_one ha (by linarith) (by apply inv_pos.mpr;linarith)
  have htd : t^d = (1-k)^e := by
    unfold t e Real.conjExponent
    rw [← Real.rpow_mul ha, inv_mul_eq_div]
  have hprod : (1-k)*t = t^d := by
    have hr : t^(d-1) = 1-k := Real.rpow_inv_rpow ha (by linarith)
    rw [← hr, ← Real.rpow_add_one' ht (by linarith : d-1+1 ≠ 0), sub_add_cancel]
  let w := 1-(1-k)^e
  have hw : 0 < w := sub_pos.mpr (Real.rpow_lt_one ha (by linarith) he)
  let L := (1-t)/k
  have hL : 0 ≤ L := div_nonneg (sub_nonneg.mpr ht1.le) hk.le
  have hsum : t+k*L = 1 := by unfold L; rw [mul_div_cancel₀ _ hk.ne'];ring
  have hmass : t+L=w/k := by
    unfold L w
    rw [← htd, ← hprod]
    field_simp
    ring
  have hh := h t L ht hL
  rw [hsum, Real.one_rpow, htd, hmass] at hh
  have hi : w ≤ C * (w/k)^d := by unfold w;linarith only [hh]
  let u := w ^ (1/e)
  have hu : 0 < u := Real.rpow_pos_of_pos hw _
  have heq : (k/u)^d * (w/k)^d = w := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    have eq : k/u * (w/k) = w^(1/d) := by
      rw [show k/u * (w/k) = w/u by field_simp]
      unfold u
      have hfrac : 1 - 1/e = 1/d := by
        unfold e Real.conjExponent
        have : d-1 ≠ 0 := by linarith
        field_simp
        ring
      calc
        w / w^(1/e) = w^(1:ℝ) / w^(1/e) := by rw [Real.rpow_one]
        _ = w^(1/d) := by rw [← Real.rpow_sub hw, hfrac]
    rw [eq, one_div, Real.rpow_inv_rpow hw.le hd0.ne']
  exact le_of_mul_le_mul_right (heq.le.trans hi) (by positivity)

theorem least_coefficient (hB : 0 < B) (hd : 1 < d) :
    IsLeast {c : ℝ | Works B d c} (constantOf d (factor B d)) := by
  refine ⟨works_upper hB hd, ?_⟩
  intro c h
  obtain ⟨hk,hk'⟩ := factor_bounds hB hd
  exact force_constant hd hk hk' (fun _ _ ha hL => necessary hB hd h ha hL)


theorem works_iff (hB : 0 < B) (hd : 1 < d) :
    Works B d C ↔ constantOf d (factor B d) ≤ C := by
  refine ⟨fun h => (least_coefficient hB hd).2 h, ?_⟩
  intro hc n hn p hp ho hs
  have h := works_upper hB hd n hn p hp ho hs
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hc
    (Real.rpow_nonneg (sum_nonneg fun i _ =>
      sum_nonneg fun j _ => Real.rpow_nonneg (hp i j) _) _)))

/-- Exact parameter criterion for the homogeneous power form of (86).
Here d = 1 + ρ and h = (d - 1) / d. -/
theorem criterion (hB : 0 < B) (hd : 1 < d) :
    Works B d ((2/(B:ℝ))^(d-1)) ↔
      1 ≤ (B:ℝ)^(-((d-1)/d)) + (2:ℝ)^(-((d-1)/d)) := by
  rw [works_iff hB hd]
  let k := factor B d
  let e := Real.conjExponent d
  let w := 1-(1-k)^e
  have hb : 0 < (B:ℝ) := by exact_mod_cast hB
  have hd0 : 0 < d := by linarith
  have hd1 : 0 < d-1 := by linarith
  have he : 0 < e := (Real.HolderConjugate.conjExponent hd).right_pos
  have heq : 1/e = (d-1)/d := by
    unfold e Real.conjExponent
    rw [one_div, inv_div]
  have hk : 0 < k := (factor_bounds hB hd).1
  have hk' : 0 ≤ 1-k := sub_nonneg.mpr (factor_bounds hB hd).2
  have hw : 0 < w := sub_pos.mpr (Real.rpow_lt_one hk' (by linarith) he)
  have hform : k = (B:ℝ)^(-((d-1)/d)) := by
    unfold k factor
    rw [show -((d-1)/d) = 1/d - 1 by field_simp; ring,Real.rpow_sub hb,Real.rpow_one]
  have hkpow : k^e = 1/(B:ℝ) := by
    rw [hform, ← heq, ← Real.rpow_mul hb.le, neg_mul, one_div_mul_cancel he.ne',
      Real.rpow_neg hb.le,Real.rpow_one,one_div]
  have hr : (2/(B:ℝ))^(d-1) = ((2/(B:ℝ))^(1/e))^d := by
    rw [← Real.rpow_mul (by positivity), heq,div_mul_cancel₀ _ hd0.ne']
  have ht : (2:ℝ)^(-((d-1)/d)) = (1/(2:ℝ))^(1/e) := by
    rw [heq,Real.rpow_neg (by norm_num),Real.div_rpow (by norm_num) (by norm_num),
      Real.one_rpow,one_div]
  rw [← hform,ht,hr]
  change (k/w^(1/e))^d ≤ ((2/(B:ℝ))^(1/e))^d ↔ _
  rw [Real.rpow_le_rpow_iff (by positivity) (by positivity) hd0,
    div_le_iff₀ (by positivity), ← Real.mul_rpow (by positivity) hw.le,
    ← Real.rpow_le_rpow_iff hk.le (by positivity) he, hkpow,
    one_div e, Real.rpow_inv_rpow (by positivity) he.ne']
  have half : 1/(B:ℝ) ≤ (2/(B:ℝ))*w ↔ (1-k)^e ≤ 1/2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hb]
    unfold w
    constructor <;> intro h <;> linarith
  rw [half, ← Real.rpow_le_rpow_iff (Real.rpow_nonneg hk' e) (by norm_num)
    (inv_pos.mpr he), Real.rpow_rpow_inv hk' he.ne']
  constructor <;> intro h <;> linarith

end EntropyGrouping
