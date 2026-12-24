module

public import Math.InformationTheory.SmoothGrouping.CapFit
public import Math.InformationTheory.SmoothGrouping.CapGap

/-!
# Near-maximizers and the lower coefficients

Convergence of the leading two coordinates follows from the stability
theorem. The remaining limits use the finite block estimates and do not
require a rate in that stability theorem.
-/

@[expose] public section
noncomputable section
open Finset Filter Topology
namespace EntropyGrouping.FiniteCap

variable {B n N : ℕ} {s d a x y : ℝ}


variable {u : ℕ → ℕ → Fin B → ℝ}

theorem profile_limits (hB : 1 < B) (hd : 1 < d)
    (hu : ∀ N, Ordered (N+2) (u N) ∧ (∑ i ∈ range (N+2), ∑ j, u N i j) = 1)
    (he : Tendsto (fun i => score d (i+2) (u i)) atTop (𝓝 (limitValue B d))) :
    let hb := Nat.zero_lt_of_lt hB
    Tendsto (fun i => lead hb (u i)) atTop (𝓝 (peak B d)) ∧
    Tendsto (fun i => second hb (u i)) atTop (𝓝 0) ∧
    Tendsto (fun i => tailMass (i+2) (u i)) atTop (𝓝 (1-peak B d)) ∧
    Tendsto (fun i => multiplier hb d (i+2) (u i)) atTop (𝓝 (slope B d)) := by
  intro hb
  let a := peak B d
  let k := factor B d
  let L (i) := ∑ j, u i 0 j
  let A (i) := blockNorm d (u i 0)
  let R (i) := grouped d (i+2) (u i)
  obtain ⟨h1,h2⟩ := (extremizing_iff hb hd id u (fun i => (hu i).1) (fun i => (hu i).2)).mp he
  have hx : Tendsto (fun i => lead hb (u i)) atTop (𝓝 a) := h1
  have hs (i) := stats_mem hb hd (hu i).1 (hu i).2
  have l (i) : lead hb (u i) ≤ A i := entry_le_norm hd ((hu i).1.1 0) _
  have m (i) : A i ≤ L i := norm_sum_le hd ((hu i).1.1 0)
  have r (i) : L i ≤ lead hb (u i) + B * second hb (u i) := (hs i).1.1.1.1.1.1.1.2
  have hL : Tendsto L atTop (𝓝 a) := by
    have hp := hx.add (h2.const_mul (B:ℝ))
    rw [mul_zero,add_zero] at hp
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hx hp (fun i => (l i).trans (m i)) r
  have hA : Tendsto A atTop (𝓝 a) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hx hL l m
  have hR : Tendsto R atTop (𝓝 (top B d)) := by
    have hlow := hA.add (((tendsto_const_nhds (x := (1:ℝ))).sub hL).const_mul k)
    have heq : a+k*(1-a) = top B d := by
      change a+k*(1-a) = k+(1-k)*a
      ring
    rw [heq] at hlow
    have hup := (hA.const_mul (1-k)).const_add k
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hup
      (fun i => (hs i).1.2) (fun i => (hs i).1.1.2)
  have hc : Tendsto (fun i => spill hb d (u i)) atTop (𝓝 0) := by
    have ha := (peak_range hB hd).1
    have hh := (power_zero (sub_pos.mpr hd) h2).div
      (hx.rpow_const (Or.inl ha.ne')) (Real.rpow_pos_of_pos ha (d-1)).ne'
    rw [zero_div] at hh
    exact hh
  have ht := (tendsto_const_nhds (x := (1:ℝ))).sub hL
  have heff : Tendsto (fun i => effectiveCost hb d (u i)) atTop (𝓝 (cost B d)) := by
    have hh := ((((tendsto_const_nhds (x := (1:ℝ))).sub hc).const_mul k).mul_const
      ((B:ℝ)-1)).sub_const (endGain B d)
    rw [sub_zero,mul_one] at hh
    exact hh
  refine ⟨hx,h2,ht.congr' ?_,?_⟩
  · exact Eventually.of_forall fun i => (tail_mass_eq (hu i).2).symm
  · exact ((hR.rpow_const (Or.inr (sub_nonneg.mpr hd.le))).const_mul d).mul heff

/-- For a sequence of maximizing sources, both deficit coefficients have
the claimed limits. The two error regimes use different tail estimates. -/
theorem lower_coefficients (hB : 1 < B) (hd : 1 < d) (hs : 0 < s) (hs1 : s ≤ 1) :
    ∃ L T : ℕ → ℝ, Tendsto L atTop (𝓝 (slope B d)) ∧
      Tendsto T atTop (𝓝 (1-peak B d)) ∧
      ∀ᶠ i in atTop, L i * scale B d s i + T i * scale B d s i ^ (d-1) ≤
        limitValue B d - optimum B d s i := by
  let hb := Nat.zero_lt_of_lt hB
  obtain ⟨u,hu,he⟩ := maximizing_profiles hb hd hs hs1
  have hh : Tendsto (fun i => score d (i+2) (u i)) atTop (𝓝 (limitValue B d)) :=
    (optimum_limit hB hd hs hs1).congr' ((eventually_gt_atTop 0).mono
      fun i hi => (he i hi).2.symm)
  obtain ⟨hl,hy,ht,hc⟩ := profile_limits hB hd hu hh
  let a := peak B d
  let b := 1-a
  let T (i) := tailMass (i+2) (u i)
  let X (i) := lead hb (u i)
  let Y (i) := second hb (u i)
  let C (i) := multiplier hb d (i+2) (u i)
  let f (i) := if s = 1 then T i/b else X i/a
  let t (i) := if s = 1 then T i else T i - Y i
  have ha := (peak_range hB hd).1
  have hb' := sub_pos.mpr (peak_range hB hd).2
  have hf : Tendsto f atTop (𝓝 1) := by
    by_cases h : s = 1
    · have hl' := ht.div_const b
      rw [div_self hb'.ne'] at hl'
      simpa only [f,ite_eq_left h] using hl'
    · have hl' := hl.div_const a
      rw [div_self ha.ne'] at hl'
      simpa only [f,ite_eq_right h] using hl'
  have hT : Tendsto t atTop (𝓝 b) := by
    by_cases h : s = 1
    · simpa only [t,ite_eq_left h] using ht
    · simpa only [t,ite_eq_right h,sub_zero] using ht.sub hy
  refine ⟨fun i => C i * f i, fun i => t i * f i^(d-1),?_,?_,?_⟩
  · simpa only [mul_one] using hc.mul hf
  · simpa only [Real.one_rpow,mul_one] using hT.mul (hf.rpow_const
      (Or.inr (sub_nonneg.mpr hd.le)))
  filter_upwards [eventually_gt_atTop 0,hf.eventually_const_lt zero_lt_one,
    hl.eventually_const_lt ha,ht.eventually_const_lt hb',
    hc.eventually_const_lt (slope_pos hB hd)] with i hi hfi hli hti hci
  obtain ⟨hfe,hscore⟩ := he i hi
  have h := lower_loss hb hd (hu i).1 (hu i).2 hli
  rw [hscore] at h
  have raw : f i * scale B d s i ≤ last hb (u i) ∧
      t i * (f i * scale B d s i)^(d-1) ≤ tailEnergy d (i+2) (u i) := by
    by_cases h1 : s = 1
    · have eq : f i * scale B d s i = T i / i := by
        simp only [f,scale,ite_eq_left h1]
        change T i/b * (b/i) = T i/i
        have hn : 0 < (i:ℝ) := by exact_mod_cast hi
        have hb0 : 0 < b := hb'
        field_simp
      rw [eq,show t i = T i from ite_eq_left h1]
      exact finite_zero hb hd hi hfe
    · have eq : f i * scale B d s i = X i * ((1-s)/(s*i))^(1/d) := by
        simp only [f,scale,ite_eq_right h1]
        rw [← mul_assoc,div_mul_cancel₀ _ ha.ne']
      rw [eq,show t i = T i - Y i from ite_eq_right h1]
      exact finite_positive hB hd hi hs hs1 hfe hti
  rw [Real.mul_rpow hfi.le (scale_pos hB hd hs hs1 hi).le] at raw
  rw [mul_assoc,mul_assoc (t i)]
  exact (add_le_add (mul_le_mul_of_nonneg_left raw.1 hci.le) raw.2).trans h

end EntropyGrouping.FiniteCap
