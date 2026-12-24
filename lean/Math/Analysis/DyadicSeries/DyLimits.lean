module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Analysis.DyadicSeries.DyValues

/-!
# Limits of the scaled residual

The centering is F at the current integer. For fixed integer
multiples of powers of two the centering is constant by periodicity.
The two particular limits are separated by the certified intervals.
-/

@[expose] public section
noncomputable section
open Real Filter Finset Topology MeasureTheory
namespace MO94143.Dyadic.Correction

variable {x y : ℝ} {s k : ℕ}

theorem slope_bound (hs : 0 < s) :
    |scaledResidual s - G s| ≤ 633/(s:ℝ) := by
  have hp : 0 < (s:ℝ) := Nat.cast_pos.mpr hs
  rw [le_div_iff₀ hp,← abs_of_pos hp,← abs_mul,abs_of_pos hp]
  have e : (scaledResidual s-G s)*(s:ℝ) =
      (s:ℝ)^2*(offset s-F s)-s*G s := by unfold scaledResidual;ring
  rw [e]
  exact scaled_error hs

theorem slope_limit {f : ℕ → ℕ} {v : ℝ} (hf : Tendsto f atTop atTop)
    (hg : Tendsto (fun n => G (f n)) atTop (𝓝 v)) :
    Tendsto (fun n => scaledResidual (f n)) atTop (𝓝 v) := by
  have hz : Tendsto (fun n => (633:ℝ)/f n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hf)
  have hl := hg.sub hz
  have hu := hg.add hz
  rw [sub_zero] at hl
  rw [add_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [hf.eventually (eventually_gt_atTop 0)] with n hn
    linarith only [(abs_le.mp (slope_bound hn)).1]
  · filter_upwards [hf.eventually (eventually_gt_atTop 0)] with n hn
    linarith only [(abs_le.mp (slope_bound hn)).2]

theorem rounded_limit (hx : 0 < x) :
    Tendsto (fun k : ℕ => scaledResidual ⌊x*2^k⌋₊) atTop (𝓝 (G x)) := by
  have ht := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  have hf : Tendsto (fun k : ℕ => ⌊x*2^k⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (Tendsto.const_mul_atTop hx ht)
  have hm : Tendsto (fun k : ℕ => (⌊x*2^k⌋₊:ℝ)/2^k) atTop (𝓝 x) :=
    (tendsto_nat_floor_mul_div_atTop hx.le).comp ht
  apply slope_limit hf
  apply ((G_continuous hx).tendsto.comp hm).congr'
  filter_upwards with n
  change G ((⌊x*2^n⌋₊:ℝ)/2^n) = _
  rw [← G_doubling _ n,mul_div_cancel₀ _ (by positivity)]

theorem power_limit {t : ℕ} (ht : 0 < t) :
    Tendsto (fun n : ℕ => scaledResidual (t*2^n)) atTop (𝓝 (G t)) := by
  have e (n : ℕ) : ⌊(t:ℝ)*2^n⌋₊ = t*2^n := by
    rw [show (t:ℝ)*2^n = ((t*2^n:ℕ):ℝ) by push_cast;rfl,Nat.floor_natCast]
  simpa only [e] using rounded_limit (Nat.cast_pos.mpr ht : 0 < (t:ℝ))

theorem two_limits :
    Tendsto (fun n : ℕ => scaledResidual (2^n)) atTop (𝓝 (G 1)) ∧
    Tendsto (fun n : ℕ => scaledResidual (3*2^n)) atTop (𝓝 (G (3/2))) ∧
    G (3/2) < G 1 := by
  refine ⟨by simpa using power_limit (t := 1) (by decide),?_,G_separated⟩
  have h := power_limit (t := 3) (by decide)
  have he : G (3:ℕ) = G (3/2) := by
    rw [← G_periodic (3/2),show (2:ℝ)*(3/2) = (3:ℕ) by norm_num]
  rwa [he] at h

theorem no_scaled_limit (c : ℝ) : ¬ Tendsto scaledResidual atTop (𝓝 c) := by
  intro h
  have ht := tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2)
  have hv : Tendsto (fun i : ℕ => 3*2^i) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left _ (by decide : 0 < 3)) ht
  have e₁ := tendsto_nhds_unique (h.comp ht) two_limits.1
  have e₂ := tendsto_nhds_unique (h.comp hv) two_limits.2.1
  exact G_separated.ne (e₂.symm.trans e₁)

end MO94143.Dyadic.Correction
