module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Analysis.SkewHilbert.Sampling

-- Adapted and reorganized for Lean 4.35.0. See NOTICE for attribution.

@[expose] public section

/-!
# The constant in Montgomery's conjecture

The upstream statement is existential. This supplement gives both the
equivalence with explicit constant and a real-valued limit. It uses the two
edge estimates already proved in the core modules and specializes its closing argument
(adapted there from dzako's reduction, PR 275806, under Apache 2.0).
-/

noncomputable section
namespace HilbertEdge
open OMA.S_oeis_a076823 Filter Asymptotics
open scoped Topology

theorem ratio_one :
    Tendsto (fun R : ℕ => (Real.pi - normT R) /
      (2 / Real.pi * Real.log R / R)) atTop (𝓝 1) := by
  have ray : H1 := step1
  have four : H2 := step2
  have bound : H3 := step3
  have trial : H4 := step4
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hp : 0 < ε/2 := by positivity
  filter_upwards [bound _ hp,trial _ hp,eventually_gt_atTop 1] with R b t hr
  obtain ⟨x,hx,est⟩ := t
  let z := (2 / Real.pi * Real.log (R : ℝ) / R)
  have hz : 0 < z := by
    have := Real.log_pos (show 1 < (R:ℝ) by exact_mod_cast hr)
    unfold z
    positivity
  have nn : 0 ≤ normT R := norm_nonneg _
  have aux := b x
  rw [hx,one_pow,mul_one] at aux
  have high : normT R ≤ Real.pi - (1-ε/2) * z := by
    apply (ray R _ ((abs_nonneg _).trans aux)).mpr
    intro v
    rw [four]
    exact b v
  have low : Real.pi - (1+ε/2) * z ≤ normT R := by
    have le := (ray R _ nn).mp le_rfl x
    rw [hx,one_pow,mul_one,four] at le
    exact est.trans ((le_abs_self _).trans le)
  change dist ((Real.pi - normT R) / z) 1 < ε
  rw [Real.dist_eq,abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt,lt_div_iff₀ hz]
    nlinarith
  · rw [sub_lt_iff_lt_add,div_lt_iff₀ hz]
    nlinarith

theorem exact_equivalence :
    (fun R : ℕ => Real.pi - normT R) ~[atTop]
      (fun R : ℕ => 2 / Real.pi * Real.log R / R) :=
  isEquivalent_of_tendsto_one ratio_one

theorem leading_constant :
    Tendsto (fun R : ℕ => (R:ℝ) * (Real.pi - normT R) / Real.log R)
      atTop (𝓝 (2 / Real.pi)) := by
  have ht := (tendsto_const_nhds (x := (2 / Real.pi : ℝ))).mul ratio_one
  rw [mul_one] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (1:ℕ)] with R hR
  have hr : 1 < (R:ℝ) := by exact_mod_cast hR
  have hp : 0 < (R:ℝ) := zero_lt_one.trans hr
  have hl := Real.log_pos hr
  field_simp

end HilbertEdge
end
