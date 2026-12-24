module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Analysis.DyadicSeries.Development
public import Math.Analysis.DyadicSeries.DyPoints
public import Math.Analysis.DyadicSeries.DyDependence
public import Math.Analysis.DyadicSeries.DyComparison

/-!
# Solution for the paper

Complete proofs of the statements compared with the separate challenge.
See NOTICE for the external statements and contributions.
-/

@[expose] public section
noncomputable section

namespace DyadicSeriesClaim
open Real Filter
open MO94143.Dyadic (F B)
open scoped Topology

/-- Convergence and explicit lower bounds for every integer exponent, including negative values. -/
theorem all_integers (s : ℤ) :
    Summable (fun k : ℕ => ∏ j ∈ Finset.Icc 1 k, (1 - (1 - (2 : ℝ)⁻¹ ^ j)^s)) ∧
    (if 0 < s then log s / log 2 + 1/2 else 1 - 4^s.natAbs * sinh s.natAbs) ≤
      ∑' k : ℕ, ∏ j ∈ Finset.Icc 1 k, (1 - (1 - (2 : ℝ)⁻¹ ^ j)^s) := by
  exact MO94143.all_integers s

/-- The best additive constant in the uniform logarithmic lower bound. -/
theorem best :
    IsGreatest {c : ℝ | ∀ s : ℕ, 1 ≤ s → log s / log 2 + c ≤ series s}
      (liminf offset atTop) := by
  obtain ⟨x, _, hx, hbest, _⟩ := MO94143.Dyadic.best_constant
  change IsGreatest {c : ℝ | ∀ s : ℕ, 1 ≤ s → log s / log 2 + c ≤ MO94143.series s}
    (liminf MO94143.Dyadic.offset atTop)
  rw [MO94143.Dyadic.liminf_formula.unique hx]
  exact hbest

/-- The strict margin of Theorem 1.1 for every positive exponent. -/
theorem improved (s : ℕ) (hs : 1 ≤ s) :
    log s / log 2 + liminf offset atTop + 1 / (10 * (s : ℝ)) < series s := by
  exact (MO94143.Dyadic.uniform_bound_iff _).mpr
    (fun x hx => MO94143.Dyadic.liminf_formula.2 ⟨x, hx, rfl⟩) s hs

/-- Certified enclosures for both extrema and nonconvergence. -/
theorem fluctuation :
    ((62949466975834344088 : ℝ) / 10^20 < liminf offset atTop ∧
      liminf offset atTop < (62949466975834344089 : ℝ) / 10^20) ∧
    ((62951249321033706246 : ℝ) / 10^20 < limsup offset atTop ∧
      limsup offset atTop < (62951249321033706247 : ℝ) / 10^20) ∧
    ∀ c : ℝ, ¬ Tendsto offset atTop (𝓝 c) := by
  exact ⟨MO94143.Dyadic.Bounds.liminf_digits, MO94143.Dyadic.Bounds.limsup_digits,
    MO94143.Dyadic.no_limit⟩

/-- Worked example in the question, also the whole catalogue statement. -/
theorem catalogueExample :
    (∀ k : ℕ, ∏ l ∈ Finset.Icc 1 k, (1 - (1 - (2 : ℝ)⁻¹ ^ l) ^ (1 : ℕ)) = ((2 : ℝ)⁻¹) ^ (k * (k + 1) / 2)) ∧
    Summable (fun k : ℕ => ∏ l ∈ Finset.Icc 1 k, (1 - (1 - (2 : ℝ)⁻¹ ^ l) ^ (1 : ℕ))) :=
  MO94143.Dyadic.unit_example

/-- The value of the series at the remaining nonnegative exponent. -/
theorem zero :
    (∑' k : ℕ, ∏ j ∈ Finset.Icc 1 k, (1 - (1 - (2 : ℝ)⁻¹ ^ j)^(0 : ℤ))) = 1 :=
  MO94143.zero_exponent.2

/-- The infimum over positive integers is the lower limiting value. -/
theorem infimum :
    sInf (offset '' Set.Ici 1) = liminf offset atTop :=
  MO94143.Dyadic.infimum_formula

/-- The exponential sum and its continuous offset along dyadic scales. -/
theorem profile (x : ℝ) (hx : 0 < x) :
    ContinuousAt F x ∧ F (2*x) = F x ∧
    Tendsto (fun n : ℕ => B (2^n*x) - n - log x/log 2) atTop (𝓝 (F x)) :=
  ⟨MO94143.Dyadic.F_continuousAt hx, MO94143.Dyadic.periodic hx,
    MO94143.Dyadic.doubling_limit hx⟩

/-- Proposition 3.2, including the upper estimate with constant 26. -/
theorem comparison (s : ℕ) (hs : 1 ≤ s) :
    1 / (10 * (s : ℝ)) < offset s - F s ∧ offset s - F s ≤ 26 / s :=
  MO94143.Dyadic.profile_gap hs

/-- The complete interval of limits of strictly increasing subsequences. -/
theorem limitPoints (c : ℝ) :
    (∃ u : ℕ → ℕ, StrictMono u ∧ Tendsto (fun k => offset (u k)) atTop (𝓝 c)) ↔
      c ∈ Set.Icc (liminf offset atTop) (limsup offset atTop) :=
  MO94143.Dyadic.cluster_interval c

end DyadicSeriesClaim
end
