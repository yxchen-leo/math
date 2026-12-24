module

public import Mathlib

/-!
# Challenge for the paper

Independent statements for comparison. The placeholders specify proof obligations.
See NOTICE for the external statements and contributions.
-/

@[expose] public section
noncomputable section
namespace DyadicSeriesClaim

open Real Filter
open scoped Topology

/-- The sum of the dyadic products in MO 94143, at natural exponents. -/
def series (s : ℕ) : ℝ :=
  ∑' k : ℕ, ∏ j ∈ Finset.Icc 1 k, (1 - (1 - (2 : ℝ)⁻¹ ^ j)^s)

/-- Difference from the binary logarithm, used at positive indices. -/
def offset (s : ℕ) := series s - log s / log 2

end DyadicSeriesClaim

namespace MO94143.Dyadic
open Real

/-- The finite product with each defect replaced by its Poisson analogue. -/
def P (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => P x k * (1 - exp (-x / 2^(k+1)))

/-- Sum of the exponential products, including the empty product. -/
def B (x : ℝ) := ∑' k, P x k

/-- The discarded term at scale k in the doubling recurrence (2.1). -/
def loss (x : ℝ) (k : ℕ) := exp (-(2^k * x)) * B (2^k * x)

/-- The continuous offset on positive reals in (1.3), periodic under doubling. -/
def F (x : ℝ) := B x - (∑' k, loss x k) - log x / log 2

end MO94143.Dyadic

namespace DyadicSeriesClaim
open Real Filter
open MO94143.Dyadic (F B)
open scoped Topology

/-- Convergence and explicit lower bounds for every integer exponent, including negative values. -/
theorem all_integers (s : ℤ) :
    Summable (fun k : ℕ => ∏ j ∈ Finset.Icc 1 k, (1 - (1 - (2 : ℝ)⁻¹ ^ j)^s)) ∧
    (if 0 < s then log s / log 2 + 1/2 else 1 - 4^s.natAbs * sinh s.natAbs) ≤
      ∑' k : ℕ, ∏ j ∈ Finset.Icc 1 k, (1 - (1 - (2 : ℝ)⁻¹ ^ j)^s) := by
  sorry

/-- The best additive constant in the uniform logarithmic lower bound. -/
theorem best :
    IsGreatest {c : ℝ | ∀ s : ℕ, 1 ≤ s → log s / log 2 + c ≤ series s}
      (liminf offset atTop) := by
  sorry

/-- The strict margin of Theorem 1.1 for every positive exponent. -/
theorem improved (s : ℕ) (hs : 1 ≤ s) :
    log s / log 2 + liminf offset atTop + 1 / (10 * (s : ℝ)) < series s := by
  sorry

/-- Certified enclosures for both extrema and nonconvergence. -/
theorem fluctuation :
    ((62949466975834344088 : ℝ) / 10^20 < liminf offset atTop ∧
      liminf offset atTop < (62949466975834344089 : ℝ) / 10^20) ∧
    ((62951249321033706246 : ℝ) / 10^20 < limsup offset atTop ∧
      limsup offset atTop < (62951249321033706247 : ℝ) / 10^20) ∧
    ∀ c : ℝ, ¬ Tendsto offset atTop (𝓝 c) := by
  sorry

/-- Worked example in the question, also the whole catalogue statement. -/
theorem catalogueExample :
    (∀ k : ℕ, ∏ l ∈ Finset.Icc 1 k, (1 - (1 - (2 : ℝ)⁻¹ ^ l) ^ (1 : ℕ)) = ((2 : ℝ)⁻¹) ^ (k * (k + 1) / 2)) ∧
    Summable (fun k : ℕ => ∏ l ∈ Finset.Icc 1 k, (1 - (1 - (2 : ℝ)⁻¹ ^ l) ^ (1 : ℕ))) := by
  sorry

/-- The value of the series at the remaining nonnegative exponent. -/
theorem zero :
    (∑' k : ℕ, ∏ j ∈ Finset.Icc 1 k, (1 - (1 - (2 : ℝ)⁻¹ ^ j)^(0 : ℤ))) = 1 := by
  sorry

/-- The infimum over positive integers is the lower limiting value. -/
theorem infimum :
    sInf (offset '' Set.Ici 1) = liminf offset atTop := by
  sorry

/-- The exponential sum and its continuous offset along dyadic scales. -/
theorem profile (x : ℝ) (hx : 0 < x) :
    ContinuousAt F x ∧ F (2*x) = F x ∧
    Tendsto (fun n : ℕ => B (2^n*x) - n - log x/log 2) atTop (𝓝 (F x)) := by
  sorry

/-- Proposition 3.2, including the upper estimate with constant 26. -/
theorem comparison (s : ℕ) (hs : 1 ≤ s) :
    1 / (10 * (s : ℝ)) < offset s - F s ∧ offset s - F s ≤ 26 / s := by
  sorry

/-- The complete interval of limits of strictly increasing subsequences. -/
theorem limitPoints (c : ℝ) :
    (∃ u : ℕ → ℕ, StrictMono u ∧ Tendsto (fun k => offset (u k)) atTop (𝓝 c)) ↔
      c ∈ Set.Icc (liminf offset atTop) (limsup offset atTop) := by
  sorry

end DyadicSeriesClaim

open Real Filter Finset Topology MeasureTheory
namespace MO94143

def defect (s l : ℕ) : ℝ := (1 - (2 : ℝ)⁻¹ ^ l)^s

def term (s k : ℕ) : ℝ := ∏ l ∈ Icc 1 k, (1 - defect s l)

def series (s : ℕ) : ℝ := ∑' k, term s k

namespace Dyadic

def offset (s : ℕ) : ℝ := series s - log s / log 2

namespace Correction

variable {x y : ℝ} {s : ℕ}

def grid (x : ℝ) (j : ℤ) : ℝ := 2^j*x

def moment (p : ℕ) (y : ℝ) := y^p * exp (-y)

def grow (x : ℝ) (k : ℕ) : ℝ := 2^k*x

def shrink (x : ℝ) (k : ℕ) : ℝ := x / 2^(k+1)

def Q (x : ℝ) : ℝ := ∏' n : ℕ, (1-exp (-grow x n))

def excess (s : ℕ) (y : ℝ) := -(s:ℝ) * log (1-y/s)-y

def delta (s : ℕ) (y : ℝ) := exp (-y) - (1-y/s)^s

def basis (x : ℝ) := moment 2 x / 2 * Q (2*x) * B x

def G (x : ℝ) := ∑' j : ℤ, basis (grid x j)

def effect (s k : ℕ) := term s k * delta s (shrink s k) * B (shrink s k)

def scaledResidual (s : ℕ) : ℝ := s*(offset s-F s)

/- The product expression and the uniform correction. -/
theorem product_profile (hx : 0 < x) :
    F x = (∑' i : ℕ, Q (x/2^i)) - (∑' i : ℕ, (1-Q (2^(i+1)*x))) - log x/log 2 := by
  sorry

theorem grid_bound (hx : 0 < x) (p : ℕ) (hp : 1 ≤ p) :
    (∑' j : ℤ, (x*2^(-j))^p * exp (-(x*2^(-j)))) ≤
      2^p * (∫ t in Set.Ioi (0:ℝ), t^(p-1) * exp (-t)) ∧
    2^p * (∫ t in Set.Ioi (0:ℝ), t^(p-1) * exp (-t)) =
      2^p * ((p-1).factorial:ℝ) := by
  sorry

theorem logarithm_bounds (hs : 0 < s) (hy : 0 < y) (ht : y ≤ s/2) :
    y^2/(2*s) ≤ excess s y ∧ excess s y ≤ y^2/s ∧
    0 ≤ excess s y-y^2/(2*s) ∧ excess s y-y^2/(2*s) ≤ 2*y^3/(3*s^2) := by
  sorry

theorem delta_bounds (hs : 0 < s) (hy : 0 < y) (ht : y ≤ s/2) :
    0 < delta s y ∧ delta s y ≤ y^2*exp (-y)/s := by
  sorry

theorem replacement (hs : 0 < s) : series s - B s = ∑' k, effect s k := by
  sorry

theorem first_correction :
    (∀ x : ℝ, 0 < x → G x = 1/2 * ∑' j : ℤ, let y := x * 2^(-j)
      y^2 * exp (-y) * Q (2*y) * B y) ∧
    (∀ x : ℝ, 0 < x → ContinuousAt G x ∧ 0 < G x ∧ G (2*x) = G x) ∧
    (∀ s : ℕ, 0 < s → |offset s - F s - G s/s| ≤ 640/(s:ℝ)^2) := by
  sorry

theorem sharper_error (hs : 0 < s) :
    |offset s - F s - G s/s| ≤ 633/(s:ℝ)^2 := by
  sorry

theorem rounded_limit (hx : 0 < x) :
    Tendsto (fun k : ℕ => scaledResidual ⌊x*2^k⌋₊) atTop (𝓝 (G x)) := by
  sorry

theorem two_limits :
    Tendsto (fun n : ℕ => scaledResidual (2^n)) atTop (𝓝 (G 1)) ∧
    Tendsto (fun n : ℕ => scaledResidual (3*2^n)) atTop (𝓝 (G (3/2))) ∧
    G (3/2) < G 1 := by
  sorry

theorem no_scaled_limit (c : ℝ) : ¬ Tendsto scaledResidual atTop (𝓝 c) := by
  sorry

def row (s n : ℕ) : Prop := n/10^7 < scaledResidual s ∧ scaledResidual s < (n+1:ℝ)/10^7

theorem table_rows :
    row 8 11882053 ∧
    row 32 12244729 ∧
    row 512 12364782 ∧
    row 2048 12370889 ∧
    row 96 12324203 ∧
    row 384 12357630 := by
  sorry

def finiteCore (x : ℝ) (n : ℕ) := ∑ i ∈ range n, P (64*x) i

def H (x : ℝ) := finiteCore x 20 - 6 - log x/log 2

def coordinate (n : ℕ) : ℝ :=
  ↑(n*2^160/10^16:ℕ) / 2^160

theorem truncation_bounds :
    ∃ a b : ℝ, a < 1/10^24 ∧ b < 21000 ∧ ∀ x ∈ Set.Icc (1:ℝ) 2,
      |F x-H x| ≤ a ∧ |iteratedDeriv 4 H x| ≤ b := by
  sorry

theorem hermite_range (hx : x ∈ Set.Icc (1:ℝ) 2) :
    62949466975834344088/10^20 < F x ∧ F x < 62951249321033706247/10^20 := by
  sorry

theorem hermite_witnesses :
    let xm := coordinate 16393337362476138
    let xp := coordinate 11591839018252066
    xm ∈ Set.Icc (1:ℝ) 2 ∧ xp ∈ Set.Icc (1:ℝ) 2 ∧
      F xm < 62949466975834344089/10^20 ∧ 62951249321033706246/10^20 < F xp := by
  sorry

/- Counts at separate sites and counts from one multinomial sample. -/
open ProbabilityTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

def occupied (X : ℕ → Ω → ℕ) (k : ℕ) :=
  ⋂ j ∈ Icc 1 k, {w | X j w ≠ 0}

def firstEmpty (X : ℕ → Ω → ℕ) (w : Ω) :=
  ∑' k : ℕ, (occupied X k).indicator (1 : Ω → ℝ) w

def poissonRate (x : ℝ≥0) (j : ℕ) := x/2^j

def successProb (j : ℕ) : Set.Icc (0:ℝ) 1 :=
  ⟨(2:ℝ)⁻¹^j,by positivity,pow_le_one₀ (by norm_num) (by norm_num)⟩

def identifies (X : ℕ → Ω → ℕ) (μ : Measure Ω) :=
  ∀ᵐ w ∂μ, ∃ m : ℕ, 1 ≤ m ∧ X m w = 0 ∧ w ∈ occupied X (m-1) ∧ firstEmpty X w = m

theorem shared_sample {X : ℕ → Ω → ℕ} (hs : 1 ≤ s)
    (hl : ∀ j, 1 ≤ j → HasLaw (X j) (binomial s (successProb j)) μ)
    (hc : ∀ᵐ w ∂μ, X 1 w + X 2 w ≤ s) : ¬ IndepFun (X 1) (X 2) μ := by
  sorry

variable [IsProbabilityMeasure μ] {X : ℕ → Ω → ℕ}

theorem poisson_model (hX : ∀ j, Measurable (X j)) (h : iIndepFun X μ)
    {a : ℝ≥0} (hl : ∀ j, 1 ≤ j → HasLaw (X j) (poissonMeasure (poissonRate a j)) μ) :
    identifies X μ ∧ (∫ w, firstEmpty X w ∂μ) = B a ∧
      (∫ w, firstEmpty X w - 1 ∂μ) = B a - 1 := by
  sorry

theorem binomial_model (hs : 1 ≤ s) (hX : ∀ j, Measurable (X j)) (h : iIndepFun X μ)
    (hl : ∀ j, 1 ≤ j → HasLaw (X j) (binomial s (successProb j)) μ) :
    identifies X μ ∧ (∫ w, firstEmpty X w ∂μ) = series s := by
  sorry

end Correction
end Dyadic
end MO94143
end
