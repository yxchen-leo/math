module

public import Mathlib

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

/-!
The following definitions fix the integer series, the first correction,
the numerical quantities and the two count models in one interface.
The comparison file imports only Mathlib and supplies its own definitions.
-/
open Real Filter Finset Topology MeasureTheory
namespace MO94143

/-- The factor missing from the product at index l. -/
def defect (s l : ℕ) : ℝ := (1 - (2 : ℝ)⁻¹ ^ l)^s

def term (s k : ℕ) : ℝ := ∏ l ∈ Icc 1 k, (1 - defect s l)

def series (s : ℕ) : ℝ := ∑' k, term s k

namespace Dyadic

def offset (s : ℕ) : ℝ := series s - log s / log 2

namespace Correction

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

def row (s n : ℕ) : Prop := n/10^7 < scaledResidual s ∧ scaledResidual s < (n+1:ℝ)/10^7

def finiteCore (x : ℝ) (n : ℕ) := ∑ i ∈ range n, P (64*x) i

def H (x : ℝ) := finiteCore x 20 - 6 - log x/log 2

def coordinate (n : ℕ) : ℝ :=
  ↑(n*2^160/10^16:ℕ) / 2^160

open ProbabilityTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω]

def occupied (X : ℕ → Ω → ℕ) (k : ℕ) :=
  ⋂ j ∈ Icc 1 k, {w | X j w ≠ 0}

def firstEmpty (X : ℕ → Ω → ℕ) (w : Ω) :=
  ∑' k : ℕ, (occupied X k).indicator (1 : Ω → ℝ) w

def poissonRate (x : ℝ≥0) (j : ℕ) := x/2^j

def successProb (j : ℕ) : Set.Icc (0:ℝ) 1 :=
  ⟨(2:ℝ)⁻¹^j,by positivity,pow_le_one₀ (by norm_num) (by norm_num)⟩

def identifies (X : ℕ → Ω → ℕ) (μ : Measure Ω) :=
  ∀ᵐ w ∂μ, ∃ m : ℕ, 1 ≤ m ∧ X m w = 0 ∧ w ∈ occupied X (m-1) ∧ firstEmpty X w = m

end Correction
end Dyadic
end MO94143
end
