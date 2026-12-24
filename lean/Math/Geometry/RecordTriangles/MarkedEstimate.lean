module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.MarkedConversion
public import Math.Geometry.RecordTriangles.UniformCutoff
public import Math.Geometry.RecordTriangles.WeightMain

/-!
# From a single discrepancy estimate to the large-index comparison

The remaining estimate is stated on grid shapes. Once that estimate
is supplied for an admissible area function, the normalization, error
budget, replacement inequality and choice of a witness are theorems.
-/

@[expose] public section
namespace LatticeTriangles
open Weight
open OMA.S_oeis_a372916
open OMA.R_oeis_a372916_R1_H2_R1

set_option autoImplicit false

variable {A : ℕ → ℝ}

/-- The estimate for the marked count in the paper, with its
counting function expressed directly through the grid. -/
def MarkedEstimate (A : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    |(adjusted n:ℝ) - (n:ℝ)^2*mainWeight A zetaTwo n| ≤ discrepancy n

theorem grid_error (hM : MarkedEstimate A) (n : ℕ) (hn : 3 ≤ n) :
    |(2:ℝ)*triangleCount n - (n:ℝ)^2*mainWeight A zetaTwo n| ≤
      discrepancy n + 2*n*(1+Real.log (2*n)) := by
  obtain ⟨hc,hc'⟩ := conversion (show 0 < n by omega)
  obtain ⟨he,he'⟩ := abs_le.mp (hM n hn)
  rw [abs_le]
  constructor <;> linarith only [hc,hc',he,he']

/-- Recover the entire third input of the original reduction. -/
theorem uniform_of_marked (ha : Admissible A) (hM : MarkedEstimate A) : H3 := by
  refine ⟨mainWeight A zetaTwo,?_,?_⟩
  · intro n hn
    refine ⟨(lower ha (by omega)).le,?_⟩
    rw [← OMA.R_oeis_a372916_R1.grid_eq_ray]
    exact (grid_error hM n hn).trans
      (error_cutoff (by exact_mod_cast (show 1 ≤ n by omega))).1
  · intro b s v u k hb hs hv hk hu hd hc
    exact replacement ha.bounds zeta_bounds.1 hb hs hv hk hu hd hc

theorem main_gain (ha : Admissible A) (n : ℕ) (hn : 5000000 ≤ n) (hd : ¬ 6 ∣ n) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ 6 ∣ m ∧
      53*(n:ℝ)^2*W A (2*n) ≤ 50*(m:ℝ)^2*W A (2*m) :=
  gain ha (by omega) (arithmetic n hn hd)

theorem large_of_marked (ha : Admissible A) (hM : MarkedEstimate A)
    (n : ℕ) (hn : 5000000 ≤ n) (hd : ¬ 6 ∣ n) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ 6 ∣ m ∧ triangleCount n < triangleCount m :=
  (earlier_grid n).mp (asymptotic_strict (uniform_of_marked ha hM) arithmetic n hn hd)

theorem comparison_of_marked (ha : Admissible A) (hM : MarkedEstimate A)
    (hg : DirectionEstimate) (hs : PreciseSieve) : StrictComparison :=
  precise_strict hg hs (uniform_of_marked ha hM)

theorem records_of_marked (ha : Admissible A) (hM : MarkedEstimate A)
    (hg : DirectionEstimate) (hs : PreciseSieve) : RecordConjectures :=
  original_of_strict (comparison_of_marked ha hM hg hs)

end LatticeTriangles
