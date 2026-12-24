module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.IsoSharp
public import Math.Geometry.RecordTriangles.RecordResults

/-!
# A comparison using the exact isosceles correction

Only the count of oriented signatures enters the geometric hypothesis.
The original reduction remains available with all its original inputs.
-/

@[expose] public section
namespace LatticeTriangles
open OMA.S_oeis_a372916
open OMA.R_oeis_a372916_R1_H2_R1

set_option autoImplicit false

/-- The oriented estimates proved in DirectionEstimate. -/
def DirectionEstimate : Prop :=
  ∀ n : ℕ, 3 ≤ n → oriented n + H n ≤ U n + 1 ∧
    (clean (n / D n) → U n + 1 ≤ oriented n + H n)

def correction (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, normFactor p (n.factorization p)

/-- The arithmetic test with the exact correction at both indices. -/
def PreciseSieve : Prop :=
  ∀ n : ℕ, 106 ≤ n → n ≤ 5000000 → ¬ 6 ∣ n →
    ∃ m : ℕ, 3 ≤ m ∧ m < n ∧ 6 ∣ m ∧ clean (m / D m) ∧
      U n + correction n + H m < U m + correction m + H n

theorem corrected (hg : DirectionEstimate) (n : ℕ) (hn : 3 ≤ n) :
    2*triangleCount n + H n ≤ U n + correction n ∧
    (clean (n / D n) → 2*triangleCount n + H n = U n + correction n) := by
  have h : 2*triangleCount n + 1 = oriented n + correction n :=
    count_with_product (by omega)
  obtain ⟨h₁,h₂⟩ := hg n hn
  refine ⟨by omega,fun hc => ?_⟩
  have := h₂ hc
  omega

theorem correction_bounds (n : ℕ) (hn : 0 < n) :
    n.divisors.card ≤ correction n ∧ correction n ≤ (n^2).divisors.card := by
  unfold correction
  rw [← iso_product hn]
  exact ⟨divisor_lower hn,(iso_bound hn).1⟩

/-- The sharpened oriented estimate implies both inequalities of H1. -/
theorem original_geometry (hg : DirectionEstimate) : H1 := by
  intro n hn
  obtain ⟨hu,he⟩ := corrected hg n hn
  have hc : 1 ≤ correction n := by unfold correction; rw [← iso_product (show 0 < n by omega)]; omega
  have hb := (correction_bounds n (by omega)).2
  rw [← OMA.R_oeis_a372916_R1.grid_eq_ray]
  exact ⟨by omega, fun h => by specialize he h; omega⟩

/-- The old arithmetic test suffices for the new one. -/
theorem precise_of_old (hs : H2) : PreciseSieve := by
  intro n hn he hd
  obtain ⟨m,hm,hmn,hm6,hc,h⟩ := hs n hn he hd
  have := (correction_bounds n (by omega)).2
  exact ⟨m,hm,hmn,hm6,hc,by omega⟩

theorem precise_finite (hg : DirectionEstimate) (hs : PreciseSieve)
    (n : ℕ) (hn : 106 ≤ n) (he : n ≤ 5000000) (hd : ¬ 6 ∣ n) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ 6 ∣ m ∧ triangleCount n < triangleCount m := by
  obtain ⟨m,hm,hmn,hm6,hc,h⟩ := hs n hn he hd
  have := (corrected hg n (by omega)).1
  have eq := (corrected hg m hm).2 hc
  exact ⟨m,by omega,hmn,hm6,by omega⟩

theorem precise_strict (hg : DirectionEstimate) (hs : PreciseSieve) (hu : H3) :
    StrictComparison := by
  intro n hn hd
  rcases le_total n 5000000 with he|he
  · exact precise_finite hg hs n hn he hd
  · exact (earlier_grid n).mp (asymptotic_strict hu arithmetic n he hd)

theorem precise_records (hg : DirectionEstimate) (hs : PreciseSieve) (hu : H3) :
    RecordConjectures :=
  original_of_strict (precise_strict hg hs hu)

end LatticeTriangles
