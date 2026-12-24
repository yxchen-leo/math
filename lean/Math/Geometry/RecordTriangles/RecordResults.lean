module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.DivResult
public import Math.Geometry.RecordTriangles.RangeBridge
public import Math.Geometry.RecordTriangles.RayTable
public import Math.Geometry.RecordTriangles.LongEdge
public import Math.Geometry.RecordTriangles.DirectionGram

@[expose] public section
namespace LatticeTriangles

open OMA.S_oeis_a372916
open OMA.R_oeis_a372916_R1_H2_R1

/-- The earlier ray reduction's finite table, now proved entirely locally. -/
theorem finite_table : OMA.R_oeis_a372916_R1.H1 := by
  intro n _ hn
  exact A372916Box.initial_table n hn

/-- The general arithmetic step has no geometric hypotheses. -/
theorem arithmetic : H4 := LatticeDivisors.replacement

theorem earlier_grid (n : ℕ) : Earlier n ↔
    ∃ m : ℕ, 0 < m ∧ m < n ∧ 6 ∣ m ∧ triangleCount n < triangleCount m := by
  simp only [Earlier, OMA.R_oeis_a372916_R1.grid_eq_ray]

theorem strict_transfer (h : StrictComparison) : OMA.R_oeis_a372916_R1.H2 :=
  weaken fun n hn hd => (earlier_grid n).mpr (h n hn hd)

theorem original_of_strict (h : StrictComparison) : RecordConjectures :=
  OMA.R_oeis_a372916_R1.from_comparison (strict_transfer h)

open scoped Classical

theorem indexed_of_strict (h : StrictComparison) :
    Nat.nth IsRecord 4 = 5 ∧
    (∀ j, (Nat.nth IsRecord j).Coprime 6 ↔ j = 4) ∧
    (∀ j, 32 ≤ j → 6 ∣ Nat.nth IsRecord j) :=
  indexed_iff.mp (original_of_strict h)

theorem strict_conditional (h₁ : H1) (h₂ : H2) (h₃ : H3) : StrictComparison :=
  fun n hn hd => (earlier_grid n).mp (strict h₁ h₂ h₃ arithmetic n hn hd)

/-- The three hypotheses are proved separately in RecordTheorem. -/
theorem comparison (h₁ : H1) (h₂ : H2) (h₃ : H3) :
    OMA.R_oeis_a372916_R1.H2 :=
  strict_transfer (strict_conditional h₁ h₂ h₃)

theorem conditional (h₁ : H1) (h₂ : H2) (h₃ : H3) :
    OMA.S_oeis_a372916.RecordConjectures :=
  original_of_strict (strict_conditional h₁ h₂ h₃)

theorem conditional_indexed (h₁ : H1) (h₂ : H2) (h₃ : H3) :
    Nat.nth IsRecord 4 = 5 ∧
    (∀ j, (Nat.nth IsRecord j).Coprime 6 ↔ j = 4) ∧
    (∀ j, 32 ≤ j → 6 ∣ Nat.nth IsRecord j) :=
  indexed_of_strict (strict_conditional h₁ h₂ h₃)

end LatticeTriangles
