module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.ShortComparisons
public import Math.Geometry.RecordTriangles.SieveBlock00
public import Math.Geometry.RecordTriangles.SieveBlock01
public import Math.Geometry.RecordTriangles.SieveBlock02
public import Math.Geometry.RecordTriangles.SieveBlock03
public import Math.Geometry.RecordTriangles.SieveBlock04
public import Math.Geometry.RecordTriangles.SieveBlock05
public import Math.Geometry.RecordTriangles.SieveBlock06
public import Math.Geometry.RecordTriangles.SieveBlock07
public import Math.Geometry.RecordTriangles.SieveBlock08
public import Math.Geometry.RecordTriangles.SieveBlock09

/-!
# Record indices of lattice triangles

All inputs of the two reductions are discharged in this project.
The finite comparison uses kernel-checked intervals and two direct
comparisons. The large comparison uses the Gaussian area estimate.
-/

@[expose] public section
namespace LatticeTriangles
open OMA.S_oeis_a372916 OMA.R_oeis_a372916_R1_H2_R1
set_option autoImplicit false

namespace Sieve

theorem all_intervals : Covers 96 5000000 :=
  block00
    |>.trans block01
    |>.trans block02
    |>.trans block03
    |>.trans block04
    |>.trans block05
    |>.trans block06
    |>.trans block07
    |>.trans block08
    |>.trans block09
end Sieve

theorem area_estimate : ∃ A : ℕ → ℝ, Weight.Admissible A ∧ MarkedEstimate A := by
  exact ⟨Squares.splitArea,Squares.splitArea_admissible,Marks.marked_estimate⟩

theorem geometry : H1 := by
  exact original_geometry Marks.direction_estimate

theorem finite_sieve : H2 := by
  exact Sieve.finish Sieve.all_intervals

theorem precise_sieve : PreciseSieve := by
  exact precise_of_old finite_sieve

theorem uniform_estimate : H3 := by
  exact uniform_of_marked Squares.splitArea_admissible Marks.marked_estimate

theorem strict_comparison : StrictComparison := by
  exact precise_strict Marks.direction_estimate precise_sieve uniform_estimate

theorem record_conjectures : RecordConjectures := by
  exact original_of_strict strict_comparison

theorem record_tail : ∀ i, 106 ≤ i → IsRecord i → 6 ∣ i := by
  exact OMA.R_oeis_a372916_R1.tail_iff.mp record_conjectures

open scoped Classical

theorem indexed_records :
    Nat.nth IsRecord 4 = 5 ∧
    (∀ j, (Nat.nth IsRecord j).Coprime 6 ↔ j = 4) ∧
    (∀ j, 32 ≤ j → 6 ∣ Nat.nth IsRecord j) := by
  exact indexed_iff.mp record_conjectures

end LatticeTriangles
end
