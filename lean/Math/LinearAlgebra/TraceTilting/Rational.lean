module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.LinearAlgebra.TraceTilting.FiniteChecks

/-!
# The finite data in native rational matrix notation

The input bounds and admissibility tests are given without any enumeration code.
-/

@[expose] public section
noncomputable section

open Matrix

namespace TraceBridge

/-- Section 5. The rational resolvent comparison for all admissible choices
of the six entries and all three shifts. -/
theorem rational_resolvent (i j h a c b u v : ℤ)
    (ha : 0 ≤ i ∧ i ≤ 4 ∧ 0 ≤ j ∧ j ≤ 4 ∧ -2 ≤ h ∧ h ≤ 2)
    (hp : h*h ≤ i*j) (hq : h*h ≤ (4-i)*(4-j))
    (hc : 0 ≤ a ∧ a ≤ 3 ∧ 0 ≤ c ∧ c ≤ 3 ∧ -3 ≤ b ∧ b ≤ 3)
    (hd : b*b ≤ a*c)
    (ht : (u,v) = (1,7) ∨ (u,v) = (1,1) ∨ (u,v) = (11,2)) :
    let A : Matrix (Fin 2) (Fin 2) ℚ := (1/4:ℚ) • !![(i:ℚ), h; h, j]
    let C : Matrix (Fin 2) (Fin 2) ℚ := !![(a:ℚ), b; b, c]
    let B := 1 - A
    let X := C * A * C
    let Y := C * B * C
    let t := (u:ℚ) / v
    let L := (X^2 * (t • (1 : Matrix (Fin 2) (Fin 2) ℚ) + X)⁻¹ * B).trace
    let R := (X * Y * (t • (1 : Matrix (Fin 2) (Fin 2) ℚ) + Y)⁻¹).trace
    0 ≤ L ∧ L ≤ R ∧ (L = R ↔ X * Y = 0) := by
  have hA := (TraceTable.admissible_a i j h).mpr ⟨ha,hp,hq⟩
  have hC := (TraceTable.admissible_c a c b).mpr ⟨hc,hd⟩
  have hT : (u,v) ∈ TraceTable.shifts := by
    simpa only [TraceTable.shifts,List.mem_cons,List.not_mem_nil,or_false] using ht
  exact TraceTable.finite_resolvent _ _ hA hC u v hT


end TraceBridge
end
