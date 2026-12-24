module

public import Math.Geometry.LobeTriangles.CoverTotals

/-! # The two column sums and the central count in Section 8.1 -/
@[expose] public section
noncomputable section
namespace Lobe.Dual.Survey.Inventory

def combine (p q : Option Counts) : Option Counts := do
  let x ← p
  let y ← q
  return x.plus y

def lowerHalf :=
  combine (combine (scan group000 beginCount) (scan group100 beginCount))
    (combine (scan group010 beginCount) (scan group110 beginCount))

def upperHalf :=
  combine (combine (scan group001 beginCount) (scan group101 beginCount))
    (combine (scan group011 beginCount) (scan group111 beginCount))

theorem first_column : lowerHalf = some ⟨138,3540,69⟩ := by
  rw [lowerHalf, count000, count100, count010, count110]
  rfl

theorem second_column : upperHalf = some ⟨5,73,0⟩ := by
  rw [upperHalf, count001, count101, count011, count111]
  rfl

theorem table_one : combine lowerHalf upperHalf = some ⟨143,3613,69⟩ := by
  rw [first_column, second_column]
  rfl

end Lobe.Dual.Survey.Inventory
end
