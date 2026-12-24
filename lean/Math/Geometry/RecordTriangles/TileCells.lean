module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.PrimitiveWindow
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Unit tiles and their area

Half-open sides give each point a unique center, including points
exactly halfway between lattice coordinates.
-/

@[expose] public section
namespace LatticeTriangles.Primitive
open Real Set MeasureTheory
set_option autoImplicit false

def cell (z : ℤ × ℤ) : Set (ℝ × ℝ) :=
  Ico ((z.1:ℝ)-1/2) (z.1+1/2:ℝ) ×ˢ Ico ((z.2:ℝ)-1/2) (z.2+1/2:ℝ)

def tiles (s : Finset (ℤ × ℤ)) : Set (ℝ × ℝ) := ⋃ z ∈ s, cell z

theorem center {x : ℝ × ℝ} {z : ℤ × ℤ} :
    x ∈ cell z ↔ (⌊x.1+1/2⌋,⌊x.2+1/2⌋) = z := by
  rcases z with ⟨a,b⟩
  simp only [cell,mem_prod,mem_Ico,Prod.mk.injEq,Int.floor_eq_iff]
  constructor <;> rintro ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩ <;>
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem near_center {x : ℝ × ℝ} {z : ℤ × ℤ} (h : x ∈ cell z) :
    max |x.1 - (point z).1| |x.2 - (point z).2| ≤ 1/2 := by
  rcases h with ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩
  simp only [point,max_le_iff,abs_le]
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem cells_disjoint (s : Finset (ℤ × ℤ)) :
    (s:Set (ℤ × ℤ)).PairwiseDisjoint cell := by
  intro z _ w _ h
  exact disjoint_left.mpr fun _ hz hw => h ((center.mp hz).symm.trans (center.mp hw))

theorem cell_volume (z : ℤ × ℤ) : volume (cell z) = 1 := by
  unfold cell
  change (volume.prod volume) _ = _
  rw [Measure.prod_prod,volume_Ico,volume_Ico]
  ring_nf
  simp

theorem tiles_volume (s : Finset (ℤ × ℤ)) : volume (tiles s) = s.card := by
  rw [tiles, measure_biUnion_finset (cells_disjoint s)
    (fun _ _ => measurableSet_Ico.prod measurableSet_Ico)]
  simp [cell_volume]

theorem tiles_area (s : Finset (ℤ × ℤ)) : volume.real (tiles s) = s.card := by
  rw [measureReal_def,tiles_volume,ENNReal.toReal_natCast]

end LatticeTriangles.Primitive
