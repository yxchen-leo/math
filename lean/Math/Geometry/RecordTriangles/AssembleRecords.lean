module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.GridToRay
public import Math.Geometry.RecordTriangles.RayTable
public import Math.Geometry.RecordTriangles.Sequence

@[expose] public section
/-!
The ray statements are adapted from para1lel's reduction, Apache-2.0.
We use the verified list of records to give a direct proof via the rank.
See NOTICE. Source: https://github.com/lefttosolve2/open-math-agents/pull/297652
-/
namespace OMA.R_oeis_a372916_R1

open OMA.S_oeis_a372916

open A372916Box (rayCount table)

theorem grid_records (i : ℕ) (hi : i ≤ 105) :
    IsRecord i ↔ i ∈ A372916Box.recordList := by
  rw [← A372916Box.initial_records i hi]
  simp only [IsRecord, grid_eq_ray, A372916Box.StrictRecord]

open scoped Classical

theorem grid_rank (i : ℕ) (hi : i ≤ 106) :
    priorRecordCount i = ((Finset.range i).filter (· ∈ A372916Box.recordList)).card := by
  apply congrArg Finset.card
  exact Finset.filter_congr fun n hn => grid_records n
    (Nat.le_of_lt_succ (lt_of_lt_of_le (Finset.mem_range.mp hn) hi))

theorem grid_nth (i j : ℕ) (hi : i ≤ 105) (hm : i ∈ A372916Box.recordList)
    (hr : ((Finset.range i).filter (· ∈ A372916Box.recordList)).card = j) :
    Nat.nth IsRecord j = i :=
  (congrArg (Nat.nth IsRecord) ((grid_rank i (Nat.le_succ_of_le hi)).trans hr).symm).trans
    (LatticeTriangles.nth_inverse ((grid_records i hi).mpr hm))

theorem fifth : Nat.nth IsRecord 4 = 5 :=
  grid_nth _ _ (by decide) (by decide) (by decide)

theorem thirty_second : Nat.nth IsRecord 31 = 105 :=
  grid_nth _ _ (by decide) (by decide) (by decide +kernel)

theorem past_prefix {j : ℕ} : 32 ≤ j ↔ 106 ≤ Nat.nth IsRecord j :=
  (LatticeTriangles.nth_strictMono.lt_iff_lt (a := 31) (b := j)).symm.trans
    (Iff.of_eq (congrArg (· < Nat.nth IsRecord j) thirty_second))

/-- Check the exceptional coprimality assertion on the finite list. -/
private theorem early_coprime : ∀ i ∈ A372916Box.recordList, Nat.Coprime i 6 ↔ i = 5 := by
  decide +kernel

/-- Once the first 32 records are known, the two conjectures together
are equivalent to one divisibility condition on the tail. -/
theorem tail_iff : RecordConjectures ↔ ∀ i, 106 ≤ i → IsRecord i → 6 ∣ i := by
  rw [LatticeTriangles.indexed_iff]
  refine ⟨fun h i hi hr => ?_, fun tail =>
    ⟨fifth, ?_, fun j hj => tail _ (past_prefix.mp hj) (LatticeTriangles.nth_record j)⟩⟩
  · exact LatticeTriangles.nth_inverse hr ▸ h.2.2 (priorRecordCount i)
      (past_prefix.mpr ((LatticeTriangles.nth_inverse hr).symm ▸ hi))
  intro j
  rcases le_or_gt (Nat.nth IsRecord j) 105 with hj | hj
  · rw [early_coprime _ ((grid_records _ hj).mp (LatticeTriangles.nth_record j)),
      ← fifth, LatticeTriangles.nth_strictMono.injective.eq_iff]
  exact iff_of_false (fun hc => (LatticeTriangles.coprime_six _ |>.mp hc).1
    (dvd_trans (by decide : 2 ∣ 6) (tail _ hj (LatticeTriangles.nth_record j))))
    (ne_of_gt (lt_of_lt_of_le (by decide : 4 < 32) (past_prefix.mpr hj)))

/-- Verify the finite ray enumeration through the last exceptional record.
This task only involves pointwise finite cardinalities. -/
def H1 : Prop := ∀ n, 6 ≤ n → n ≤ 105 → rayCount n = table[n]?.getD 0

/-- Large-index comparison on primitive determinant rays. Construct a
strictly earlier multiple of six whose set of signatures is at least as
large. The multiple need not be the immediately preceding one. -/
def H2 : Prop := ∀ n, 106 ≤ n → ¬ 6 ∣ n →
  ∃ k : ℕ, 6*k < n ∧ rayCount n ≤ rayCount (6*k)

theorem from_comparison (h : H2) : RecordConjectures :=
  tail_iff.mpr fun n hn hr => of_not_not fun hd =>
    match h n hn hd with
    | ⟨k, hk, hc⟩ => not_lt_of_ge hc
        ((grid_eq_ray n) ▸ (grid_eq_ray (6*k)) ▸ hr _ hk)

/-- Same signature as the first reduction. In this development the
finite input already follows from the imported RayTable. -/
theorem assemble_records : H1 → H2 → RecordConjectures := fun _ => from_comparison

end OMA.R_oeis_a372916_R1
