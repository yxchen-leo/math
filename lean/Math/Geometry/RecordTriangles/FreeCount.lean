module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.BalancedOrbit

/-!
# Counting the uncharged frames before identifying rotations

Each index-d lattice has one triangular basis and exactly four balanced
bases. The change of projection interval from a normalized partner to
a balanced one preserves the count.
-/

@[expose] public section
namespace LatticeTriangles.Marks
open Finset
open scoped Classical
set_option autoImplicit false
variable {d : ℕ} {p : Frame}

noncomputable def balancedSet (d : ℕ) : Finset Frame := (freeFrames d).image center

theorem mem_balanced (hd : 0 < d) : p ∈ balancedSet d ↔ Balanced d p := by
  rw [balancedSet,mem_image]
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact center_balanced hd hq
  · intro h
    exact ⟨_,uncenter_free hd h,center_uncenter h⟩

theorem change_interval (hd : 0 < d) :
    (balancedSet d).card = (freeFrames d).card := by
  apply card_image_of_injOn
  intro p hp q hq he
  exact (uncenter_center hd hp).symm.trans
    ((congrArg uncenter he).trans (uncenter_center hd hq))

theorem row_fiber (hd : 0 < d) {r : ℕ × ℕ} (hr : r ∈ rows d) :
    ((balancedSet d).filter fun p => lattice p = lattice (standard d r)).card = 4 := by
  obtain ⟨q,hq,hl⟩ := exists_balanced hd (standard_index hr)
  have e : ((balancedSet d).filter fun p => lattice p = lattice (standard d r)) = orbit q := by
    ext p
    rw [mem_filter,mem_balanced hd,balanced_orbit hd hq,hl]
  rw [e,orbit_card (by rw [hq.1]; omega)]

theorem basis_fiber (hd : 0 < d) (hp : p ∈ balancedSet d) :
    ((rows d).filter fun r => lattice p = lattice (standard d r)).card = 1 := by
  obtain ⟨r,⟨hr,he⟩,hu⟩ := unique_row hd ((mem_balanced hd).mp hp).1
  apply card_eq_one.mpr
  refine ⟨r,?_⟩
  ext t
  rw [mem_filter,mem_singleton]
  exact ⟨fun ht => hu t ⟨ht.1,ht.2.symm⟩,by rintro rfl; exact ⟨hr,he.symm⟩⟩

theorem free_count (hd : 0 < d) : (freeFrames d).card = 4 * ∑ a ∈ d.divisors, a := by
  have h (r : ℕ × ℕ) (hr : r ∈ rows d) :
      (∑ p ∈ balancedSet d, if lattice p = lattice (standard d r) then 1 else 0) = (4:ℕ) := by
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one,row_fiber hd hr]
  have h' (p : Frame) (hp : p ∈ balancedSet d) :
      (∑ r ∈ rows d, if lattice p = lattice (standard d r) then 1 else 0) = (1:ℕ) := by
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one,basis_fiber hd hp]
  have e := sum_congr (rfl : rows d = rows d) h
  rw [sum_comm,sum_congr rfl h',sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one,
    change_interval hd,card_rows,mul_comm] at e
  exact e

end LatticeTriangles.Marks
end
