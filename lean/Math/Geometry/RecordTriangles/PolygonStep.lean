module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.DirectionCount

/-!
# Counting lattice points without the coprimality restriction

A translation by (1,1) reduces the radius by 1, 3 or 5. The remaining
points are on the horizontal axis or the first positive vertical line.
-/

@[expose] public section
namespace LatticeTriangles.Sieve
open Finset Marks
set_option autoImplicit false

def width (p : ℕ) := if p = 1 then 1 else if p = 5 then 2 else 3
def stride (p : ℕ) := if p = 1 then 1 else if p = 5 then 3 else 5
def periodSize (p : ℕ) := width p * stride p

def region (p n : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 n) ×ˢ (range (n+1))).filter fun z => measureSide p z.1 z.2 ≤ n

def total (p n : ℕ) := (region p n).card
variable {p n x y : ℕ} {z : ℕ × ℕ}

theorem mem_region : z ∈ region p n ↔ 0 < z.1 ∧ measureSide p z.1 z.2 ≤ n := by
  rw [region,mem_filter,mem_product,mem_Icc,mem_range]
  obtain ⟨h₁,h₂⟩ := side_bounds p z.1 z.2
  omega

theorem step (p x y : ℕ) :
    measureSide p (x+1) (y+1) = measureSide p x y + stride p := by
  unfold measureSide stride
  split_ifs <;> omega

theorem edge (p x : ℕ) : measureSide p x 0 = width p * x := by
  unfold measureSide width
  split_ifs <;> omega

theorem side_column (p x : ℕ) : measureSide p 1 (x+1) = width p*x + stride p := by
  rw [show 1 = 0 + 1 from rfl,step,side_swap,edge]

theorem width_pos (p : ℕ) : 0 < width p := by
  unfold width
  split_ifs <;> decide

theorem axis_count (p n : ℕ) :
    ((region p n).filter (fun z => z.2 = 0)).card = n / width p := by
  have he : ((region p n).filter (fun z => z.2 = 0)) =
      (Icc 1 (n/width p)).image (fun i => (i,0)) := by
    ext ⟨x,y⟩
    rw [mem_filter,mem_region,mem_image]
    simp only [mem_Icc,Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hx,hy⟩,rfl⟩
      rw [edge,mul_comm] at hy
      exact ⟨x,⟨hx,(Nat.le_div_iff_mul_le (width_pos p)).mpr hy⟩,rfl,rfl⟩
    · rintro ⟨i,⟨hi,h⟩,rfl,rfl⟩
      exact ⟨⟨hi,by rw [edge,mul_comm];exact (Nat.le_div_iff_mul_le (width_pos p)).mp h⟩,rfl⟩
  rw [he,card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),Nat.card_Icc,Nat.add_sub_cancel]

theorem column_count (p n : ℕ) :
    (((region p (n+stride p)).filter fun z => z.2 ≠ 0).filter fun z => z.1 = 1).card =
      n / width p + 1 := by
  have he : (((region p (n+stride p)).filter fun z => z.2 ≠ 0).filter fun z => z.1 = 1) =
      (range (n/width p + 1)).image (fun i => (1,i+1)) := by
    ext ⟨x,y⟩
    rw [mem_filter,mem_filter,mem_region,mem_image]
    simp only [mem_range,Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨_,h⟩,hy⟩,rfl⟩
      obtain ⟨y,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hy
      rw [side_column,Nat.add_le_add_iff_right,mul_comm,← Nat.le_div_iff_mul_le (width_pos p)] at h
      exact ⟨y,Nat.lt_succ_of_le h,rfl,rfl⟩
    · rintro ⟨i,hi,rfl,rfl⟩
      exact ⟨⟨⟨by decide,by rw [side_column,Nat.add_le_add_iff_right,mul_comm,
        ← Nat.le_div_iff_mul_le (width_pos p)];exact Nat.le_of_lt_succ hi⟩,by omega⟩,rfl⟩
  rw [he,card_image_of_injective _ (fun _ _ h => Nat.succ.inj (Prod.mk.inj h).2),card_range]

theorem inner_count (p n : ℕ) :
    (((region p (n+stride p)).filter fun z => z.2 ≠ 0).filter fun z => z.1 ≠ 1).card =
      (region p n).card := by
  symm
  refine card_bij (fun z _ => (z.1+1,z.2+1)) ?_ ?_ ?_
  · intro z hz
    obtain ⟨hx,hy⟩ := mem_region.mp hz
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_region.mpr
      ⟨by dsimp;omega,by dsimp;rw [step];omega⟩,by dsimp;omega⟩,by dsimp;omega⟩
  · intro z _ w _ he
    exact Prod.ext (Nat.succ.inj (Prod.mk.inj he).1) (Nat.succ.inj (Prod.mk.inj he).2)
  · rintro ⟨x,y⟩ h
    simp only [mem_filter,mem_region] at h
    obtain ⟨x,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.1.1.1.ne'
    obtain ⟨y,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.1.2
    rw [step] at h
    exact ⟨(x,y),mem_region.mpr ⟨by dsimp;omega,by dsimp;omega⟩,rfl⟩

theorem total_step (p n : ℕ) :
    total p (n+stride p) = total p n + (n+stride p) / width p + n / width p + 1 := by
  have h := card_filter_add_card_filter_not (s := region p (n+stride p)) (fun z => z.2 = 0)
  have h' := card_filter_add_card_filter_not
    (s := (region p (n+stride p)).filter fun z => z.2 ≠ 0) (fun z => z.1 = 1)
  rw [axis_count] at h
  rw [column_count,inner_count] at h'
  unfold total
  rw [← h,← h']
  ac_rfl

end LatticeTriangles.Sieve
end
