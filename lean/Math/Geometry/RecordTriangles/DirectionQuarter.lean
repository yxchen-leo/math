module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.GridIdentity

/-!
# A quarter of each direction polygon

The positive horizontal axis belongs to the quarter and the positive
vertical axis does not. This gives four disjoint rotations, including for
the vectors on the coordinate axes.
-/

@[expose] public section
namespace LatticeTriangles.Marks
open Finset OMA.R_oeis_a372916_R1_H2_R1
set_option autoImplicit false

def measureSide (p x y : ℕ) : ℕ :=
  if p = 1 then max x y
  else if p = 5 then max (2*x+y) (x+2*y)
  else max (3*x+2*y) (2*x+3*y)

def edgeCost (p : ℕ) (v : Vec) := measureSide p v.1.natAbs v.2.natAbs

def polygon (p n : ℕ) := (square n).filter (fun v => edgeCost p v ≤ n)

def quarter (p n : ℕ) := (((Icc 1 n) ×ˢ (range (n+1))).filter fun z =>
    Nat.Coprime z.1 z.2 ∧
    (p = 1 ∨ if p = 5 then max (2*z.1+z.2) (z.1+2*z.2) ≤ n
     else max (3*z.1+2*z.2) (2*z.1+3*z.2) ≤ n))

def orientVector (i : ℕ) (z : ℕ × ℕ) : Vec :=
  if i = 0 then (z.1,z.2)
  else if i = 1 then (-(z.2:ℤ),z.1)
  else if i = 2 then (-(z.1:ℤ),-(z.2:ℤ))
  else (z.2,-(z.1:ℤ))

variable {n g p x y i j : ℕ} {v : Vec} {z w : ℕ × ℕ}

theorem side_bounds (p x y : ℕ) : x ≤ measureSide p x y ∧ y ≤ measureSide p x y := by
  unfold measureSide
  split_ifs <;> omega

theorem side_swap (p x y : ℕ) : measureSide p y x = measureSide p x y := by
  unfold measureSide
  split_ifs <;> omega

theorem side_mul (p g x y : ℕ) : measureSide p (g*x) (g*y) = g * measureSide p x y := by
  unfold measureSide
  split_ifs <;> rw [mul_max_of_nonneg _ _ (Nat.zero_le g)] <;> congr 1 <;> ring

theorem mem_polygon : v ∈ polygon p n ↔ v ≠ 0 ∧ edgeCost p v ≤ n := by
  rw [polygon,mem_filter,mem_square]
  refine ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,?_⟩,h.2⟩⟩
  have ⟨h₁,h₂⟩ := side_bounds p v.1.natAbs v.2.natAbs
  have he := h.2
  unfold edgeCost at he
  rw [box,abs_le,abs_le]
  omega

theorem mem_quarter :
    z ∈ quarter p n ↔ 0 < z.1 ∧ Nat.Coprime z.1 z.2 ∧ measureSide p z.1 z.2 ≤ n := by
  rw [quarter,mem_filter,mem_product,mem_Icc,mem_range]
  unfold measureSide
  by_cases h : p = 1
  · simp only [h,ite_true,true_or,and_true,max_le_iff]
    omega
  · simp only [h,ite_false,false_or]
    split <;> omega

theorem oriented_cost (p i : ℕ) (z : ℕ × ℕ) :
    edgeCost p (orientVector i z) = measureSide p z.1 z.2 := by
  unfold orientVector
  split_ifs <;> simp [edgeCost,side_swap p z.1 z.2]

theorem oriented_content (i : ℕ) (z : ℕ × ℕ) :
    content (orientVector i z) = Nat.gcd z.1 z.2 := by
  unfold orientVector
  split_ifs <;> simp [content,Int.gcd,Nat.gcd_comm z.2 z.1]

theorem oriented_inj (hi : i < 4) (hj : j < 4) (hz : 0 < z.1) (hw : 0 < w.1)
    (he : orientVector i z = orientVector j w) : i = j ∧ z = w := by
  unfold orientVector at he
  rw [Prod.ext_iff] at he
  simp only [Prod.ext_iff]
  split_ifs at he <;> simp only at he <;> omega

theorem oriented_cover (hv : v ≠ 0) :
    ∃ i < 4, ∃ z : ℕ × ℕ, 0 < z.1 ∧ orientVector i z = v := by
  obtain ⟨a,b⟩ := v
  have h : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! he
    exact hv (Prod.ext he.1 he.2)
  rcases le_or_gt 0 b with hb | hb
  · by_cases ha : 0 < a
    · exact ⟨0,by decide,(a.natAbs,b.natAbs),by dsimp;omega,by
        simp only [orientVector,ite_true,Prod.mk.injEq];omega⟩
    · by_cases h' : 0 < b
      · exact ⟨1,by decide,(b.natAbs,a.natAbs),by dsimp;omega,by
          simp only [orientVector, Nat.reduceEqDiff, ite_true,ite_false,Prod.mk.injEq];omega⟩
      · exact ⟨2,by decide,(a.natAbs,b.natAbs),by dsimp;omega,by
          simp only [orientVector, Nat.reduceEqDiff, ite_true,ite_false,Prod.mk.injEq];omega⟩
  · by_cases ha : a < 0
    · exact ⟨2,by decide,(a.natAbs,b.natAbs),by dsimp;omega,by
        simp only [orientVector, Nat.reduceEqDiff, ite_true,ite_false,Prod.mk.injEq];omega⟩
    · exact ⟨3,by decide,(b.natAbs,a.natAbs),by dsimp;omega,by
        simp only [orientVector, Nat.reduceEqDiff, ite_false,Prod.mk.injEq];omega⟩

end LatticeTriangles.Marks
end
