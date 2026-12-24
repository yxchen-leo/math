module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.DirectionCount

/-!
# Two conjugate embeddings in the same square

For 5 and 13 the intersection of the two square conditions is exactly
the direction polygon in the finite sieve.
-/

@[expose] public section
namespace LatticeTriangles.Marks
open Finset OMA.R_oeis_a372916_R1_H2_R1
open scoped Classical
set_option autoImplicit false

def divisorAxis (p : ℕ) : GI := if p = 5 then ⟨2,1⟩ else ⟨3,2⟩
def Chosen (p : ℕ) : Prop := p = 5 ∨ p = 13

variable {p n : ℕ} {a b : GI} {r : Frame} {v : Vec}

theorem axis_norm (hp : Chosen p) : N (divisorAxis p) = p := by
  rcases hp with rfl|rfl <;> decide

theorem chosen_prime (hp : Chosen p) : p.Prime ∧ p % 4 = 1 := by
  rcases hp with rfl|rfl <;> decide

theorem selection (n : ℕ) : D n ∣ n ∧ (D n = 1 ∨ Chosen (D n)) := by
  unfold D Chosen
  split_ifs <;> simp_all

theorem overlap_cost (hp : Chosen p) :
    box n (stretch (divisorAxis p) v) ∧ box n (stretch (star (divisorAxis p)) v) ↔
      edgeCost p v ≤ n := by
  obtain ⟨x,y⟩ := v
  rcases hp with rfl|rfl <;>
    norm_num [divisorAxis,box,stretch,xy,num,edgeCost,measureSide,max_le_iff,abs_le] <;> omega

theorem unit_box (ha : N a = 1) (v : Vec) :
    box n (stretch a v) ↔ box n v := by
  obtain ⟨x,y⟩ := a
  rw [norm_coords] at ha
  dsimp only at ha
  have hx : -1 ≤ x ∧ x ≤ 1 := by
    have : x.natAbs ≤ 1 := by nlinarith
    omega
  have hy : -1 ≤ y ∧ y ≤ 1 := by
    have : y.natAbs ≤ 1 := by nlinarith
    omega
  obtain ⟨h₁,h₂⟩ := hx
  obtain ⟨h₃,h₄⟩ := hy
  interval_cases x <;> interval_cases y <;> norm_num at ha
  all_goals simp [box,stretch,xy,num,and_comm]

theorem unit_marked (hn : 0 < n) (ha : N a = 1) :
    scaleBy a r ∈ marked n ↔ r ∈ marked n := by
  have hd : 0 < 2*n := by omega
  rw [mem_marked hn,mem_marked hn,normal_scale hd (by rw [ha];exact one_dvd _),
    ha,Nat.div_one]
  exact and_congr (unit_box ha _) Iff.rfl

theorem in_overlap (hn : 0 < n) (hp : Chosen p) (hf : p ∣ 2*n) :
    r ∈ directed p n ↔ scaleBy (divisorAxis p) r ∈ marked n ∧
      scaleBy (star (divisorAxis p)) r ∈ marked n := by
  have hd : 0 < 2*n := by omega
  have ha := axis_norm hp
  have hb := (N_star (divisorAxis p)).trans ha
  rw [directed,mem_embedded (quotient_pos hd hf),mem_polygon,
    mem_marked hn,mem_marked hn,normal_scale hd (ha.symm ▸ hf),
    normal_scale hd (hb.symm ▸ hf),ha,hb,← overlap_cost hp]
  exact ⟨fun h => ⟨⟨h.1.2.1,h.2⟩,⟨h.1.2.2,h.2⟩⟩,fun h =>
    ⟨⟨normal_ne (quotient_pos hd hf) h.1.2,h.1.1,h.2.1⟩,h.1.2⟩⟩

end LatticeTriangles.Marks
end
