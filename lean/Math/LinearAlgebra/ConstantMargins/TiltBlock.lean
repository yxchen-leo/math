module

public import Math.LinearAlgebra.ConstantMargins.TiltKernel

/-!
# Right endpoint sums on unit intervals

The grid with n subintervals interlaces the grid with n+1. Convexity
at each point of the former and a telescoping sum give a monotone
sequence of averages. Only the first interval needs strictness.
-/

@[expose] public section
noncomputable section
namespace Margin.Tilt
open Finset Real
set_option autoImplicit false

variable {m n r x y : ℕ} {q : ℝ}


def node (a n j : ℕ) : ℝ := a + ((j:ℝ)+1)/n

def block (q : ℝ) (a n : ℕ) := ∑ j ∈ range n, clipped q (node a n j)

theorem node_pos (a j : ℕ) (hn : 0 < n) : 0 < node a n j := by
  unfold node
  positivity

theorem interlace (q : ℝ) (a : ℕ) (hn : 0 < n) {j : ℕ} (hj : j < n) :
    let g := fun i => clipped q (node a (n+1) i)
    n*clipped q (node a n j) ≤
      ((n:ℝ)-1)*g j + (((j:ℝ)+1)*g (j+1) - j*g j) := by
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have ht : (j:ℝ)+1 ≤ n := by exact_mod_cast hj
  let u := ((j:ℝ)+1)/n
  have hu : 0 ≤ u := by unfold u; positivity
  have hv : 0 ≤ 1-u := sub_nonneg.mpr ((div_le_one hn').mpr ht)
  have h := (convex q).2 (show node a (n+1) j ∈ Set.Ioi 0 from node_pos _ _ (by omega))
    (show node a (n+1) (j+1) ∈ Set.Ioi 0 from node_pos _ _ (by omega)) hv hu
    (sub_add_cancel _ _)
  rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul] at h
  have e : (1-u)*node a (n+1) j + u * node a (n+1) (j+1) = node a n j := by
    unfold node u
    push_cast
    field_simp
    ring
  rw [e] at h
  refine (mul_le_mul_of_nonneg_left h hn'.le).trans_eq ?_
  dsimp only [u]
  field_simp
  ring

theorem block_estimate (q : ℝ) (a : ℕ) (hn : 0 < n) :
    n * block q a n ≤ ((n:ℝ)-1)*block q a (n+1) + clipped q (node a (n+1) n) := by
  let g := fun i => clipped q (node a (n+1) i)
  have he : ∑ j ∈ range n, (((j:ℝ)+1)*g (j+1) - j*g j) = n*g n := by
    simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,zero_mul,sub_zero]
      using sum_range_sub (fun i => (i:ℝ)*g i) n
  have hu : ∑ j ∈ range n, n * clipped q (node a n j) ≤
      ∑ j ∈ range n, (((n:ℝ)-1)*g j + (((j:ℝ)+1)*g (j+1) - j*g j)) :=
    sum_le_sum fun j hj => interlace q a hn (mem_range.mp hj)
  rw [sum_add_distrib,he,← mul_sum,← mul_sum] at hu
  change _ ≤ ((n:ℝ)-1)*(∑ j ∈ range (n+1), g j) + g n
  rw [sum_range_succ]
  exact hu.trans_eq (by ring)

theorem block_tail (q : ℝ) (a : ℕ) (n : ℕ) :
    let g := fun i => clipped q (node a (n+1) i)
    ((n:ℝ)+1)*g n + (g 0 - g n) ≤ block q a (n+1) := by
  let g := fun i => clipped q (node a (n+1) i)
  have hh (i : ℕ) (hi : i < n) : g n ≤ g (i+1) := by
    refine decreasing q (node_pos a _ (by omega)) (node_pos a _ (by omega)) ?_
    unfold node
    gcongr
    exact hi
  have h := sum_le_sum (s := range n) (f := fun _ => g n)
    (g := fun i => g (i+1)) (fun i hi => hh i (mem_range.mp hi))
  rw [sum_const,card_range,nsmul_eq_mul] at h
  change ((n:ℝ)+1)*g n + (g 0-g n) ≤ ∑ i ∈ range (n+1), g i
  rw [sum_range_succ']
  linarith only [h]

theorem improve (q : ℝ) (a : ℕ) (hn : 0 < n) :
    let g := fun i => clipped q (node a (n+1) i)
    g 0 - g n ≤ (n:ℝ)*(n*block q a (n+1)-((n:ℝ)+1)*block q a n) := by
  have hw := block_estimate q a hn
  have hu := block_tail q a n
  dsimp only at hu ⊢
  have h := mul_le_mul_of_nonneg_left hw (show 0 ≤ (n:ℝ)+1 by positivity)
  linarith only [h,hu]

theorem block_order (q : ℝ) (a : ℕ) (hn : 0 < n) :
    ((n:ℝ)+1)*block q a n ≤ n*block q a (n+1) := by
  have h : clipped q (node a (n+1) n) ≤ clipped q (node a (n+1) 0) := by
    refine decreasing q (node_pos a _ (by omega)) (node_pos a _ (by omega)) ?_
    unfold node
    gcongr
  have hp := (sub_nonneg.mpr h).trans (improve q a hn)
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hp (Nat.cast_pos.mpr hn))

theorem first_strict (hn : 0 < n) (hq : 0 < raw q (1/((n:ℝ)+1))) :
    ((n:ℝ)+1)*block q 0 n < n*block q 0 (n+1) := by
  have ht : node 0 (n+1) 0 < node 0 (n+1) n := by
    unfold node
    gcongr
  have he : 0 < raw q (node 0 (n+1) 0) := by simpa only [node,Nat.cast_zero,
    Nat.cast_add,Nat.cast_one,zero_add] using hq
  have hi := (sub_pos.mpr (strict_clip q (node_pos 0 0 (by omega)) ht he)).trans_le
    (improve q 0 hn)
  exact sub_pos.mp (pos_of_mul_pos_right hi (Nat.cast_nonneg n))

end Margin.Tilt
