module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Combinatorics.DyadicFourCycles.PolygonProjection

/-!
# Gaussian width of the regular polygon

The support function is half of the total variation on a half-circle.
Integrating the absolute projection of each edge then gives its length
in the normalization of the wire bound.
-/

@[expose] public section
noncomputable section
open scoped CycleComparison.Numerals RealInnerProductSpace
open Real Set MeasureTheory ProbabilityTheory
namespace CycleComparison.Polygon
set_option autoImplicit false
variable {m r : ℕ}

/-- The largest projection among all 2m sites. -/
def support (m : ℕ) (g : ℂ) : ℝ :=
  sSup ((fun i => ⟪vertex m i,g⟫) '' Iio (2*m))

def gaussianWidth (m : ℕ) : ℝ :=
  Real.sqrt (2*π) * ∫ g, support m g ∂stdGaussian ℂ

theorem vertex_mod (hm : 2 ≤ m) (i : ℕ) :
    vertex m (i % (2*m)) = vertex m i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hi : i < 2*m
    · rw [Nat.mod_eq_of_lt hi]
    · have hh := ih (i-2*m) (by omega)
      rw [Nat.mod_eq_sub_mod (by omega),hh]
      exact (periodic hm (i-2*m)).symm.trans (by rw [Nat.sub_add_cancel (by omega)])

theorem maximizing (hm : 2 ≤ m) (g : ℂ) :
    ∃ k < 2*m, support m g = ⟪vertex m k,g⟫ ∧
      ∀ i, ⟪vertex m i,g⟫ ≤ ⟪vertex m k,g⟫ := by
  obtain ⟨k,hk,ht⟩ := (Finset.range (2*m)).exists_max_image
    (fun i => ⟪vertex m i,g⟫) (Finset.nonempty_range_iff.mpr (by omega))
  have all (i : ℕ) : ⟪vertex m i,g⟫ ≤ ⟪vertex m k,g⟫ := by
    rw [← vertex_mod hm i]
    exact ht _ (Finset.mem_range.mpr (Nat.mod_lt _ (by omega)))
  refine ⟨k,Finset.mem_range.mp hk,?_,all⟩
  apply IsGreatest.csSup_eq
  constructor
  · exact ⟨k,Finset.mem_range.mp hk,rfl⟩
  · rintro _ ⟨i,_,rfl⟩
    exact all i

private theorem shift_sum (f : ℕ → ℝ) (h : ∀ i, f (i+m) = f i) (k : ℕ) :
    ∑ j ∈ Finset.range m, f (k+j) = ∑ j ∈ Finset.range m, f j := by
  induction k with
  | zero => simp
  | succ k ih =>
    have u := Finset.sum_range_succ (fun j => f (k+j)) m
    rw [Finset.sum_range_succ',add_zero,h,ih] at u
    simp only [show ∀ j, k+1+j=k+(j+1) from fun j => by omega]
    exact add_right_cancel u

theorem projection_variation (hm : 2 ≤ m) (g : ℂ) :
    support m g = (∑ j ∈ Finset.range m, |⟪edge m j,g⟫|) / 2 := by
  obtain ⟨k,_,h,ht⟩ := maximizing hm g
  have hp (i : ℕ) : |⟪edge m (i+m),g⟫| = |⟪edge m i,g⟫| := by
    rw [edge_opposite hm,inner_neg_left,abs_neg]
  rw [h,← shift_sum (fun j => |⟪edge m j,g⟫|) hp k]
  have block : ∑ j ∈ Finset.range m, |⟪edge m (k+j),g⟫| =
      ⟪vertex m (k+0),g⟫ - ⟪vertex m (k+m),g⟫ := by
    rw [← Finset.sum_range_sub' (fun j => ⟪vertex m (k+j),g⟫)]
    apply Finset.sum_congr rfl
    intro j hj
    rw [abs_of_nonneg (descending hm g k ht (Finset.mem_range.mp hj)),
      edge,inner_sub_left,add_assoc]
  rw [block,add_zero,opposite hm,inner_neg_left]
  ring

theorem edge_sum (hm : 2 ≤ m) :
    gaussianWidth m = ∑ j ∈ Finset.range m, ‖edge m j‖ := by
  have hi (i : ℕ) : Integrable (fun g => |⟪edge m i,g⟫|) (stdGaussian ℂ) := by
    have u : Integrable (fun g => ⟪edge m i,g⟫) (stdGaussian ℂ) :=
      IsGaussian.integrable_dual _ (innerSL ℝ (edge m i))
    exact u.abs
  unfold gaussianWidth
  simp only [projection_variation hm]
  rw [integral_div,integral_finsetSum _ (fun i _ => hi i),
    ← mul_div_assoc, Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [Optimum.projection]
  ring

/-- Gaussian width equals half the perimeter in this normalization. -/
theorem width_formula (hm : 2 ≤ m) :
    gaussianWidth m = 2 * m * Real.sin (π/(2*m)) := by
  have length (i : ℕ) : ‖edge m i‖ = 2 * Real.sin (π/(2*m)) := by
    rw [edge,norm_sub_rev,chord hm i (show 1 ≤ m by omega),Nat.cast_one,one_mul]
  rw [edge_sum hm]
  simp only [length,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  ring

theorem width_pos (hm : 2 ≤ m) : 0 < gaussianWidth m := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast show 0 < m by omega
  have hx : π/(2*(m:ℝ)) < π := by
    apply div_lt_self pi_pos
    have : (2:ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have := Real.sin_pos_of_pos_of_lt_pi (by positivity) hx
  rw [width_formula hm]
  positivity

/-- The normalized geometric objective, with the actual maximum chord charge. -/
theorem normalized_objective (hm : 2 ≤ m) (hr : r ≤ m) :
    0 < gaussianWidth m ∧
    (∀ i, vertex m (i+2*m) = vertex m i) ∧
    ∃ c : ℝ, (∀ i j : ℕ, i ≤ j → j ≤ i+r → ‖vertex m j - vertex m i‖ ≤ c) ∧
      (∃ i j : ℕ, i ≤ j ∧ j ≤ i+r ∧ ‖vertex m j - vertex m i‖ = c) ∧
      ((∑ i ∈ Finset.range m, ‖vertex m i - vertex m (i+m)‖) - m*c) /
        gaussianWidth m = coefficient m r := by
  have hw := wire_bound hm hr
  refine ⟨width_pos hm,periodic hm,_,hw.1,hw.2,?_⟩
  have hp : 0 < (m:ℝ) := by exact_mod_cast show 0 < m by omega
  rw [opposite_demand hm,width_formula hm,coefficient]
  rw [show (2:ℝ)*m - m*(2 * Real.sin (r*π/(2*m))) =
    (2*m) * (1 - Real.sin (r*π/(2*m))) by ring]
  exact mul_div_mul_left _ _ (by positivity)

end CycleComparison.Polygon
end
