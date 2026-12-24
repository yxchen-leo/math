module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Analysis.DyadicSeries.Development
public import Math.Analysis.DyadicSeries.DySingle
public import Math.Analysis.DyadicSeries.DyProduct

/-!
# A continuous positive dyadic correction

The index j below increases with the scale. Negating it gives exactly the
indexing used in equation (1.4). Each positive scale is counted once.
-/

@[expose] public section
noncomputable section
open Real Filter Finset Topology MeasureTheory
namespace MO94143.Dyadic.Correction

variable {x y : ℝ} {s k : ℕ}

theorem basis_pos (hx : 0 < x) : 0 < basis x :=
  mul_pos (mul_pos (half_pos (moment_pos hx 2)) (Q_positive (by positivity)))
    (zero_lt_one.trans_le (B_bounds hx.le).1)

theorem basis_bound (hx : 0 < x) :
    basis x ≤ (moment 2 x + moment 3 x)/2 := by
  have he : moment 2 x/2 * Q (2*x) ≤ moment 2 x/2 :=
    mul_le_of_le_one_right (half_pos (moment_pos hx 2)).le (Q_le_one (by positivity))
  refine (mul_le_mul he (B_bounds hx.le).2 (zero_le_one.trans (B_bounds hx.le).1)
    (half_pos (moment_pos hx 2)).le).trans_eq ?_
  unfold moment
  ring

theorem G_summable (hx : 0 < x) : Summable fun j : ℤ => basis (grid x j) :=
  Summable.of_nonneg_of_le (fun j => (basis_pos (grid_pos hx j)).le)
    (fun j => basis_bound (grid_pos hx j))
    (((moment_grid hx 1).1.add (moment_grid hx 2).1).div_const 2)

theorem G_pos (hx : 0 < x) : 0 < G x :=
  (G_summable hx).tsum_pos (fun j => (basis_pos (grid_pos hx j)).le) 0
    (basis_pos (grid_pos hx 0))

theorem G_periodic (x : ℝ) : G (2*x) = G x := by
  have he (j : ℤ) : grid (2*x) j = grid x ((Equiv.addRight 1) j) := by
    change grid (2*x) j = grid x (j+1)
    rw [grid_step,grid,grid]
    ring
  unfold G
  simp only [he]
  exact (Equiv.addRight (1:ℤ)).tsum_eq (fun j => basis (grid x j))

theorem G_doubling (x : ℝ) (n : ℕ) : G (2^n*x) = G x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',mul_assoc,G_periodic,ih]

theorem G_formula (x : ℝ) :
    G x = 1/2 * ∑' j : ℤ, let y := x * 2^(-j)
      y^2 * exp (-y) * Q (2*y) * B y := by
  rw [G,← (Equiv.neg ℤ).tsum_eq (fun j => basis (grid x j)),← tsum_mul_left]
  apply tsum_congr
  intro j
  have h : grid x ((Equiv.neg ℤ) j) = x*2^(-j) := mul_comm _ _
  rw [h,basis,moment]
  ring

theorem G_split (hx : 0 < x) :
    Summable (fun i : ℕ => basis (grow x i)) ∧
    Summable (fun i : ℕ => basis (shrink x i)) ∧
    G x = (∑' i : ℕ, basis (grow x i)) + (∑' i : ℕ, basis (shrink x i)) := by
  have hu : Summable (fun i : ℕ => basis (grow x i)) :=
    Summable.of_nonneg_of_le (fun i => (basis_pos (grow_pos hx i)).le)
      (fun i => basis_bound (grow_pos hx i))
      (((moment_grow hx 1).1.add (moment_grow hx 2).1).div_const 2)
  have hl : Summable (fun i : ℕ => basis (shrink x i)) :=
    Summable.of_nonneg_of_le (fun i => (basis_pos (shrink_pos hx i)).le)
      (fun i => basis_bound (shrink_pos hx i))
      (((moment_shrink hx 1).1.add (moment_shrink hx 2).1).div_const 2)
  refine ⟨hu,hl,?_⟩
  rw [← (split_grid x hu hl).2]
  have e := (Equiv.neg ℤ).tsum_eq (fun j => basis (grid x j))
  exact e.symm.trans (tsum_congr (fun j => congrArg basis (mul_comm _ _)))

theorem basis_at (hx : 0 < x) : ContinuousAt basis x := by
  have hm : ContinuousAt (moment 2) x := by unfold moment;fun_prop
  have hq : ContinuousAt (fun z => Q (2*z)) x :=
    (Q_at (by positivity : 0 < 2*x)).comp (continuousAt_const.mul continuousAt_id)
  exact ((hm.div_const 2).mul hq).mul (B_continuousAt hx)

theorem basis_local (hx : 0 < x) (hy : y ∈ Set.Icc x (4*x)) (i : ℤ) :
    ‖basis (grid y i)‖ ≤ 8*moment 2 (grid x i) + 32*moment 3 (grid x i) := by
  have hp := grid_pos hx i
  have hy' := grid_pos (hx.trans_le hy.1) i
  have he : grid x i ≤ grid y i := mul_le_mul_of_nonneg_left hy.1 (by positivity)
  have le : grid y i ≤ 4*grid x i :=
    (mul_le_mul_of_nonneg_left hy.2 (by positivity : 0 ≤ (2:ℝ)^i)).trans_eq
      (mul_left_comm _ _ _)
  have h (k : ℕ) : moment k (grid y i) ≤ (4:ℝ)^k * moment k (grid x i) := by
    unfold moment
    rw [← mul_assoc,← mul_pow]
    exact mul_le_mul (pow_le_pow_left₀ hy'.le le k)
      (exp_le_exp.mpr (neg_le_neg he)) (exp_pos _).le (by positivity)
  rw [Real.norm_of_nonneg (basis_pos hy').le]
  linarith only [basis_bound hy',h 2,h 3]

theorem G_continuous (hx : 0 < x) : ContinuousAt G x := by
  let a := x/2
  have ha : 0 < a := half_pos hx
  have hc (i : ℤ) : ContinuousOn (fun z => basis (grid z i)) (Set.Icc a (4*a)) :=
    fun z hz => ((basis_at (grid_pos (ha.trans_le hz.1) i)).comp (f := fun w => grid w i)
      (show ContinuousAt (fun w => grid w i) z from
        continuousAt_const.mul continuousAt_id)).continuousWithinAt
  have hu := ((moment_grid ha 1).1.mul_left 8).add ((moment_grid ha 2).1.mul_left 32)
  have hg : ContinuousOn G (Set.Icc a (4*a)) :=
    continuousOn_tsum (f := fun j z => basis (grid z j)) hc hu
      (fun j _ hz => basis_local ha hz j)
  exact hg.continuousAt (Icc_mem_nhds (by unfold a;linarith) (by unfold a;linarith))

end MO94143.Dyadic.Correction
