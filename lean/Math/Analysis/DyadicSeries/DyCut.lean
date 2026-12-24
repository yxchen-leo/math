module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Analysis.DyadicSeries.DyLarge

/-!
# Tails of the first correction on the grid

All tail estimates follow from the integral moment bound. Moments
20 and 21 suffice beyond 128. The small-scale tail is at most 2u for
a grid starting at u ≤ 1.
-/

@[expose] public section
noncomputable section
open Real Filter Finset Topology MeasureTheory
namespace MO94143.Dyadic.Correction

variable {x y : ℝ} {s k : ℕ}

def leftTail (u : ℝ) := ∑' i, basis (shrink u i)
def rightTail (u : ℝ) := ∑' i, basis (grow u i)

theorem low_tail (hx : 0 < x) (hu : x ≤ 1) :
    0 ≤ leftTail x ∧ leftTail x ≤ 2*x := by
  have h (i : ℕ) : basis (shrink x i) ≤ x * moment 1 (shrink x i) := by
    have hp := shrink_pos hx i
    have hu' : shrink x i ≤ x := by linarith [shrink_le hx i]
    refine (basis_bound hp).trans ?_
    have h' : (shrink x i)^2 ≤ x := (pow_le_of_le_one hp.le (hu'.trans hu) (by norm_num : 2 ≠ 0)).trans hu'
    have hj := mul_le_mul_of_nonneg_right (add_le_add hu' h') (moment_pos hp 1).le
    unfold moment at hj ⊢
    linarith only [hj]
  obtain ⟨a,b⟩ := moment_shrink hx 0
  have e := hasSum_le h (G_split hx).2.1.hasSum (a.hasSum.mul_left x)
  refine ⟨tsum_nonneg (fun i => (basis_pos (shrink_pos hx i)).le),e.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left b hx.le).trans_eq (by norm_num [momentCap,mul_comm])

theorem high_product (hx : 128 ≤ x) : 1-Q x ≤ 1/10^12 := by
  have hp : 0 < x := by linarith
  have h (i : ℕ) : (128:ℝ)^20 * exp (-grow x i) ≤ moment 20 (grow x i) :=
    mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num) (hx.trans (grow_ge hp i)) _) (exp_pos _).le
  obtain ⟨a,b⟩ := moment_grow hp 19
  have e := (hasSum_le h ((dyadic_exp hp).1.hasSum.mul_left ((128:ℝ)^20)) a.hasSum).trans b
  refine (Q_tail hp).trans ?_
  norm_num [momentCap,Nat.factorial] at e
  linarith only [e]

theorem high_tail (hx : 128 ≤ x) :
    0 ≤ rightTail x ∧ rightTail x ≤ 1/10^12 := by
  have hp : 0 < x := by linarith
  have h (i : ℕ) :
      (128:ℝ)^18*basis (grow x i) ≤ 1/2*(moment 20 (grow x i) + moment 21 (grow x i)) := by
    have hz := grow_pos hp i
    refine (mul_le_mul (pow_le_pow_left₀ (by norm_num) (hx.trans (grow_ge hp i)) 18)
      (basis_bound hz) (basis_pos hz).le (pow_nonneg hz.le _)).trans_eq ?_
    unfold moment
    ring
  obtain ⟨a,ha⟩ := moment_grow hp 19
  obtain ⟨b,hb⟩ := moment_grow hp 20
  have he := hasSum_le h ((G_split hp).1.hasSum.mul_left ((128:ℝ)^18))
    ((a.hasSum.add b.hasSum).mul_left (1/2))
  refine ⟨tsum_nonneg (fun i => (basis_pos (grow_pos hp i)).le),?_⟩
  norm_num [momentCap,Nat.factorial] at ha hb
  unfold rightTail
  linarith only [he,ha,hb]

end MO94143.Dyadic.Correction
