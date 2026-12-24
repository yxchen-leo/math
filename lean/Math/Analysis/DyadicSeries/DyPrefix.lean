module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Analysis.DyadicSeries.DyReplace

/-!
# Uniform bound for the preceding product

The first k factors of the exact product are compared with the infinite
product starting at twice the next scale. The estimate is independent of k.
-/

@[expose] public section
noncomputable section
open Real Filter Finset Topology MeasureTheory
namespace MO94143.Dyadic.Correction

variable {x y : ℝ} {s k : ℕ}

theorem Q_prefix (hx : 0 < x) (k : ℕ) : Q (2*shrink x k) = P x k * Q x := by
  induction k with
  | zero =>
    rw [P,one_mul]
    congr 1
    simp [shrink]
    ring
  | succ k ih =>
    have he : 2*shrink x (k+1) = shrink x k := by
      unfold shrink
      rw [pow_succ _ (k+1)]
      ring
    rw [he,Q_double (shrink_pos hx k),ih,P]
    rw [shrink,neg_div]
    ring

theorem prefix_step (hs : 0 < s) (k : ℕ) :
    term s (k+1) - P s (k+1) ≤ term s k - P s k + delta s (shrink s k) := by
  have h₁ := mul_nonneg (sub_nonneg.mpr (P_le_term s k)) (defect_unit s (k+1)).1
  have h₂ := mul_nonneg (sub_nonneg.mpr (P_unit (Nat.cast_nonneg s) k).2)
    (single_step hs k).1
  rw [delta_step hs,shrink,← neg_div] at h₂
  rw [term_next,P,delta_step hs,shrink,← neg_div]
  linarith only [h₁,h₂]

theorem prefix_error (hs : 0 < s) (k : ℕ) :
    s * (term s k - P s k) ≤ ∑ i ∈ range k, moment 2 (shrink s i) := by
  induction k with
  | zero => simp [term,P]
  | succ k ih =>
    rw [sum_range_succ]
    refine (mul_le_mul_of_nonneg_left (prefix_step hs k) (Nat.cast_nonneg s)).trans ?_
    rw [mul_add]
    exact add_le_add ih (single_step hs k).2.1

theorem product_error (hs : 0 < s) (k : ℕ) :
    0 ≤ term s k - Q (2*shrink s k) ∧ s * (term s k - Q (2*shrink s k)) ≤ 5 := by
  have hp : 0 < (s:ℝ) := Nat.cast_pos.mpr hs
  rw [Q_prefix hp]
  obtain ⟨hl,hu⟩ := P_unit hp.le k
  refine ⟨sub_nonneg.mpr ((mul_le_of_le_one_right hl (Q_le_one hp)).trans
    (P_le_term s k)),?_⟩
  have hm := moment_shrink hp 1
  have hh := (prefix_error hs k).trans ((hm.1.sum_le_tsum (range k)
    (fun i _ => (moment_pos (shrink_pos hp i) 2).le)).trans hm.2)
  norm_num [momentCap] at hh
  have e := mul_le_of_le_one_left (sub_nonneg.mpr (Q_le_one hp)) hu
  have hw := (le_div_iff₀ hp).mp (e.trans (Q_error hp))
  linarith only [hh,hw]

end MO94143.Dyadic.Correction
