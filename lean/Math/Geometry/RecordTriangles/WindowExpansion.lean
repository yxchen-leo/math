module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.WindowTerm

/-!
# The full signed window sum

The logarithmic error is uniform in every rotation. The twist is
retained in the exact counts. No product formula for the number of
points in a window is assumed.
-/

@[expose] public section
namespace LatticeTriangles.Inversion
open Finset Real Weight Squares ErrorSum
set_option autoImplicit false
variable {d n : ℕ}

noncomputable def total (θ : Turns) (d : ℕ) (F : WindowTerm → ℝ) : ℝ :=
  ∑ f ∈ (splitPart d).divisors, ∑ u ∈ (d/f).divisors,
    ∑ v ∈ (d/f/u).divisors, ∑ g ∈ (d/f/u/v).divisors, F (term θ f u v g)

theorem total_center (θ : Turns) (hd : 0 < d) :
    total θ d WindowTerm.center = W splitArea d / zetaTwo := by
  rw [total,← weighted_center splitArea hd,restrict_sum _ _ hd,signedSum,divisorMass]
  simp only [convolution,mul_sum,sum_div]
  refine sum_congr rfl fun f hf => sum_congr rfl fun u hu =>
    sum_congr rfl fun v hv => sum_congr rfl fun g hg => ?_
  exact term_center θ hd hf hu hv hg

theorem radial_outer : radial = outer (fun f => 1 / √(f:ℝ)) := by
  ext f
  by_cases h : f = 0
  · subst f
    simp
  · rw [outer_apply _ (Nat.pos_of_ne_zero h),radial_apply]

theorem absolute_order :
    absoluteSum = radial * (unsigned * (unsigned * (allDiv * allDiv))) := by
  unfold absoluteSum
  ac_rfl

theorem total_cost (θ : Turns) (hd : 0 < d) :
    total θ d WindowTerm.cost = productBound d := by
  rw [total,← absolute_product hd,absolute_order,radial_outer,restrict_sum _ _ hd]
  simp only [convolution,mul_sum]
  refine sum_congr rfl fun f hf => sum_congr rfl fun u hu =>
    sum_congr rfl fun v hv => sum_congr rfl fun g hg => ?_
  rw [term_cost,allDiv_apply (Nat.pos_of_mem_divisors hg),
    allDiv_apply (factor_index hd hf hu hv hg).2,one_mul,mul_one]

theorem total_error (θ : Turns) (hn : 0 < n) :
    |total θ (2*n) (fun w => w.count n) - (n:ℝ)^2 * total θ (2*n) WindowTerm.center| ≤
      total θ (2*n) WindowTerm.cost * (n * (7+3*log n)) := by
  simp only [total,mul_sum,← sum_sub_distrib,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun f hf => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u hu => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v hv => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun g hg => ?_)
  exact WindowTerm.error _ hn (term_valid θ hf hu hv hg)

noncomputable def expanded (θ : Turns) (n : ℕ) : ℝ :=
  total θ (2*n) (fun w => w.count n)

theorem expansion_error (θ : Turns) (hn : 0 < n) :
    |expanded θ n - (n:ℝ)^2 * mainWeight splitArea zetaTwo n| ≤ discrepancy n := by
  have hd : 0 < 2*n := by omega
  have h := total_error θ hn
  rw [total_center θ hd,total_cost θ hd] at h
  have hlog := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
  refine h.trans ?_
  have he := mul_le_mul_of_nonneg_right (ErrorSum.product_bound hd)
    (by positivity : 0 ≤ (n:ℝ) * (7+3*log n))
  simpa only [ErrorSum.base,discrepancy,Nat.cast_mul,Nat.cast_ofNat,mul_assoc] using he

/-- The geometric identity proved in GridIdentity. -/
def MarkedIdentity : Prop :=
  ∀ n, 3 ≤ n → ∃ θ : Turns, (adjusted n:ℝ) = expanded θ n

theorem estimate_of_identity (h : MarkedIdentity) : MarkedEstimate splitArea := by
  intro n hn
  obtain ⟨θ,he⟩ := h n hn
  rw [he]
  exact expansion_error θ (by omega)

end LatticeTriangles.Inversion

namespace LatticeTriangles
open Inversion OMA.S_oeis_a372916

theorem records_of_identity (h : MarkedIdentity) (hg : DirectionEstimate)
    (hs : PreciseSieve) : RecordConjectures :=
  records_of_windows (estimate_of_identity h) hg hs

end LatticeTriangles
end
