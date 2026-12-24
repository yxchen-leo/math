module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.WindowPreimage

/-!
# The marked identity for actual grid triangles

Every mark is first reduced by the common split factor, then counted
by inclusion-exclusion. The directions are explicit functions of the
two squarefree divisors. The correction term counts all the uncharged
labels with the single exception proved in MissingLabel.
-/

@[expose] public section
namespace LatticeTriangles.Marks
open Finset Primitive Real Weight Squares Inversion
open scoped Classical
set_option autoImplicit false
variable {n f : ℕ}

noncomputable def directions : Turns := fun u v => phase (twist u v)

theorem adjusted_labels (hn : 3 ≤ n) : adjusted n = (labels n).card := by
  have h := exact_label_count hn
  rw [free_correction (by omega : 0 < n)] at h
  rw [adjusted,← h,Nat.add_sub_cancel]

theorem reduced_window_count (hn : 0 < n) (hf : f ∣ splitPart (2*n)) :
    (((window n f).filter Regular).card:ℝ) / 4 =
      ∑ u ∈ (2*n/f).divisors, ∑ v ∈ (2*n/f/u).divisors,
        ∑ g ∈ (2*n/f/u/v).divisors, (term directions f u v g).count n := by
  have hd := quotient_pos (by omega : 0 < 2*n) (hf.trans (split_dvd (by omega)))
  let B := fun u v : ℕ =>
    ∑ g ∈ (2*n/f/u/v).divisors, markedBlock n f (u*v) g (directions u v)
  have hb : ∀ u ∈ (2*n/f).divisors, ∀ v ∈ (2*n/f/u).divisors,
      signed u ≠ 0 → signed v ≠ 0 →
        (((window n f).filter (Divides (twist u v))).card:ℝ) / 4 = B u v := by
    intro u hu v hv h₁ h₂
    have he := twist_norm h₁ h₂
    have h : N (twist u v) ∣ 2*n/f := by
      rw [he]
      exact Nat.mul_dvd_of_dvd_div (Nat.dvd_of_mem_divisors hu) (Nat.dvd_of_mem_divisors hv)
    rw [window_multiples hn hf h,he]
    simp only [B,directions,Nat.div_div_eq_div_mul,mul_assoc]
  rw [regular_weight hd (fun _ hx => window_index hn hf hx) B hb]
  simp only [B,mul_sum,WindowTerm.count,term,Int.cast_mul,cast_muSplit,mul_assoc]

theorem marked_expansion (hn : 0 < n) : ((labels n).card:ℝ) = expanded directions n := by
  have hd : 0 < 2*n := by omega
  change (((marked n).image tag).card:ℝ) = _
  rw [weighted_reduced hd (fun _ h => ((mem_marked hn).mp h).2.1) (window_preimage hn),
    expanded,total]
  exact sum_congr rfl fun _ hf => reduced_window_count hn (Nat.dvd_of_mem_divisors hf)

theorem grid_identity : MarkedIdentity := by
  intro n hn
  exact ⟨directions,by rw [adjusted_labels hn,marked_expansion (by omega)]⟩

theorem marked_estimate : MarkedEstimate splitArea := estimate_of_identity grid_identity

end LatticeTriangles.Marks

namespace LatticeTriangles
open OMA.S_oeis_a372916
theorem records_of_directions (hg : DirectionEstimate) (hs : PreciseSieve) :
    RecordConjectures :=
  records_of_identity Marks.grid_identity hg hs

end LatticeTriangles
end
