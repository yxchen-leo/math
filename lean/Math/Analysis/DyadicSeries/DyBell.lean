module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Analysis.DyadicSeries.DyAccuracy
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.IntervalCases

/-!
# Four derivatives of a product

The first four complete Bell polynomials majorize the product rule.
The moment bound on each finite grid controls their arguments, without
an infinite differentiation or a numerical differentiation step.
-/

@[expose] public section
noncomputable section
open Real Filter Finset Topology MeasureTheory
namespace MO94143.Dyadic.Correction

variable {x y : ℝ} {s k : ℕ}

def bell (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => a 1
  | 2 => a 2+(a 1)^2
  | 3 => a 3+3*a 1*a 2+(a 1)^3
  | 4 => a 4+4*a 3*a 1+3*(a 2)^2+6*a 2*(a 1)^2+(a 1)^4
  | _ => 0

def partialMoments (k p : ℕ) := ∑ j ∈ range k, moment p (shrink 64 j)

def scaleBound (z : ℝ) (r : ℕ) := if r = 0 then 1 else moment r z

set_option maxHeartbeats 1500000 in
theorem bell_product (a b : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    {r : ℕ} (hr : r ≤ 4) :
    ∑ i ∈ range (r+1), r.choose i * bell a i * (if r-i = 0 then 1 else b (r-i))
      ≤ bell (a+b) r := by
  have ha₁ := ha 1
  have ha₂ := ha 2
  have ha₃ := ha 3
  have hb₁ := hb 1
  have hb₂ := hb 2
  have hb₃ := hb 3
  interval_cases r <;>
    norm_num [sum_range_succ,bell,Nat.choose] <;>
    rw [← sub_nonneg] <;> ring_nf <;> positivity

theorem partial_nonneg (k p : ℕ) : 0 ≤ partialMoments k p :=
  sum_nonneg fun i _ => (moment_pos (shrink_pos (by norm_num) i) p).le

theorem partial_le (k p : ℕ) : partialMoments k (p+1) ≤ momentCap p := by
  have h := moment_shrink (by norm_num : (0:ℝ) < 64) p
  exact (h.1.sum_le_tsum (range k) (fun i _ =>
    (moment_pos (shrink_pos (by norm_num) i) _).le)).trans h.2

theorem bell_step (k : ℕ) {r : ℕ} (hr : r ≤ 4) :
    ∑ i ∈ range (r+1), r.choose i * bell (partialMoments k) i *
      scaleBound (shrink 64 k) (r-i) ≤ bell (partialMoments (k+1)) r := by
  let b := fun p => moment p (shrink 64 k)
  have h : partialMoments (k+1) = partialMoments k + b := by
    funext p
    exact sum_range_succ _ k
  rw [h]
  exact bell_product _ _ (partial_nonneg k) (fun i =>
    (moment_pos (shrink_pos (by norm_num) k) i).le) hr

theorem bell_four (k : ℕ) : bell (partialMoments k) 4 ≤ 384 := by
  have h₁ := partial_le k 0
  have h₂ := partial_le k 1
  have h₃ := partial_le k 2
  have h₄ := partial_le k 3
  have hp := partial_nonneg k 1
  have hq := partial_nonneg k 2
  have ht := partial_nonneg k 3
  norm_num [momentCap,Nat.factorial] at h₁ h₂ h₃ h₄
  rw [bell]
  calc
    _ ≤ (96:ℝ)+4*16*2+3*4^2+6*4*2^2+2^4 := by gcongr
    _ = 384 := by norm_num

end MO94143.Dyadic.Correction
