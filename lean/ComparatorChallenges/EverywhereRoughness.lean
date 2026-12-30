module

public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Abel
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# Independent statements for MathOverflow 350221 and the interpolation theorems

The definitions of the scalar test are from the formalization by @deepqntm.
The challenge is separate from all solution modules.
-/

namespace OMA.S_mo_350221

open MeasureTheory Filter Topology

noncomputable def rem (f : ℝ → ℝ) (p h : ℝ) : ℝ := f (p + h) - f p - deriv f p * h

noncomputable def window (f : ℝ → ℝ) (p e : ℝ) : ℝ :=
  sSup {d : ℝ | 0 < d ∧ d < min p (1 - p) ∧
    ∀ x : ℝ, 0 < |x - p| → |x - p| < d → |rem f p (x - p)| < e * |x - p|}

noncomputable def ratio (f : ℝ → ℝ) (p e : ℝ) : ℝ :=
  1 / (2 * e * window f p e) *
    ∫ y in Set.Icc (p - window f p e) (p + window f p e), |rem f p (y - p) / (y - p)|

noncomputable def roughness (f : ℝ → ℝ) (p : ℝ) : ℝ :=
  limsup (fun e : ℝ => ratio f p e) (𝓝[>] 0)

end OMA.S_mo_350221

open Filter Topology Set MeasureTheory
open scoped ZeroAtInfty
noncomputable section
namespace Rough

abbrev SegmentSlope := C(↥(Icc (0:ℝ) 1), ℝ)

open OMA.S_mo_350221

abbrev Slope := BoundedContinuousFunction ℝ ℝ

def primitive (g : Slope) (x : ℝ) := ∫ t in (0:ℝ)..x, g t

def pad (l : SegmentSlope) : Slope :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => l (Set.projIcc 0 1 zero_le_one x),l.continuous.comp continuous_projIcc⟩
    (‖l‖ + ‖l‖) (fun x y => by
      rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans (add_le_add (l.norm_coe_le_norm _) (l.norm_coe_le_norm _)))

theorem problem_350221 :
    ∃ f : ℝ → ℝ, DifferentiableOn ℝ f (Set.Icc 0 1) ∧
      ∀ p ∈ Set.Ioo (0 : ℝ) 1, roughness f p = 1 := by
  sorry

theorem segment_sigmaCompact (K : ℕ → Set SegmentSlope) (hc : ∀ n, IsCompact (K n)) :
    ∃ V : ℕ → Set SegmentSlope, (∀ n, IsOpen (V n)) ∧ Dense (⋂ n, V n) ∧
      ∀ l ∈ ⋂ n, V n, ContDiff ℝ 1 (primitive (pad l)) ∧
      (∀ x : ↥(Icc (0:ℝ) 1), deriv (primitive (pad l)) x = l x) ∧
      (∀ f : ℝ → ℝ, Differentiable ℝ f →
        (∃ v ∈ ⋃ n, K n, ∀ x : ↥(Icc (0:ℝ) 1), deriv f x = v x) →
        ∀ p ∈ Ioo (0:ℝ) 1, roughness (primitive (pad l) + f) p = 1) := by
  sorry

namespace Interpolate

abbrev I01 := ↥(Icc (0:ℝ) 1)

abbrev NullSpace := ℕ →C₀ ℝ

def integrate (v : SegmentSlope) := primitive (pad v)

/-- No condition on the prescribed derivative data besides convergence is
needed, even with simultaneous perturbations by a fixed σ-compact family. -/
theorem samples_iff (a : ℕ → ℝ) (b M : ℝ) (hM : ∀ n, |a n| ≤ M)
    (K : ℕ → Set SegmentSlope) (hc : ∀ n, IsCompact (K n)) :
    Tendsto a atTop (𝓝 b) ↔
      ∀ δ : ℝ, 0 < δ → ∃ G : ℝ → ℝ, ContDiff ℝ 1 G ∧ deriv G 0 = b ∧
        (∀ n, deriv G ((1/2:ℝ)^(n+1)) = a n) ∧ (∀ x : ℝ, |deriv G x| < M + δ) ∧
        (∀ p ∈ Ioo (0:ℝ) 1, roughness G p = 1) ∧
        ∀ f : ℝ → ℝ, Differentiable ℝ f →
          (∃ v ∈ ⋃ n, K n, ∀ x : I01, deriv f x = v x) →
            ∀ p ∈ Ioo (0:ℝ) 1, roughness (G+f) p = 1 := by
  sorry

/-- A projection with an explicit sampling formula, including its operator norm bound. -/
theorem complemented_samples (K : ℕ → Set SegmentSlope) (hc : ∀ n, IsCompact (K n))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (z : I01) (d : ℕ → I01) (T : NullSpace →L[ℝ] SegmentSlope)
      (S : SegmentSlope →L[ℝ] NullSpace) (P : SegmentSlope →L[ℝ] SegmentSlope),
      (z : ℝ) = 0 ∧ (∀ n, (d n : ℝ) = (1/2:ℝ)^(n+1)) ∧
      (∀ v n, S v n = v (d n) - v z) ∧ ‖S‖ ≤ 2 ∧ P = T.comp S ∧
      (∀ a : NullSpace, T a z = 0 ∧ (∀ n, T a (d n) = a n) ∧
        ‖a‖ ≤ ‖T a‖ ∧ ‖T a‖ ≤ (1+ε) * ‖a‖) ∧
      Function.LeftInverse S T ∧ IsClosedEmbedding T ∧ IsClosed (range T) ∧
      range (P) = range T ∧
      (∀ v, P (P v) = P v) ∧
      ‖P‖ ≤ 2 * (1+ε) ∧
      ∀ a : NullSpace, a ≠ 0 → ContDiff ℝ 1 (integrate (T a)) ∧
        (∀ x : I01, deriv (integrate (T a)) x = T a x) ∧
        (∀ p ∈ Ioo (0:ℝ) 1, roughness (integrate (T a)) p = 1) ∧
        ∀ f : ℝ → ℝ, Differentiable ℝ f →
          (∃ v ∈ ⋃ n, K n, ∀ x : I01, deriv f x = v x) →
            ∀ p ∈ Ioo (0:ℝ) 1, roughness (integrate (T a)+f) p = 1 := by
  sorry

end Interpolate
end Rough
end
