module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Analysis.DyadicSeries.DyRolle

/-!
# Cubic endpoint data and a fourth-order correction

The leading term of the correction is c. Its value and derivative
vanish at both endpoints, so subtracting it preserves the endpoint
conditions. The polynomial is written in powers of y - a.
-/

@[expose] public section
noncomputable section
open Real Filter Finset Topology MeasureTheory
namespace MO94143.Dyadic.Correction

variable {x y : ℝ} {s k : ℕ}

variable {a b : ℝ} {f : ℝ → ℝ}

def poly (a A B C D E y : ℝ) :=
  A+B*(y-a)+C*(y-a)^2+D*(y-a)^3+E*(y-a)^4

theorem poly_derivative (a A B C D E : ℝ) :
    deriv (poly a A B C D E) = poly a B (2*C) (3*D) (4*E) 0 := by
  funext y
  have h := (hasDerivAt_id' y).sub_const a
  have ht := (((((hasDerivAt_const y A).add (h.const_mul B)).add
    ((h.pow 2).const_mul C)).add ((h.pow 3).const_mul D)).add
    ((h.pow 4).const_mul E))
  exact ht.deriv.trans (by simp only [poly];ring)

theorem poly_four (a A B C D E y : ℝ) :
    iteratedDeriv 4 (poly a A B C D E) y = 24*E := by
  rw [iteratedDeriv_succ',poly_derivative,iteratedDeriv_succ',poly_derivative,
    iteratedDeriv_succ',poly_derivative,iteratedDeriv_succ',poly_derivative,iteratedDeriv_zero]
  unfold poly
  ring

def bridgeCurve (a b A B P Q c : ℝ) :=
  let w := b-a
  poly a A P ((3*(B-A)-w*(2*P+Q))/w^2+c*w^2)
    ((2*(A-B)+w*(P+Q))/w^3-2*c*w) c

theorem bridge_four (a b A B P Q c t : ℝ) :
    iteratedDeriv 4 (bridgeCurve a b A B P Q c) t = 24*c :=
  poly_four _ _ _ _ _ _ _

theorem bridge_smooth (a b A B P Q c t : ℝ) :
    ContDiffAt ℝ 4 (bridgeCurve a b A B P Q c) t := by
  unfold bridgeCurve poly
  fun_prop

theorem bridge_ends (hab : a < b) (A B P Q c : ℝ) :
    let g := bridgeCurve a b A B P Q c
    g a = A ∧ g b = B ∧ deriv g a = P ∧ deriv g b = Q := by
  have h : b-a ≠ 0 := (sub_pos.mpr hab).ne'
  simp only [bridgeCurve,poly_derivative]
  unfold poly
  refine ⟨by ring,?_,by ring,?_⟩ <;> field_simp <;> ring

theorem bridge_delta (a b A B P Q c y : ℝ) :
    bridgeCurve a b A B P Q c y =
      bridgeCurve a b A B P Q 0 y + c*(y-a)^2*(y-b)^2 := by
  simp only [bridgeCurve,poly]
  ring
end MO94143.Dyadic.Correction
