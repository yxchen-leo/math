module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Combinatorics.DyadicFourCycles.PolygonTable
public import Math.Combinatorics.DyadicFourCycles.TerminalWidth
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Chords of the regular polygon

We use the complex plane as a two-dimensional real inner product space.
The forward steps start at all natural indices, including steps across
the cut at vertex zero.
-/

@[expose] public section
noncomputable section
open scoped CycleComparison.Numerals RealInnerProductSpace
open Real Set MeasureTheory ProbabilityTheory
namespace CycleComparison.Polygon
set_option autoImplicit false
variable {m r : ℕ}

/-- The angle of one edge at the centre of a regular polygon with 2m vertices. -/
def angle (m : ℕ) : ℝ := π / m

/-- Counterclockwise enumeration on the unit circle, starting at one. -/
def vertex (m j : ℕ) : ℂ := Complex.exp ((↑((j:ℝ) * angle m) : ℂ) * Complex.I)

theorem vertex_add (m k j : ℕ) :
    vertex m (k+j) = vertex m k * vertex m j := by
  simp only [vertex,Nat.cast_add,add_mul,Complex.ofReal_add,Complex.exp_add]

theorem unit_vertex (m j : ℕ) : ‖vertex m j‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem vertex_view (m j : ℕ) :
    vertex m j = ↑(Real.cos (j * angle m)) + ↑(Real.sin (j * angle m)) * Complex.I := by
  rw [vertex,Complex.exp_mul_I,Complex.ofReal_cos,Complex.ofReal_sin]

theorem angle_bounds (hm : 2 ≤ m) : 0 < angle m ∧ angle m < π := by
  have h : 1 < (m:ℝ) := by exact_mod_cast show 1 < m by omega
  unfold angle
  exact ⟨by positivity, div_lt_self pi_pos h⟩

theorem half_turn (hm : 2 ≤ m) : (m:ℝ) * angle m = π := by
  have h : 0 < (m:ℝ) := by exact_mod_cast show 0 < m by omega
  unfold angle
  field_simp

theorem opposite (hm : 2 ≤ m) (i : ℕ) : vertex m (i+m) = -vertex m i := by
  have hh : vertex m m = -1 := by
    rw [vertex,half_turn hm,Complex.exp_pi_mul_I]
  rw [vertex_add,hh,mul_neg_one]

theorem periodic (hm : 2 ≤ m) (i : ℕ) : vertex m (i+2*m) = vertex m i := by
  rw [two_mul,← add_assoc,opposite hm,opposite hm,neg_neg]

theorem half_angle (hm : 2 ≤ m) (hr : r ≤ m) :
    0 ≤ (r:ℝ)*π/(2*m) ∧ (r:ℝ)*π/(2*m) ≤ π/2 := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast show 0 < m by omega
  have hr' : (r:ℝ) ≤ m := by exact_mod_cast hr
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [mul_le_mul_of_nonneg_right hr' pi_pos.le]

/-- The length depends only on the circular displacement. -/
theorem chord (hm : 2 ≤ m) (i : ℕ) (hr : r ≤ m) :
    ‖vertex m (i+r) - vertex m i‖ = 2 * Real.sin (r*π/(2*m)) := by
  rw [vertex_add,← mul_sub_one,norm_mul,unit_vertex,one_mul]
  let t := (r:ℝ)*π/(2*m)
  have h₁ : (r:ℝ)*angle m = 2*t := by
    unfold t angle
    ring
  have h₂ : 0 ≤ Real.sin t :=
    Real.sin_nonneg_of_nonneg_of_le_pi (half_angle hm hr).1
      ((half_angle hm hr).2.trans (by linarith [pi_pos]))
  have hr₁ : (vertex m r).re = Real.cos (2*t) := by
    rw [vertex_view,h₁]
    simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_I_re,Complex.ofReal_im,neg_zero,add_zero]
  have hs : ‖vertex m r - 1‖^2 = (2 * Real.sin t)^2 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_sub,
      Complex.normSq_eq_norm_sq,unit_vertex]
    simp only [map_one,mul_one,hr₁,Real.cos_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq t]
  exact (sq_eq_sq₀ (norm_nonneg _) (by change (0:ℝ) ≤ 2 * Real.sin t; positivity)).mp hs

/-- The step bound is attained, including when steps cross the cut. -/
theorem wire_bound (hm : 2 ≤ m) (hr : r ≤ m) :
    (∀ i j : ℕ, i ≤ j → j ≤ i+r →
      ‖vertex m j - vertex m i‖ ≤ 2 * Real.sin (r*π/(2*m))) ∧
    ∃ i j : ℕ, i ≤ j ∧ j ≤ i+r ∧
      ‖vertex m j - vertex m i‖ = 2 * Real.sin (r*π/(2*m)) := by
  constructor
  · intro i j hij hir
    let l := j-i
    have hl : l ≤ r := by unfold l; omega
    have hj : j = i+l := by unfold l; omega
    rw [hj,chord hm i (hl.trans hr)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine Real.sin_le_sin_of_le_of_le_pi_div_two
      (le_trans (by linarith [pi_pos]) (half_angle hm (hl.trans hr)).1) (half_angle hm hr).2 ?_
    gcongr
  · exact ⟨0,0+r,Nat.zero_le _,le_rfl,chord hm 0 hr⟩

theorem opposite_demand (hm : 2 ≤ m) :
    ∑ i ∈ Finset.range m, ‖vertex m i - vertex m (i+m)‖ = (2:ℝ)*m := by
  have hh (i : ℕ) : ‖vertex m i - vertex m (i+m)‖ = 2 := by
    rw [opposite hm,sub_neg_eq_add,← two_smul ℝ,norm_smul,unit_vertex]
    norm_num
  simp only [hh, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

end CycleComparison.Polygon
end
