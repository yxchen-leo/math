module

public import Math.Geometry.LobeTriangles.WidthDerivative

/-!
# The sign of the optimal ratio's derivative

The difference of the two logarithmic rates factors into the distance
between the squared contact and the moment quotient, times a positive term.
-/

@[expose] public section
noncomputable section

namespace Lobe.Dual.Profile.Moving
open Real Filter Set
open scoped Topology

def multiplier (d : ℝ) :=
  best d / (2 * (1+d*(1-q d)) * (1+d*(1-posSq d)))

private lemma positive {d : ℝ} (hd : log 2 < d) :
    0 < 1+d*(1-q d) ∧ 0 < 1+d*(1-posSq d) := by
  have dp := (Real.log_pos (by norm_num : (1:ℝ)<2)).trans hd
  have hx := sub_pos.mpr (q1 d)
  have hu : 0 < 1-posSq d := by unfold posSq; nlinarith [(inside hd).1, (inside hd).2]
  constructor <;> positivity

theorem multiplier_pos {d : ℝ} (hd : log 2 < d) : 0 < multiplier d := by
  have dp := (Real.log_pos (by norm_num : (1:ℝ)<2)).trans hd
  obtain ⟨h₁,h₂⟩ := positive hd
  rw [multiplier, best_eq dp.le]
  exact div_pos (div_pos (width_pos dp.le) (den_pos _)) (by positivity)

private lemma simplify_ratio (d x y w j : ℝ)
    (hj : 0 < j) (hx : 0 < 1 + d*(1-x)) (hy : 0 < 1 + d*(1-y)) :
    (-w * beta d y * j - w * (-j * beta d x)) / j^2 =
      w/j / (2 * (1 + d*(1-x)) * (1 + d*(1-y))) * (y-x) := by
  have he : (1-x) * (1+d*(1-y)) - (1-y) * (1+d*(1-x)) = y-x := by ring
  unfold beta
  generalize 1 + d*(1-x) = a at *
  generalize 1 + d*(1-y) = b at *
  rw [← he]
  field_simp
  ring

theorem best_derivative {d : ℝ} (hd : log 2 < d) :
    HasDerivAt best (multiplier d * (posSq d - q d)) d := by
  have dp := (Real.log_pos (by norm_num : (1:ℝ)<2)).trans hd
  have hp := den_pos d
  have eq : best =ᶠ[𝓝 d] (fun e => width e / normJ e) := by
    filter_upwards [lt_mem_nhds dp] with e he using best_eq (le_of_lt he)
  have hh := (width_derivative hd).div (dJ d) hp.ne'
  refine (hh.congr_of_eventuallyEq eq).congr_deriv ?_
  obtain ⟨h₁,h₂⟩ := positive hd
  have he : zed d = beta d (q d) := by
    rw [zed, num_eq, den_eq]
    exact (moment_rate dp.le).2
  rw [multiplier, best_eq dp.le, he]
  exact simplify_ratio d (q d) (posSq d) (width d) (normJ d) hp h₁ h₂

theorem test {d : ℝ} (hd : log 2 < d) :
    (0 < Ψ d ↔ q d < posSq d) ∧ (Ψ d = 0 ↔ q d = posSq d) ∧
    (Ψ d < 0 ↔ posSq d < q d) := by
  rw [← Fq]
  rcases lt_trichotomy (q d) (posSq d) with h|h|h
  · have he := left_sign hd.le (qp d) h
    exact ⟨iff_of_true he h, iff_of_false he.ne' h.ne, iff_of_false he.not_gt h.not_gt⟩
  · rw [h, vanishes hd.le]
    simp
  have he := right_sign hd.le h
  exact ⟨iff_of_false he.not_gt h.not_gt, iff_of_false he.ne h.ne', iff_of_true he h⟩

theorem three_signs {d : ℝ} (hd : log 2 < d) :
    (0 < deriv best d ↔ 0 < Ψ d) ∧
    (deriv best d = 0 ↔ Ψ d = 0) ∧ (deriv best d < 0 ↔ Ψ d < 0) := by
  have hp := multiplier_pos hd
  rw [(best_derivative hd).deriv]
  obtain ⟨h₁,h₂,h₃⟩ := test hd
  rw [h₁, h₂, h₃, mul_pos_iff_of_pos_left hp, sub_pos, mul_eq_zero, sub_eq_zero]
  refine ⟨Iff.rfl, ?_, ?_⟩
  · simp only [hp.ne', false_or, eq_comm]
  rw [← mul_zero (multiplier d), mul_lt_mul_iff_right₀ hp, sub_neg]

theorem stationary {d : ℝ} (hd : log 2 < d) :
    deriv best d = 0 ↔ d = D.v :=
  (three_signs hd).2.1.trans (unique ((Real.log_pos (by norm_num : (1:ℝ)<2)).trans hd).le)

end Lobe.Dual.Profile.Moving
end
