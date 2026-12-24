module

public import Math.Geometry.LobeTriangles.ContactSlope
public import Math.Geometry.LobeTriangles.ContactRatio

/-!
# A single contact through the transition

At the endpoint the chord bound suffices. Above the threshold the
positive contact is the unique sign change of the derivative test.
-/

@[expose] public section
noncomputable section

namespace Lobe.Dual.Profile.Moving
open Real Filter Set
open scoped Topology

theorem mild_contact {d : ℝ} (hd : 0 ≤ d) (hl : d ≤ log 2) :
    (∀ u ∈ Icc (0:ℝ) 1, 0 ≤ testB d u) ∧ point d = 1 ∧ width d = 1 := by
  refine ⟨?_, at_cutoff hd hl, small_width hd hl⟩
  intro u hu
  rcases hu.1.eq_or_lt with h|h
  · exact (show testB d u = 0 by rw [← h, (endpoints d).1]).ge
  have he := Real.exp_le_exp.mpr hl
  rw [Real.exp_log (by norm_num : (0:ℝ)<2)] at he
  have h₁ : 0 ≤ F d 1 := by simp only [F,mul_one]; linarith
  have hh := (mul_nonneg h.le h₁).trans (chord hd h hu.2)
  rw [one_mul] at hh
  rw [factored]
  exact mul_nonneg hh (Real.exp_pos _).le

theorem single_change {d : ℝ} (hd : log 2 < d) :
    posSq d ∈ Ioo (0:ℝ) 1 ∧ testB d (posSq d) = 0 ∧
    deriv (testB d) (posSq d) < 0 ∧
    (∀ u ∈ Ioo (0:ℝ) (posSq d), 0 < testB d u) ∧
    (∀ u ∈ Ioc (posSq d) 1, testB d u < 0) := by
  have h := inside hd
  have hr := contact_slope hd
  refine ⟨⟨sq_pos_of_pos h.1, ?_⟩, hr.1, hr.2, ?_, ?_⟩
  · unfold posSq
    nlinarith [h.1,h.2]
  · intro u hu
    rw [factored]
    exact mul_pos (left_sign hd.le hu.1 hu.2) (Real.exp_pos _)
  intro u hu
  rw [factored]
  exact mul_neg_of_neg_of_pos (right_sign hd.le hu.1) (Real.exp_pos _)

theorem unique_peak {d t : ℝ} (hd : 0 ≤ d) (ht : Peak d t) : t = point d := by
  rcases le_or_gt d (log 2) with h|h
  · rw [small_end hd h ht, at_cutoff hd h]
  have hv : t^2 ∈ Ioo (0:ℝ) 1 :=
    ⟨sq_pos_of_pos ht.1.1, by nlinarith [interior h ht,ht.1.1]⟩
  have he := (unique_contact h).unique ⟨hv, ht.contact (interior h ht)⟩
    ⟨(single_change h).1, vanishes h.le⟩
  unfold posSq at he
  nlinarith [ht.1.1, (inside h).1]

theorem psi_B (d : ℝ) : Ψ d = exp (z d) * testB d (q d) := by
  rw [factored, Fq, z, mul_left_comm, ← Real.exp_add, neg_mul, add_neg_cancel,
    Real.exp_zero, mul_one]

theorem width_at_contact {d : ℝ} (hd : 0 ≤ d) :
    width d = point d / (1-ker d (point d)) ∧
    (∀ x ∈ Ioc (0:ℝ) 1, width d ≤ x/(1-ker d x)) := by
  have hp := chosen hd
  refine ⟨(eq_div_iff (sub_pos.mpr (ker_bounds hd hp.1).2).ne').2 (width_eq hp hd), ?_⟩
  intro x hx
  have h := hp.2 x hx
  have hw := width_eq hp hd
  have hc := sub_pos.mpr (ker_bounds hd hx).2
  rw [g, g, div_le_div_iff₀ hx.1 hp.1.1] at h
  rw [le_div_iff₀ hc]
  have hh := den_pos d
  have hv := sub_pos.mpr (ker_bounds hd hp.1).2
  apply le_of_mul_le_mul_right _ (mul_pos hh hv)
  nth_rw 1 [← hw] at h
  linarith

end Lobe.Dual.Profile.Moving
end
