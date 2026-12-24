module

public import Math.Geometry.LobeTriangles.Maximum

/-!
# Continuity of the point of contact

To the left and right of the positive root the chord inequality gives
strict, opposite signs. Testing at two fixed points traps every nearby
contact, including at the transition from the endpoint to the interior.
-/

@[expose] public section
noncomputable section

namespace Lobe.Dual.Profile.Moving
open Real Filter Set
open scoped Topology

def point (d : ℝ) : ℝ :=
  if hd : 0 ≤ d then Classical.choose (exists_peak hd) else 1

def posSq (d : ℝ) := point d ^ 2

theorem chosen {d : ℝ} (hd : 0 ≤ d) : Peak d (point d) := by
  rw [point, dite_eq_left hd]
  exact Classical.choose_spec (exists_peak hd)

theorem at_cutoff {d : ℝ} (hd : 0 ≤ d) (hl : d ≤ log 2) : point d = 1 :=
  small_end hd hl (chosen hd)

theorem inside {d : ℝ} (hd : log 2 < d) : point d ∈ Ioo (0 : ℝ) 1 := by
  have h := chosen ((Real.log_pos (by norm_num : (1:ℝ)<2)).trans hd).le
  exact ⟨h.1.1, interior hd h⟩

theorem vanishes {d : ℝ} (hd : log 2 ≤ d) : F d (posSq d) = 0 := by
  have dp := (Real.log_pos (by norm_num : (1:ℝ)<2)).trans_le hd
  rcases hd.eq_or_lt with h|h
  · subst d
    simp [posSq, at_cutoff dp.le le_rfl, F, Real.exp_log (by norm_num : (0:ℝ)<2)]
    norm_num
  exact (chosen dp.le).contact (inside h).2

theorem left_sign {d x : ℝ} (hd : log 2 ≤ d) (hx : 0 < x) (hs : x < posSq d) :
    0 < F d x := by
  have dp := (Real.log_pos (by norm_num : (1:ℝ)<2)).trans_le hd
  have h := chord_strict dp hx hs
  rw [vanishes hd, mul_zero] at h
  exact pos_of_mul_pos_right h (hx.trans hs).le

theorem right_sign {d x : ℝ} (hd : log 2 ≤ d) (hs : posSq d < x) : F d x < 0 := by
  have dp := (Real.log_pos (by norm_num : (1:ℝ)<2)).trans_le hd
  have h := chord_strict dp (show 0 < posSq d from sq_pos_of_pos (chosen dp.le).1.1) hs
  rw [vanishes hd, mul_zero] at h
  exact neg_of_mul_neg_right h (sq_nonneg _)

theorem continuous_sq {d : ℝ} (hd : log 2 ≤ d) : ContinuousAt posSq d := by
  have dp := (Real.log_pos (by norm_num : (1:ℝ)<2)).trans_le hd
  have hc (x : ℝ) : ContinuousAt (fun d => F d x) d := by unfold F; fun_prop
  have ne : ∀ᶠ e in 𝓝 d, 0 < e := lt_mem_nhds dp
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro x hx
    by_cases hp : 0 < x
    · have hr := (hc x).eventually (lt_mem_nhds (left_sign hd hp hx))
      filter_upwards [ne, hr] with e he h
      by_contra! hl
      have hm := chosen he.le
      have hx1 : x < 1 := hx.trans_le (by
        have hz := (chosen dp.le).1
        unfold posSq
        nlinarith [hz.1,hz.2])
      have ht : point e < 1 := by unfold posSq at hl; nlinarith
      have hi := chord he.le (sq_pos_of_pos hm.1.1) hl
      rw [hm.contact ht, mul_zero] at hi
      exact hi.not_gt (mul_pos (sq_pos_of_pos hm.1.1) h)
    filter_upwards [ne] with e he
    exact (le_of_not_gt hp).trans_lt (sq_pos_of_pos (chosen he.le).1.1)
  · intro x hx
    have hr := (hc x).eventually (gt_mem_nhds (right_sign hd hx))
    filter_upwards [ne, hr] with e he h
    by_contra! hl
    have hp := (sq_pos_of_pos (chosen dp.le).1.1).trans hx
    have hm := chosen he.le
    exact (mul_neg_of_pos_of_neg (sq_pos_of_pos hm.1.1) h).not_ge
      ((mul_nonneg hp.le hm.rise).trans (chord he.le hp hl))

theorem continuous_point {d : ℝ} (hd : log 2 ≤ d) : ContinuousAt point d := by
  have h : point = fun e => √(posSq e) := by
    funext e
    have h₁ : 0 ≤ point e := by
      by_cases he : 0 ≤ e
      · exact (chosen he).1.1.le
      simp [point, he]
    exact (Real.sqrt_sq h₁).symm
  rw [h]
  exact (continuous_sq hd).sqrt

end Lobe.Dual.Profile.Moving
end
