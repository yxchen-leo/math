module

public import Math.Geometry.LobeTriangles.LobeRoot
public import Math.Geometry.LobeTriangles.MovingGraph

/-!
# Motion of the polynomial contact

Every admissible parameter has a neighborhood on which the contact is
uniquely specified by opposite signs. This proves continuity before
differentiating the contact equation.
-/

@[expose] public section
noncomputable section
namespace Lobe.Fixed.Curvature
open Set Real Filter
open scoped Topology

variable {b d u x : ℝ}

def root (b d : ℝ) : ℝ := by
  classical
  exact if h : Regular b d then Classical.choose (peak_test h) else 0

theorem root_spec (h : Regular b d) :
    root b d ∈ Ioo (0:ℝ) 1 ∧ contact b d (root b d) = 0 ∧ 0 < quad b d (root b d) ∧
    (∀ x ∈ Ioo (0:ℝ) (root b d), 0 < contact b d x) ∧
    (∀ x ∈ Ioc (root b d) (1:ℝ), contact b d x < 0) := by
  rw [root, dite_eq_left h]
  exact Classical.choose_spec (peak_test h)

theorem identifies (h : Regular b d) (hu : u ∈ Ioo (0:ℝ) 1) (hz : contact b d u = 0) :
    u = root b d := by
  obtain ⟨_,_,_,hl,hr⟩ := root_spec h
  rcases lt_trichotomy u (root b d) with hs|hs|hs
  · exact False.elim ((hl u ⟨hu.1,hs⟩).ne' hz)
  · exact hs
  exact False.elim ((hr u ⟨hs,hu.2.le⟩).ne hz)

theorem regular_near (h : Regular b d) : ∀ᶠ e in 𝓝 d, Regular b e := by
  have hc : ContinuousAt (fun e => 2*wave b e 1) d := by unfold wave; fun_prop
  have he : ContinuousAt (fun e : ℝ => 4*e) d := by fun_prop
  filter_upwards [lt_mem_nhds h.degree, he.eventually (lt_mem_nhds h.inward),
    hc.eventually (gt_mem_nhds h.rim)] with e h₁ h₂ h₃
  exact ⟨h.step,h₁,h₂,h₃⟩

theorem continuous_root (h : Regular b d) : ContinuousAt (root b) d := by
  have hc (x : ℝ) (hx : x ≤ 1) : ContinuousAt (fun e => contact b e x) d := by
    have hp := base_pos h.step hx
    unfold contact shape rate wave
    fun_prop (disch := positivity)
  obtain ⟨hu,_,_,hl,hr⟩ := root_spec h
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro x hx
    by_cases ha : 0 < x
    · have ht := (hc x (hx.trans hu.2).le).eventually (lt_mem_nhds (hl x ⟨ha,hx⟩))
      filter_upwards [regular_near h, ht] with e he he'
      obtain ⟨_,h₀,_,_,hn⟩ := root_spec he
      rcases lt_trichotomy x (root b e) with h₁|h₁|h₁
      · exact h₁
      · exact False.elim (he'.ne' (h₁.symm ▸ h₀))
      exact False.elim ((hn x ⟨h₁,(hx.trans hu.2).le⟩).not_ge he'.le)
    filter_upwards [regular_near h] with e he
    exact (le_of_not_gt ha).trans_lt (root_spec he).1.1
  intro x hx
  by_cases ha : x ≤ 1
  · have ht := (hc x ha).eventually (gt_mem_nhds (hr x ⟨hx,ha⟩))
    filter_upwards [regular_near h, ht] with e he he'
    obtain ⟨_,h₀,_,hp,_⟩ := root_spec he
    rcases lt_trichotomy x (root b e) with h₁|h₁|h₁
    · exact False.elim ((hp x ⟨hu.1.trans hx,h₁⟩).not_ge he'.le)
    · exact False.elim (he'.ne (h₁.symm ▸ h₀))
    exact h₁
  filter_upwards [regular_near h] with e he
  exact (root_spec he).1.2.trans (lt_of_not_ge ha)

def testU (b d u : ℝ) := -quad b d u / (base b u)^2 * wave b d u
def testD (b d u : ℝ) :=
  -phi b u*(1+contact b d u) + 2*u*shape b d u/base b u

theorem parameter_wave (b d u : ℝ) :
    HasDerivAt (fun e => wave b e u) (-phi b u*wave b d u) d := by
  convert ((hasDerivAt_id' d).neg.mul_const (phi b u)).exp using 1
  · rfl
  simp only [wave,Pi.neg_apply]
  ring

theorem parameter_test (b d u : ℝ) :
    HasDerivAt (fun e => contact b e u) (testD b d u) d := by
  have hw := parameter_wave b d u
  have hr := (((hasDerivAt_id' d).mul_const (1-u)).div_const (base b u)).const_add 1
  convert ((hw.const_mul (1-u)).sub_const 1).add ((hr.const_mul (2*u)).mul hw) using 1
  · rfl
  simp only [testD,contact,shape,rate]
  ring

theorem negative_test (h : Regular b d) : testU b d (root b d) < 0 := by
  obtain ⟨hu,_,hq,_⟩ := root_spec h
  exact mul_neg_of_neg_of_pos
    (div_neg_of_neg_of_pos (neg_neg_of_pos hq) (sq_pos_of_pos (base_pos h.step hu.2.le)))
    (positive_wave _ _ _)

theorem derivative_root (h : Regular b d) :
    HasDerivAt (root b) (-testD b d (root b d) / testU b d (root b d)) d := by
  have hr := (root_spec h).1
  refine derivative_of_root (f := contact b) (g := testU b) (continuous_root h)
    hr (Eventually.of_forall fun e _ hz => derivative_test h.step hz.2.le e) ?_
    (parameter_test b d (root b d)) (negative_test h).ne ?_
  · have hp := base_pos h.step hr.2.le
    have hb := h.step.1
    unfold testU quad wave phi base
    unfold base at hp
    fun_prop (disch := simp only; first | exact hb.ne' | exact hp.ne' | positivity)
  filter_upwards [regular_near h] with e he using (root_spec he).2.1

end Lobe.Fixed.Curvature
end
