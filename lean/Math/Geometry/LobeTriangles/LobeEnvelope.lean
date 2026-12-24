module

public import Math.Geometry.LobeTriangles.LobeHessian

/-!
# The envelope correction

At a contact the first derivative of log width needs only its parameter
partial. In the second derivative the motion of the contact contributes
a nonpositive term, the negative square divided by the spatial curvature.
-/

@[expose] public section
noncomputable section
namespace Lobe.Fixed.Curvature
open Set Real Filter
open scoped Topology

variable {b d u x : ℝ}

def logWidth (b d : ℝ) := height b d (root b d)
def correction (b d u : ℝ) := DD b d u - UD b d u ^ 2 / UU b d u

private lemma near_shape (h : Regular b d) :
    ContinuousAt (fun t : ℝ × ℝ => shape b t.1 t.2) (d,root b d) := by
  have hb := h.step.1
  have hp := base_pos h.step (root_spec h).1.2.le
  unfold shape wave phi base
  unfold base at hp
  fun_prop (disch := simp only; first | exact hb.ne' | exact hp.ne' | positivity)

theorem first_width (h : Regular b d) :
    HasDerivAt (logWidth b) (LD b d (root b d)) d := by
  obtain ⟨hu,_,hp,h₀,_⟩ := at_root h
  have hv := h.step.1.trans h.degree
  have hg : ∀ᶠ e in 𝓝 d, ∀ z ∈ Ioo (0:ℝ) 1, HasDerivAt (height b e) (LU b e z) z := by
    filter_upwards [lt_mem_nhds hv] with e he z hz
    exact du h.step hz (range_shape h.step (le_of_lt he) hz).2
  have hc : ContinuousAt (fun t : ℝ × ℝ => LU b t.1 t.2) (d,root b d) := by
    have hp' := sub_pos.mpr hp.2
    have hs := near_shape h
    have hb := h.step.1
    have hf := base_pos h.step (root_spec h).1.2.le
    have htest : ContinuousAt (fun t : ℝ × ℝ => contact b t.1 t.2) (d,root b d) := by
      unfold contact shape rate wave phi base
      unfold base at hf
      fun_prop (disch := simp only; first | exact hb.ne' | exact hf.ne' | positivity)
    unfold LU
    fun_prop (disch := simp only; positivity)
  have he := derivative_along (derivative_root h) (root_spec h).1 hg hc (dd hp.2)
  rw [h₀,zero_mul,add_zero] at he
  exact he

theorem second_width (h : Regular b d) :
    HasDerivAt (deriv (logWidth b)) (correction b d (root b d)) d := by
  obtain ⟨hu,_,hp,_,_⟩ := at_root h
  have hv := h.step.1.trans h.degree
  have hg : ∀ᶠ e in 𝓝 d, ∀ z ∈ Ioo (0:ℝ) 1, HasDerivAt (LD b e) (mixed b e z) z := by
    filter_upwards [lt_mem_nhds hv] with e he z hz
    exact mixed_u h.step hz (range_shape h.step (le_of_lt he) hz).2
  have hc : ContinuousAt (fun t : ℝ × ℝ => mixed b t.1 t.2) (d,root b d) := by
    have hp' := sub_pos.mpr hp.2
    have hs := near_shape h
    have hb := h.step.1
    have hf := base_pos h.step (root_spec h).1.2.le
    unfold mixed odds rate wave phi base
    unfold base at hf
    fun_prop (disch := simp only; first | exact hb.ne' | exact hf.ne' | positivity)
  have he := derivative_along (velocity h) (root_spec h).1 hg hc (dd2 hp.2)
  have heq : deriv (logWidth b) =ᶠ[𝓝 d] fun e => LD b e (root b e) := by
    filter_upwards [regular_near h] with e he using (first_width he).deriv
  refine (he.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [mixed_eq hu hp.2 (root_spec h).2.1, correction]
  ring

theorem partial_values (h : Regular b d) :
    let u := root b d
    deriv (height b d) u = 0 ∧
    0 < deriv (deriv (height b d)) u ∧
    deriv (deriv (height b d)) u = UU b d u ∧
    deriv (LD b d) u = UD b d u ∧
    deriv (fun e => LD b e u) d = DD b d u := by
  obtain ⟨hu,_,hp,h₀,h₁⟩ := at_root h
  have hr := (root_spec h).1
  have hz := (root_spec h).2.1
  have eq : deriv (height b d) =ᶠ[𝓝 (root b d)] LU b d := by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with x hx
    exact (du h.step hx (range_shape h.step (h.step.1.trans h.degree).le hx).2).deriv
  have h₂ := ((du2 h.step hr hp.2 hz).congr_of_eventuallyEq eq).deriv
  exact ⟨eq.self_of_nhds.trans h₀, h₂.symm ▸ h₁,h₂,
    (mixed_u h.step hr hp.2).deriv.trans (mixed_eq hu hp.2 hz), (dd2 hp.2).deriv⟩

end Lobe.Fixed.Curvature
end
