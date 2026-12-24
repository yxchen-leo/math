module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Differentiation along a continuous graph in an interval

A one-variable mean value argument gives a continuous coefficient
for increments in the second variable. The two applications are a
chain rule along a graph and differentiation of a simple zero.
-/

@[expose] public section
noncomputable section
namespace Lobe.Fixed.Curvature
open Set Real Filter
open scoped Topology

variable {b d u x : ℝ}

private lemma interval_change (f g : ℝ → ℝ)
    (h : ∀ z ∈ Ioo (0:ℝ) 1, HasDerivAt f (g z) z)
    {x y : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (hy : y ∈ Ioo (0:ℝ) 1) (hxy : x < y) :
    ∃ z ∈ Icc x y, f y - f x = g z * (y-x) := by
  have hr : ∀ z ∈ Icc x y, HasDerivAt f (g z) z :=
    fun z hz => h z ⟨hx.1.trans_le hz.1,hz.2.trans_lt hy.2⟩
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope f g hxy
    (fun t ht => (hr t ht).continuousAt.continuousWithinAt)
    (fun t ht => hr t ⟨ht.1.le,ht.2.le⟩)
  exact ⟨z,⟨hz.1.le,hz.2.le⟩,((eq_div_iff (sub_ne_zero.mpr hxy.ne')).mp he).symm⟩

private lemma slide {y : ℝ → ℝ} (hy : ContinuousAt y d) (hr : y d ∈ Ioo (0:ℝ) 1)
    {f g : ℝ → ℝ → ℝ} (hg : ∀ᶠ e in 𝓝 d, ∀ z ∈ Ioo (0:ℝ) 1, HasDerivAt (f e) (g e z) z)
    (hc : ContinuousAt (fun p : ℝ × ℝ => g p.1 p.2) (d, y d)) :
    ∃ a : ℝ → ℝ, Tendsto a (𝓝 d) (𝓝 (g d (y d))) ∧
      ∀ᶠ e in 𝓝 d, f e (y e) - f e (y d) = a e * (y e - y d) := by
  have h₀ (e : ℝ) : ∃ z ∈ Icc (min (y d) (y e)) (max (y d) (y e)),
      (∀ z ∈ Ioo (0:ℝ) 1, HasDerivAt (f e) (g e z) z) → y e ∈ Ioo (0:ℝ) 1 → f e (y e) - f e (y d) = g e z * (y e-y d) := by
    by_cases hgood : ∀ z ∈ Ioo (0:ℝ) 1, HasDerivAt (f e) (g e z) z
    case neg => exact ⟨y d,⟨min_le_left _ _,le_max_left _ _⟩,fun h => False.elim (hgood h)⟩
    by_cases he : y e ∈ Ioo (0:ℝ) 1
    · rcases lt_trichotomy (y d) (y e) with h|h|h
      · obtain ⟨z,hz,hh⟩ := interval_change (f e) (g e) hgood hr he h
        rw [min_eq_left h.le,max_eq_right h.le]
        exact ⟨z,hz,fun _ _ => hh⟩
      · exact ⟨y d,⟨min_le_left _ _,le_max_left _ _⟩,fun _ _ => by rw [h];ring⟩
      obtain ⟨z,hz,hh⟩ := interval_change (f e) (g e) hgood he hr h
      rw [min_eq_right h.le,max_eq_left h.le]
      exact ⟨z,hz,fun _ _ => by linarith⟩
    exact ⟨y d,⟨min_le_left _ _,le_max_left _ _⟩,fun _ h => False.elim (he h)⟩
  choose z hz hh using h₀
  have hm : Tendsto (fun e => min (y d) (y e)) (𝓝 d) (𝓝 (y d)) := by
    simpa only [min_self] using (tendsto_const_nhds (x := y d)).min hy.tendsto
  have hM : Tendsto (fun e => max (y d) (y e)) (𝓝 d) (𝓝 (y d)) := by
    simpa only [max_self] using (tendsto_const_nhds (x := y d)).max hy.tendsto
  have hz' : Tendsto z (𝓝 d) (𝓝 (y d)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hm hM (fun e => (hz e).1) (fun e => (hz e).2)
  have ht : Tendsto (fun e => (e,z e)) (𝓝 d) (𝓝 (d,y d)) := tendsto_id.prodMk_nhds hz'
  refine ⟨fun e => g e (z e),hc.tendsto.comp ht,?_⟩
  filter_upwards [hg, hy.eventually (Ioo_mem_nhds hr.1 hr.2)] with e hg' he using hh e hg' he

variable {y : ℝ → ℝ} {f g : ℝ → ℝ → ℝ} {p v : ℝ}

theorem derivative_along (hy : HasDerivAt y v d) (hr : y d ∈ Ioo (0:ℝ) 1)
    (hg : ∀ᶠ e in 𝓝 d, ∀ z ∈ Ioo (0:ℝ) 1, HasDerivAt (f e) (g e z) z)
    (hc : ContinuousAt (fun t : ℝ × ℝ => g t.1 t.2) (d, y d))
    (hp : HasDerivAt (fun e => f e (y d)) p d) :
    HasDerivAt (fun e => f e (y e)) (p + g d (y d)*v) d := by
  obtain ⟨a,ha,he⟩ := slide hy.continuousAt hr hg hc
  rw [hasDerivAt_iff_tendsto_slope] at hp hy ⊢
  refine (hp.add ((ha.mono_left nhdsWithin_le_nhds).mul hy)).congr' ?_
  filter_upwards [he.filter_mono nhdsWithin_le_nhds] with e h
  simp only [slope_def_field]
  rw [← mul_div_assoc, ← h, ← add_div]
  ring

theorem derivative_of_root (hy : ContinuousAt y d) (hr : y d ∈ Ioo (0:ℝ) 1)
    (hg : ∀ᶠ e in 𝓝 d, ∀ z ∈ Ioo (0:ℝ) 1, HasDerivAt (f e) (g e z) z)
    (hc : ContinuousAt (fun t : ℝ × ℝ => g t.1 t.2) (d, y d))
    (hp : HasDerivAt (fun e => f e (y d)) p d)
    (hn : g d (y d) ≠ 0) (hz : ∀ᶠ e in 𝓝 d, f e (y e) = 0) :
    HasDerivAt y (-p / g d (y d)) d := by
  obtain ⟨a,ha,he⟩ := slide hy hr hg hc
  rw [hasDerivAt_iff_tendsto_slope] at hp ⊢
  refine (hp.neg.div (ha.mono_left nhdsWithin_le_nhds) hn).congr' ?_
  have h₀ := hz.self_of_nhds
  have hh := ha.eventually (isOpen_ne.mem_nhds hn)
  filter_upwards [(he.and (hz.and hh)).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with e h hne
  have h₁ := h.1
  rw [h.2.1] at h₁
  simp only [slope_def_field,h₀,sub_zero,Pi.div_apply]
  have h₂ : e ≠ d := hne
  have h₃ : a e ≠ 0 := h.2.2
  field_simp [sub_ne_zero.mpr h₂]
  linarith

end Lobe.Fixed.Curvature
end
