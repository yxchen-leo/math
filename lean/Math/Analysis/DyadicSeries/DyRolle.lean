module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Analysis.DyadicSeries.DyFourth
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-!
# Rolle's theorem with double endpoints

Two endpoint conditions on the derivative and three distinct zeros
produce an interior zero of the fourth derivative.
-/

@[expose] public section
noncomputable section
open Real Filter Finset Topology MeasureTheory
namespace MO94143.Dyadic.Correction

variable {x y : ℝ} {s k : ℕ}

variable {a b : ℝ} {f : ℝ → ℝ}

def fourSmooth (f : ℝ → ℝ) (a b : ℝ) :=
  ∀ u ∈ Set.Icc a b, ContDiffAt ℝ 4 f u

theorem between_zeros {g : ℝ → ℝ} (hc : ContinuousOn g (Set.Icc a b))
    (hx : a ≤ x) (hxy : x < y) (hy : y ≤ b) (h₁ : g x = 0) (h₂ : g y = 0) :
    ∃ t ∈ Set.Ioo x y, deriv g t = 0 :=
  exists_deriv_eq_zero hxy (hc.mono (Set.Icc_subset_Icc hx hy)) (h₁.trans h₂.symm)

theorem rolle_four (hc : fourSmooth f a b)
    (hx : x ∈ Set.Ioo a b) (ha : f a = 0) (hx' : f x = 0) (hb : f b = 0)
    (hu : deriv f a = 0) (hv : deriv f b = 0) :
    ∃ t ∈ Set.Ioo a b, iteratedDeriv 4 f t = 0 := by
  have h₀ : ContinuousOn f (Set.Icc a b) :=
    fun t ht => (hc t ht).continuousAt.continuousWithinAt
  have hI : ∀ z ∈ Set.Icc a b, ContDiffAt ℝ 3 (deriv f) z :=
    fun z hz => (hc z hz).derivWithin le_rfl
  have hII : ∀ z ∈ Set.Icc a b, ContDiffAt ℝ 2 (deriv (deriv f)) z :=
    fun z hz => (hI z hz).derivWithin le_rfl
  have hIII : ∀ z ∈ Set.Icc a b, ContDiffAt ℝ 1 (deriv (deriv (deriv f))) z :=
    fun z hz => (hII z hz).derivWithin le_rfl
  have h₁ : ContinuousOn (deriv f) (Set.Icc a b) :=
    fun t ht => (hI t ht).continuousAt.continuousWithinAt
  have h₂ : ContinuousOn (deriv (deriv f)) (Set.Icc a b) :=
    fun t ht => (hII t ht).continuousAt.continuousWithinAt
  have h₃ : ContinuousOn (deriv (deriv (deriv f))) (Set.Icc a b) :=
    fun t ht => (hIII t ht).continuousAt.continuousWithinAt
  obtain ⟨u,⟨hau,hux⟩,hU⟩ := between_zeros h₀ le_rfl hx.1 hx.2.le ha hx'
  obtain ⟨v,⟨hxv,hvb⟩,hV⟩ := between_zeros h₀ hx.1.le hx.2 le_rfl hx' hb
  have huv := hux.trans hxv
  obtain ⟨p,⟨hap,hpu⟩,hP⟩ := between_zeros h₁ le_rfl hau (huv.trans hvb).le hu hU
  obtain ⟨q,⟨huq,hqv⟩,hQ⟩ := between_zeros h₁ hau.le huv hvb.le hU hV
  obtain ⟨r,⟨hvr,hrb⟩,hR⟩ := between_zeros h₁ (hau.trans huv).le hvb le_rfl hV hv
  have hpq := hpu.trans huq
  have hqr := hqv.trans hvr
  obtain ⟨l,⟨hpl,hlq⟩,hL⟩ := between_zeros h₂ hap.le hpq (hqr.trans hrb).le hP hQ
  obtain ⟨m,⟨hqm,hmr⟩,hM⟩ := between_zeros h₂ (hap.trans hpq).le hqr hrb.le hQ hR
  have hal := hap.trans hpl
  have hmb := hmr.trans hrb
  obtain ⟨t,⟨hlt,htm⟩,hT⟩ := between_zeros h₃ hal.le (hlq.trans hqm) hmb.le hL hM
  exact ⟨t,⟨hal.trans hlt,htm.trans hmb⟩,by
    simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using hT⟩
end MO94143.Dyadic.Correction
