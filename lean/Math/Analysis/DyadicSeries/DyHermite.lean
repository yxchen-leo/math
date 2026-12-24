module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Analysis.DyadicSeries.DyQuartic

/-!
# Hermite interpolation remainder

Assume four derivatives on neighborhoods of points of the closed
interval. The product bound uses only the length of the interval.
-/

@[expose] public section
noncomputable section
open Real Filter Finset Topology MeasureTheory
namespace MO94143.Dyadic.Correction

variable {x y : ℝ} {s k : ℕ}

variable {a b : ℝ} {f : ℝ → ℝ}

def interpolant (f : ℝ → ℝ) (a b : ℝ) :=
  bridgeCurve a b (f a) (f b) (deriv f a) (deriv f b) 0

theorem hermite_remainder (hc : fourSmooth f a b) (hx : x ∈ Set.Ioo a b) :
    ∃ t ∈ Set.Ioo a b, f x - interpolant f a b x =
      iteratedDeriv 4 f t / 24 * (x-a)^2 * (x-b)^2 := by
  have hab := hx.1.trans hx.2
  let c := (f x - interpolant f a b x) / ((x-a)^2 * (x-b)^2)
  let g := bridgeCurve a b (f a) (f b) (deriv f a) (deriv f b) c
  have hg : ∀ t, ContDiffAt ℝ 4 g t := bridge_smooth _ _ _ _ _ _ _
  have hr : fourSmooth (f-g) a b := fun t ht => (hc t ht).sub (hg t)
  have he : g x = f x := by
    have hne : (x-a)^2 * (x-b)^2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (sub_pos.mpr hx.1).ne')
        (pow_ne_zero _ (sub_neg.mpr hx.2).ne)
    rw [show g x = interpolant f a b x + c*(x-a)^2*(x-b)^2 from
      bridge_delta _ _ _ _ _ _ _ _,mul_assoc c,show c * ((x-a)^2 * (x-b)^2) =
        f x - interpolant f a b x from div_mul_cancel₀ _ hne]
    ring
  obtain ⟨ha,hb,hu,hv⟩ : g a = f a ∧ g b = f b ∧ deriv g a = deriv f a ∧
      deriv g b = deriv f b := bridge_ends hab _ _ _ _ _
  have hdi (z : ℝ) (hz : z ∈ Set.Icc a b) :
      deriv (f-g) z = deriv f z - deriv g z :=
    deriv_sub ((hc z hz).differentiableAt (by decide))
      ((hg z).differentiableAt (by decide))
  obtain ⟨t,ht,h⟩ := rolle_four hr hx (sub_eq_zero.mpr ha.symm)
    (sub_eq_zero.mpr he.symm) (sub_eq_zero.mpr hb.symm)
    ((hdi a ⟨le_rfl,hab.le⟩).trans (sub_eq_zero.mpr hu.symm))
    ((hdi b ⟨hab.le,le_rfl⟩).trans (sub_eq_zero.mpr hv.symm))
  rw [iteratedDeriv_sub (hc t (Set.Ioo_subset_Icc_self ht)) (hg t),
    show iteratedDeriv 4 g t = 24*c from bridge_four _ _ _ _ _ _ _ _] at h
  refine ⟨t,ht,?_⟩
  rw [show iteratedDeriv 4 f t / 24 = c by linarith only [h]]
  have he' : g x = interpolant f a b x + c*(x-a)^2*(x-b)^2 :=
    bridge_delta _ _ _ _ _ _ _ _
  linarith only [he,he']

theorem squared_gap (hx : x ∈ Set.Icc a b) :
    (x-a)^2*(x-b)^2 ≤ (b-a)^4/16 := by
  have h : (x-a)*(b-x) ≤ (b-a)^2/4 := by nlinarith only [sq_nonneg (2*x-a-b)]
  have h' := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hx.1)
    (sub_nonneg.mpr hx.2)) h 2
  linarith only [h']

theorem hermite_error (hc : fourSmooth f a b)
    (hf : ∀ t ∈ Set.Ioo a b, |iteratedDeriv 4 f t| ≤ 21000)
    (hab : a < b) (hx : x ∈ Set.Icc a b) :
    |f x-interpolant f a b x| ≤ 21000*(b-a)^4/384 := by
  obtain ⟨hl,hr,_,_⟩ := bridge_ends hab (f a) (f b) (deriv f a) (deriv f b) 0
  rcases hx.1.eq_or_lt with h|h
  · rw [← h,interpolant,hl,sub_self,abs_zero];positivity
  rcases hx.2.eq_or_lt with h'|h'
  · rw [h',interpolant,hr,sub_self,abs_zero];positivity
  obtain ⟨t,ht,he⟩ := hermite_remainder hc ⟨h,h'⟩
  rw [he,mul_assoc,abs_mul,abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 24),
    abs_of_nonneg (by positivity : 0 ≤ (x-a)^2*(x-b)^2)]
  refine (mul_le_mul (div_le_div_of_nonneg_right (hf t ht) (by norm_num))
    (squared_gap hx) (by positivity) (by norm_num)).trans_eq ?_
  ring
end MO94143.Dyadic.Correction
