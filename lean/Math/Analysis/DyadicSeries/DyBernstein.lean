module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Analysis.DyadicSeries.DyHermite

/-!
# The four Bernstein coefficients of equation (5.1)

The coefficient test encloses F on the whole interval, with the
interpolation and truncation errors included on both sides.
-/

@[expose] public section
noncomputable section
open Real Filter Finset Topology MeasureTheory
namespace MO94143.Dyadic.Correction

variable {x y : ℝ} {s k : ℕ}

variable {a b l u : ℝ} {f : ℝ → ℝ}

def bernstein (A B C D t : ℝ) :=
  (1-t)^3*A + 3*t*(1-t)^2*B + 3*t^2*(1-t)*C + t^3*D

theorem bernstein_identity (hab : a < b) (f : ℝ → ℝ) (x : ℝ) :
    interpolant f a b x = bernstein (f a) (f a+(b-a)*deriv f a/3)
      (f b-(b-a)*deriv f b/3) (f b) ((x-a)/(b-a)) := by
  have hn := (sub_pos.mpr hab).ne'
  simp only [interpolant,bridgeCurve,poly,bernstein]
  field_simp
  ring

theorem bernstein_bounds {A B C D t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (ha : A ∈ Set.Icc l u) (hb : B ∈ Set.Icc l u)
    (hc : C ∈ Set.Icc l u) (hd : D ∈ Set.Icc l u) :
    bernstein A B C D t ∈ Set.Icc l u := by
  have hp := ht.1
  have hq := sub_nonneg.mpr ht.2
  have eq (w : ℝ) : bernstein w w w w t = w := by unfold bernstein;ring
  constructor
  · calc
      _ = bernstein l l l l t := (eq _).symm
      _ ≤ _ := by
        unfold bernstein
        exact add_le_add (add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left ha.1 (by positivity))
          (mul_le_mul_of_nonneg_left hb.1 (by positivity)))
          (mul_le_mul_of_nonneg_left hc.1 (by positivity)))
          (mul_le_mul_of_nonneg_left hd.1 (by positivity))
  · calc
      _ ≤ bernstein u u u u t := by
        unfold bernstein
        exact add_le_add (add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left ha.2 (by positivity))
          (mul_le_mul_of_nonneg_left hb.2 (by positivity)))
          (mul_le_mul_of_nonneg_left hc.2 (by positivity)))
          (mul_le_mul_of_nonneg_left hd.2 (by positivity))
      _ = _ := eq _

def margin (a b : ℝ) := 55*(b-a)^4 + 1/10^24

theorem H_smooth (hx : 0 < x) : ContDiffAt ℝ 4 H x := by
  have hf := core_smooth 20 (r:=4) x
  have hl : ContDiffAt ℝ 4 (fun t => log t/log 2) x :=
    (Real.contDiffAt_log.mpr hx.ne').div_const _
  exact (hf.sub contDiffAt_const).sub hl

theorem interpolation_test (ha : 1 ≤ a) (hb : b ≤ 2) (hab : a < b)
    (hc₀ : H a ∈ Set.Icc l u) (hc₁ : H a+(b-a)*deriv H a/3 ∈ Set.Icc l u)
    (hc₂ : H b-(b-a)*deriv H b/3 ∈ Set.Icc l u) (hc₃ : H b ∈ Set.Icc l u)
    (hx : x ∈ Set.Icc a b) :
    l-margin a b < F x ∧ F x < u+margin a b := by
  have ht : (x-a)/(b-a) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hx.1) (sub_pos.mpr hab).le,
      (div_le_one (sub_pos.mpr hab)).mpr (by linarith only [hx.2])⟩
  have hp := bernstein_bounds ht hc₀ hc₁ hc₂ hc₃
  rw [← bernstein_identity hab H x] at hp
  have hs : fourSmooth H a b := fun _ hz => H_smooth (zero_lt_one.trans_le (ha.trans hz.1))
  have hd := hermite_error hs (fun _ hz =>
    (H_four (ha.trans hz.1.le)).trans (by norm_num)) hab hx
  have he := H_error ⟨ha.trans hx.1,hx.2.trans hb⟩
  rw [abs_le] at hd
  rw [abs_lt] at he
  unfold margin
  constructor <;> linarith only [hp.1,hp.2,hd.1,hd.2,he.1,he.2,show 0 ≤ (b-a)^4 by positivity]
end MO94143.Dyadic.Correction
