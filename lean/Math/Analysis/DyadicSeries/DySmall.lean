module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Analysis.DyadicSeries.DyPrefix

/-!
# Summing the replacement errors on small scales

The costs of replacing one factor and replacing the prefix are bounded
simultaneously. The resulting constant is at most 557.
-/

@[expose] public section
noncomputable section
open Real Filter Finset Topology MeasureTheory
namespace MO94143.Dyadic.Correction

variable {x y : ℝ} {s k : ℕ}

def cost (y : ℝ) : ℝ :=
  2/3*(moment 3 y + moment 4 y) + 1/2*(moment 4 y + moment 5 y)
    + 5/2*(moment 2 y + moment 3 y)

theorem cost_sum (hx : 0 < x) :
    ∃ c : ℝ, HasSum (fun i => cost (shrink x i)) c ∧ c ≤ 557 := by
  obtain ⟨a,ha⟩ := moment_shrink hx 1
  obtain ⟨b,hb⟩ := moment_shrink hx 2
  obtain ⟨c,hc⟩ := moment_shrink hx 3
  obtain ⟨d,hd⟩ := moment_shrink hx 4
  have h := (((b.hasSum.add c.hasSum).mul_left (2/3)).add
      ((c.hasSum.add d.hasSum).mul_left (1/2))).add
      ((a.hasSum.add b.hasSum).mul_left (5/2))
  refine ⟨_,h,?_⟩
  norm_num [momentCap,Nat.factorial] at ha hb hc hd ⊢
  linarith only [ha,hb,hc,hd]

theorem error_algebra {t q b u v a z w : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hb : 0 ≤ b) (hb' : b ≤ 1+z) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (he : |u - a*v| ≤ w) (hd : 0 ≤ a*(t-q)) (hd' : a*(t-q) ≤ 5) :
    |t*u*b - a*(v*q*b)| ≤ (w+5*v)*(1+z) := by
  have h : |t*(u-a*v)| ≤ w := by
    rw [abs_mul,abs_of_nonneg ht]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht').trans he
  have hl := mul_nonneg hd hv
  have hu := mul_le_mul_of_nonneg_right hd' hv
  have h' : |t*u-a*(v*q)| ≤ w+5*v := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp h
    exact abs_le.mpr ⟨by linarith only [h₁,hl,hv],by linarith only [h₂,hu]⟩
  rw [← mul_assoc a,← sub_mul,abs_mul,abs_of_nonneg hb]
  exact mul_le_mul h' hb' hb (by positivity)

theorem error_one (hs : 0 < s) (i : ℕ) :
    |(s:ℝ)^2*effect s i - s*basis (shrink s i)| ≤ cost (shrink s i) := by
  have hp : 0 < (s:ℝ) := Nat.cast_pos.mpr hs
  have hy := shrink_pos hp i
  obtain ⟨ht,ht'⟩ := term_unit s i
  obtain ⟨hb,hb'⟩ := B_bounds hy.le
  obtain ⟨hd,hd'⟩ := product_error hs i
  have h := error_algebra ht ht' (zero_le_one.trans hb) hb' (half_pos (moment_pos hy 2)).le
    (show 0 ≤ 2/3*moment 3 (shrink s i) + 1/2*moment 4 (shrink s i) from
      add_nonneg (mul_nonneg (by norm_num) (moment_pos hy 3).le)
        (mul_nonneg (by norm_num) (moment_pos hy 4).le))
    (single_step hs i).2.2 (mul_nonneg hp.le hd) hd'
  unfold effect basis cost
  unfold moment at h ⊢
  convert h using 1
  · congr 1
    ring
  · ring

theorem small_scales (hs : 0 < s) :
    |(s:ℝ)^2*(series s - B s) - s*(∑' i, basis (shrink s i))| ≤ 557 := by
  have hp : 0 < (s:ℝ) := Nat.cast_pos.mpr hs
  have h := ((effect_sum hs).hasSum.mul_left ((s:ℝ)^2)).sub
    ((G_split hp).2.1.hasSum.mul_left (s:ℝ))
  obtain ⟨c,hc,hu⟩ := cost_sum hp
  rw [replacement hs]
  refine (abs_le.mpr ⟨?_,?_⟩).trans hu
  · exact hasSum_le (fun i => (abs_le.mp (error_one hs i)).1) hc.neg h
  · exact hasSum_le (fun i => (abs_le.mp (error_one hs i)).2) h hc

end MO94143.Dyadic.Correction
