module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Analysis.DyadicSeries.DySmall

/-!
# The uniform first-order expansion

The unused half of the dyadic grid costs at most 56 after rescaling;
the original positive tail costs at most 20. The resulting bound of
633 implies the constant 640 in Theorem 1.2.
-/

@[expose] public section
noncomputable section
open Real Filter Finset Topology MeasureTheory
namespace MO94143.Dyadic.Correction

variable {x y : ℝ} {s k : ℕ}

theorem grow_ge (hx : 0 < x) (i : ℕ) : x ≤ grow x i :=
  le_mul_of_one_le_left hx.le (one_le_pow₀ (by norm_num))

theorem large_basis (hx : 0 < x) :
    0 ≤ x*(∑' i, basis (grow x i)) ∧ x*(∑' i, basis (grow x i)) ≤ 56 := by
  refine ⟨mul_nonneg hx.le (tsum_nonneg (fun i => (basis_pos (grow_pos hx i)).le)),?_⟩
  obtain ⟨a,ha⟩ := moment_grow hx 2
  obtain ⟨b,hb⟩ := moment_grow hx 3
  have h (i : ℕ) :
      x*basis (grow x i) ≤ 1/2*(moment 3 (grow x i) + moment 4 (grow x i)) := by
    have hp := grow_pos hx i
    refine (mul_le_mul (grow_ge hx i) (basis_bound hp) (basis_pos hp).le hp.le).trans_eq ?_
    unfold moment
    ring
  refine (hasSum_le h ((G_split hx).1.hasSum.mul_left x)
    ((a.hasSum.add b.hasSum).mul_left (1/2))).trans ?_
  norm_num [momentCap,Nat.factorial] at ha hb ⊢
  linarith only [ha,hb]

theorem large_loss (hx : 0 < x) :
    0 ≤ x^2*(∑' i, loss x i) ∧ x^2*(∑' i, loss x i) ≤ 20 := by
  refine ⟨mul_nonneg (sq_nonneg _) (loss_bounds hx).1.le,?_⟩
  obtain ⟨a,ha⟩ := moment_grow hx 1
  obtain ⟨b,hb⟩ := moment_grow hx 2
  have h (i : ℕ) :
      x^2*loss x i ≤ moment 2 (grow x i) + moment 3 (grow x i) := by
    have hp := grow_pos hx i
    have hb : loss x i ≤ exp (-grow x i)*(1+grow x i) :=
      mul_le_mul_of_nonneg_left (B_bounds hp.le).2 (exp_pos _).le
    refine (mul_le_mul (pow_le_pow_left₀ hx.le (grow_ge hx i) 2) hb
      (loss_pos hx i).le (sq_nonneg _)).trans_eq ?_
    unfold moment
    ring
  refine (hasSum_le h ((loss_sum hx).hasSum.mul_left (x^2))
    (a.hasSum.add b.hasSum)).trans ?_
  norm_num [momentCap,Nat.factorial] at ha hb ⊢
  linarith only [ha,hb]

theorem scaled_error (hs : 0 < s) :
    |(s:ℝ)^2*(offset s - F s) - s*G s| ≤ 633 := by
  have hp : 0 < (s:ℝ) := Nat.cast_pos.mpr hs
  obtain ⟨ha,hb⟩ := large_basis hp
  obtain ⟨hc,hd⟩ := large_loss hp
  obtain ⟨he,hf⟩ := abs_le.mp (small_scales hs)
  rw [(G_split hp).2.2,offset,F]
  exact abs_le.mpr ⟨by linarith only [hb,hc,he],by linarith only [ha,hd,hf]⟩

theorem expansion (hs : 0 < s) :
    |offset s - F s - G s/s| ≤ 640/(s:ℝ)^2 := by
  have hp : 0 < (s:ℝ) := Nat.cast_pos.mpr hs
  rw [le_div_iff₀ (by positivity),← abs_of_pos (sq_pos_of_pos hp),← abs_mul]
  have he : (offset s - F s - G s/s)*(s:ℝ)^2 = (s:ℝ)^2*(offset s-F s)-s*G s := by
    field_simp
  rw [he]
  exact (scaled_error hs).trans (by norm_num)

/-- The series formula, positivity and continuity, period and uniform error in Theorem 1.2. -/
theorem first_correction :
    (∀ x : ℝ, 0 < x → G x = 1/2 * ∑' j : ℤ, let y := x * 2^(-j)
      y^2 * exp (-y) * Q (2*y) * B y) ∧
    (∀ x : ℝ, 0 < x → ContinuousAt G x ∧ 0 < G x ∧ G (2*x) = G x) ∧
    (∀ s : ℕ, 0 < s → |offset s - F s - G s/s| ≤ 640/(s:ℝ)^2) :=
  ⟨fun x _ => G_formula x,fun x hx => ⟨G_continuous hx,G_pos hx,G_periodic x⟩,
    fun _ hs => expansion hs⟩

end MO94143.Dyadic.Correction
