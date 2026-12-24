module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.RotatedFrames

/-!
# Summing primitive point estimates

After winding a square by a Gaussian factor of norm k, the term for
a vector with content g has radius n/(g sqrt(f k)). Multiplication
by the multiplicity g cancels the content in the error bound.
-/

@[expose] public section
namespace LatticeTriangles.Squares

open Real Finset Primitive Weight
set_option autoImplicit false

variable {n f k g : ℕ}

noncomputable def radius (n f k g : ℕ) : ℝ :=
  n / ((g:ℝ) * √((f:ℝ)*k))

noncomputable def markedBlock (n f k g : ℕ) (a : Circle) : ℝ :=
  g * primitiveCount (gauge (turn (frames f) a)) (radius n f k g)

noncomputable def mainBlock (f k g : ℕ) : ℝ :=
  splitArea f / ((f:ℝ)*k*g*zetaTwo)

theorem scale_cancel (hn : 0 < n) (hf : 0 < f) (hk : 0 < k) (hg : 0 < g) :
    0 < radius n f k g ∧ radius n f k g ≤ n ∧
    g * radius n f k g = (n:ℝ) / √((f:ℝ)*k) := by
  have h₁ : (1:ℝ) ≤ f := by exact_mod_cast hf
  have h₂ : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h₃ : (1:ℝ) ≤ g := by exact_mod_cast hg
  have hs : (1:ℝ) ≤ √((f:ℝ)*k) :=
    Real.one_le_sqrt.mpr (one_le_mul_of_one_le_of_one_le h₁ h₂)
  unfold radius
  refine ⟨by positivity, div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le h₃ hs), ?_⟩
  field_simp

theorem area_cancel (n : ℕ) (hf : 0 < f) (hk : 0 < k) (hg : 0 < g) :
    g * (splitArea f * (radius n f k g)^2 / zetaTwo) =
      (n:ℝ)^2 * mainBlock f k g := by
  have hz := zeta_bounds.1
  rw [radius, div_pow, mul_pow, sq_sqrt (by positivity), mainBlock]
  field_simp

theorem weighted_primitive_error (hn : 0 < n) (hf : f ∣ splitPart (2*n))
    (hk : 0 < k) (hg : 0 < g) (a : Circle) :
    |markedBlock n f k g a - (n:ℝ)^2 * mainBlock f k g| ≤
      (n:ℝ) * (7+3*log n) / √((f:ℝ)*k) := by
  have h₂ : 0 < 2*n := by omega
  have hfp := Nat.pos_of_dvd_of_pos hf (split_pos h₂)
  obtain ⟨hR,hRn,he⟩ := scale_cancel hn hfp hk hg
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hl := Real.log_le_log (lt_of_lt_of_le zero_lt_one
    (le_max_left 1 (radius n f k g))) (max_le h1 hRn)
  rw [markedBlock, ← area_cancel n hfp hk hg, ← mul_sub, abs_mul, Nat.abs_cast]
  refine (mul_le_mul_of_nonneg_left (turned_discrepancy hf h₂ a hR)
    (by positivity : (0:ℝ) ≤ g)).trans ?_
  rw [← mul_assoc, he, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by linarith only [hl]) (by positivity)) (by positivity)


/-- One term in a finite signed sum. The direction records the
rotation from multiplication by the Gaussian divisor of norm k. -/
structure WindowTerm where
  f : ℕ
  k : ℕ
  g : ℕ
  angle : Circle
  coeff : ℤ

namespace WindowTerm

variable (w : WindowTerm)

def Valid (n : ℕ) : Prop :=
  w.f ∣ splitPart (2*n) ∧ 0 < w.k ∧ 0 < w.g

noncomputable def count (n : ℕ) : ℝ :=
  w.coeff * markedBlock n w.f w.k w.g w.angle

noncomputable def center : ℝ :=
  w.coeff * mainBlock w.f w.k w.g

noncomputable def cost : ℝ :=
  |(w.coeff:ℝ)| / √((w.f:ℝ)*w.k)

theorem error (hn : 0 < n) (hw : w.Valid n) :
    |w.count n - (n:ℝ)^2 * w.center| ≤ w.cost * (n * (7+3*log n)) := by
  rw [count,center,mul_left_comm ((n:ℝ)^2) (w.coeff:ℝ),← mul_sub,abs_mul,cost,
    div_mul_eq_mul_div, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left
    (weighted_primitive_error hn hw.1 hw.2.1 hw.2.2 w.angle) (abs_nonneg _)

end WindowTerm

/-- The error in a signed sum depends only on the sum of absolute
weights divided by square roots of the two norms. -/
theorem sum_error {ι : Type*} (s : Finset ι) (w : ι → WindowTerm)
    (hn : 0 < n) (hw : ∀ i ∈ s, (w i).Valid n) :
    |(∑ i ∈ s, (w i).count n) - (n:ℝ)^2 * ∑ i ∈ s, (w i).center| ≤
      (∑ i ∈ s, (w i).cost) * (n * (7+3*log n)) := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i hi => (w i).error hn (hw i hi))

theorem global_error {ι : Type*} (s : Finset ι) (w : ι → WindowTerm)
    (hn : 0 < n) (hw : ∀ i ∈ s, (w i).Valid n)
    (hc : (∑ i ∈ s, (w i).cost) ≤ 9 * (2*(n:ℝ))^(1/(3:ℝ))) :
    |(∑ i ∈ s, (w i).count n) - (n:ℝ)^2 * ∑ i ∈ s, (w i).center| ≤ discrepancy n := by
  have hlog := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
  refine (sum_error s w hn hw).trans ?_
  have h := mul_le_mul_of_nonneg_right hc
    (by positivity : 0 ≤ (n:ℝ) * (7+3*log n))
  simpa only [discrepancy, Nat.cast_ofNat, mul_assoc] using h

end LatticeTriangles.Squares
end
