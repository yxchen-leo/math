module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Combinatorics.DyadicFourCycles.CycleExpansion
public import Math.Combinatorics.DyadicFourCycles.CycleLower

@[expose] public section
open ArithmeticProofFramework Filter
open OAI.NumberTheory.Transcendence.Tensor.Diagonal
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
noncomputable section
namespace CycleComparison

lemma size_loss {δ : ℝ} (hδ : 0 < δ) {D : ℕ} (hD : 0 < D)
    (hc : 1/(D:ℝ) < δ/2) (C : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, j ≤ 2^(n/D) →
      (Fintype.card (Pieces n j C):ℝ) ≤ (2:ℝ)^(δ*n) := by
  have hr : 1 < (2:ℝ)^(δ/2) := Real.one_lt_rpow (by norm_num) (by positivity)
  have lim := (tendsto_pow_const_div_const_pow_of_one_lt 4 hr).const_mul
    (((C:ℝ)+1)^4)
  rw [mul_zero] at lim
  filter_upwards [lim.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num)),
    eventually_ge_atTop 1] with n hn hpos
  intro j hj
  have ll : ((n/D:ℕ):ℝ) ≤ δ/2*n := by
    have hh : (D:ℝ)*((n/D:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.mul_div_le n D
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hc.le (by positivity : (0:ℝ) ≤ n))
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity), mul_comm]
    exact hh
  have hj' : (j:ℝ) ≤ (2:ℝ)^(δ/2*n) := by
    have h := (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) ll)
    rw [Real.rpow_natCast] at h
    exact le_trans (by exact_mod_cast hj) h
  have hc' : ((C:ℝ)*n + 1)^4 ≤ (2:ℝ)^(δ/2*n) := by
    change ((C:ℝ)+1)^4 * ((n:ℝ)^4 / ((2:ℝ)^(δ/2))^n) < 1 at hn
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul, ←mul_pow] at hn
    rw [Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]
    have a : (1:ℝ) ≤ n := by exact_mod_cast hpos
    exact le_trans (pow_le_pow_left₀ (by positivity) (by linarith) 4) hn.le
  rw [pieces, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_one,
    show δ*(n:ℝ)=δ/2*n+δ/2*n by ring, Real.rpow_add (by norm_num : (0:ℝ)<2)]
  exact mul_le_mul hj' hc' (by positivity) (by positivity)

theorem no_crossing_of_lower (h : DyadicCycleLowerBound) : ¬ CrossingRule := by
  obtain ⟨δ,A,hδ,hl⟩ := h
  obtain ⟨d,hd⟩ := exists_nat_one_div_lt (show 0 < δ/2 by positivity)
  have hd' : 1/((d+1:ℕ):ℝ) < δ/2 := by simpa using hd
  intro hc
  obtain ⟨C, ht⟩ := hc A (d+1) (by omega)
  obtain ⟨n,hb, h1, j, T, hj, hs, hT⟩ :=
    (hl.and_eventually ((size_loss hδ (by omega) hd' C).and ht)).exists
  apply hb _ (h1 j hj)
  rw [mul_assoc 2 A n]
  exact scale_approx (A*n) T hs hT

/-- Interconvertibility of the two four-terminal obstructions. -/
theorem cycle_iff : DyadicCycleLowerBound ↔ ¬ CrossingRule :=
  ⟨no_crossing_of_lower, lower_of_no_crossing⟩

#print axioms cycle_iff
end CycleComparison
