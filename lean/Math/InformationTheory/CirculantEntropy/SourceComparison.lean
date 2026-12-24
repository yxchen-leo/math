module

-- Math collection. Rebased imports where needed and qualified the shared name OMA.solution as OMA.S_mo_176987.solution. See notices/sources.json.

public import Math.InformationTheory.CirculantEntropy.EntropyTheorems

@[expose] public section

/-!
# From the catalogue statement to the two entropy questions

The parameter N in the catalogue is unused. In Original it is an actual
threshold, and the sampled matrix has strictly fewer rows than columns.
-/

noncomputable section
namespace Circulant.Conditional
open OMA.S_mo_176987 Finset

/-- The two descriptions of the output differ by a change of summation index. -/
theorem correlation {n s : ℕ} (hn : 0 < n) (x v : Bits n) (i : Fin s) :
    bitsOut n s hn (x,v) i =
    ∑ j : Fin n, bit (x j) * bit (v ⟨(j.val+i.val)%n, Nat.mod_lt _ hn⟩) := by
  apply Fintype.sum_equiv (BinaryToeplitz.rotate hn i.val)
  exact fun j => congrArg (fun k => bit (x (shiftIdx n hn i.val j)) * bit (v k))
    (show j = ⟨((shiftIdx n hn i.val j).val + i.val)%n, Nat.mod_lt _ hn⟩ from
      Fin.ext ((Nat.mod_eq_of_lt j.isLt).symm.trans (BinaryToeplitz.mod_shift hn i.val j).symm))

/-- Left to Solve, including the unused existential in the source. -/
theorem catalogue_iff_all : FullStatement ↔ ∀ (n : ℕ) (hn : 2 ≤ n),
    (n:ℝ)/10 ≤ entropy (bitsOut n (rows n) (by omega)) :=
  ⟨fun h => h.choose_spec, fun h => ⟨2, h⟩⟩

/-- MathOverflow 176987 for real matrix products and genuinely partial rows. -/
def Original : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, ∃ hn : 0 < n, 0 < rows n ∧ rows n < n ∧
    (n:ℝ)/10 ≤ entropy (realOutput n (rows n) hn)

/-- The entropy bound is used only via the hypothesis on the catalogue problem. -/
theorem original_of_catalogue (h : FullStatement) : Original :=
  ⟨22027, fun n hN => ⟨by omega, rows_pos (by omega), (cutoff n (by omega)).mpr hN,
    (catalogue_iff_all.mp h n (by omega)).trans_eq (real_agrees n (rows n) (by omega)).symm⟩⟩

theorem original : Original := original_of_catalogue OMA.S_mo_176987.solution

end Circulant.Conditional

namespace BinaryToeplitz
open Circulant OMA.S_mo_176987

/-- Conjecture 1, including the quantifiers on both constants.
The number of columns is rounded down. -/
theorem cjs :
    ∃ α γ : ℝ, 0 < α ∧ α ≤ 1 ∧ 0 < γ ∧ γ ≤ 1 ∧ ∀ h : ℕ, 1 ≤ h →
      ∃ M : Matrix (Fin h) (Fin ⌊α*h*(Real.log h/Real.log 2)⌋₊) ℤ, Binary M ∧
        IsToeplitz M ∧ γ*h*(Real.log h/Real.log 2) ≤ entropy (outputs M) := by
  refine ⟨1, 1/300, one_pos, le_rfl, by norm_num, by norm_num, ?_⟩
  intro h _
  rw [one_mul, one_div, mul_assoc, mul_comm (300:ℝ)⁻¹, ← div_eq_mul_inv]
  exact all_heights h

/-- The widths required for online convolution have no rounding error. -/
theorem width_pow (e : ℕ) : width (2^e) = 2^e * e := by
  rw [width, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow,
    mul_div_cancel_right₀ _ (Real.log_pos (by norm_num : (1:ℝ)<2)).ne',
    ← Nat.cast_ofNat, ← Nat.cast_pow, ← Nat.cast_mul, Nat.floor_natCast]

/-- The matrix used at every scale in Section 7. -/
theorem power_matrix (e : ℕ) :
    ∃ M : Matrix (Fin (2^e)) (Fin (2^e * e)) ℤ, Binary M ∧ IsToeplitz M ∧
    (2:ℝ)^e * e / 300 ≤ entropy (outputs M) := by
  have hm := all_heights (2^e)
  rw [width_pow, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow,
    mul_div_cancel_right₀ _ (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'] at hm
  exact hm

end BinaryToeplitz

namespace Circulant.Conditional
open OMA.S_mo_176987 Finset

/-- The input row can be read off from any nonempty prefix. -/
theorem first_injective {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    Function.Injective (realMatrix n m hn) := by
  intro x y h
  funext j
  have hc := congrArg (fun M : Matrix (Fin m) (Fin n) ℝ => M ⟨0, hm⟩ j) h
  simp [realMatrix, shiftIdx, Nat.mod_eq_of_lt j.isLt, bit] at hc
  grind

/-- A uniform binary string contains exactly one bit per coordinate. -/
theorem entropy_bits (n : ℕ) : entropy (id : Bits n → Bits n) = n := by
  rw [entropy_eq_average_information]
  simp [fibre, Finset.filter_eq', Real.log_pow, neg_div, (Real.log_pos (by norm_num : (1:ℝ)<2)).ne']

/-- Recovering the first row costs no entropy, even with repeated rows. -/
theorem entropy_matrix {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    entropy (realMatrix n m hn) = n :=
  (entropy_injective id _ (first_injective hn hm)).trans (entropy_bits n)

end Circulant.Conditional
end
