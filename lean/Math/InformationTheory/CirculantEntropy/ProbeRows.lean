module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.InformationTheory.CirculantEntropy.ConditionalEntropy

/-!
# A necessary row count for linear entropy
-/

@[expose] public section
noncomputable section

open OMA.S_mo_176987 Finset Circulant Circulant.Conditional

namespace Circulant.RowCount

set_option maxHeartbeats 950000

variable {n s : ℕ}

/-- An integer correlation counts the positions at which both bits are one. -/
theorem coordinate (hn : 0 < n) (p : Bits n × Bits n) (i : Fin s) :
    0 ≤ bitsOut n s hn p i ∧ bitsOut n s hn p i ≤ n := by
  change 0 ≤ ∑ j, bit (p.1 (shiftIdx n hn i.val j)) * bit (p.2 j) ∧
    ∑ j, bit (p.1 (shiftIdx n hn i.val j)) * bit (p.2 j) ≤ (n : ℤ)
  constructor
  · apply sum_nonneg
    intro j _
    cases p.1 (shiftIdx n hn i.val j) <;> cases p.2 j <;> simp [bit]
  · refine le_trans (sum_le_sum (g := fun _ => (1 : ℤ)) ?_) ?_
    · intro j _
      cases p.1 (shiftIdx n hn i.val j) <;> cases p.2 j <;> simp [bit]
    · simp

/-- All rows together take at most (n+1)^s distinct values, with no
independence assumption on their outputs. -/
theorem range_size (hn : 0 < n) :
    (univ.image (bitsOut n s hn)).card ≤ (n+1)^s := by
  let decode (v : Fin s → Fin (n+1)) := fun i => ((v i).val : ℤ)
  have sub : univ.image (bitsOut n s hn) ⊆ univ.image decode := by
    intro y hy
    obtain ⟨p,_,rfl⟩ := mem_image.mp hy
    let rep : Fin s → Fin (n+1) := fun i =>
      ⟨(bitsOut n s hn p i).toNat, by have h := coordinate hn p i; omega⟩
    refine mem_image.mpr ⟨rep,mem_univ _,?_⟩
    funext i
    exact Int.toNat_of_nonneg (coordinate hn p i).1
  refine (card_le_card sub).trans (card_image_le.trans ?_)
  simp

/-- Entropy of any finite observation bounded by the logarithm of an
explicit upper bound for the size of its image. -/
theorem entropy_range {Ω A : Type} [Fintype Ω] [Nonempty Ω] [DecidableEq A]
    (X : Ω → A) {M : ℕ} (hp : 0 < M) (hc : (univ.image X).card ≤ M) :
    entropy X ≤ Real.log M / Real.log 2 := by
  let q := fun _ : A => (M : ℝ)⁻¹
  have hm : 0 < (M : ℝ) := by exact_mod_cast hp
  have hq : ∑ y ∈ univ.image X, q y ≤ 1 := by
    rw [sum_const, nsmul_eq_mul]
    change ((univ.image X).card : ℝ) * (M : ℝ)⁻¹ ≤ 1
    rw [← div_eq_mul_inv,div_le_iff₀ hm,one_mul]
    exact_mod_cast hc
  have hi := info_sum X q (fun _ => inv_pos.mpr hm) hq
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [entropy_eq_average_information, sum_neg_distrib, ← sum_div]
  refine le_trans (div_le_div_of_nonneg_right
    (neg_le_neg (div_le_div_of_nonneg_right hi hl.le)) (by positivity)) ?_
  have hΩ : (Fintype.card Ω : ℝ) ≠ 0 := by positivity
  simp only [q,Real.log_inv,sum_const,card_univ,nsmul_eq_mul,mul_neg,neg_div,neg_neg]
  apply le_of_eq
  field_simp

/-- To retain n/10 bits the row count must be at least
n divided by ten times log₂(n+1), even if some rows are repeated. -/
theorem necessary (hn : 0 < n) :
    entropy (bitsOut n s hn) ≤ (s : ℝ) * (Real.log (n+1) / Real.log 2) ∧
    ((n : ℝ) / 10 ≤ entropy (bitsOut n s hn) →
      (n : ℝ) / (10 * (Real.log (n+1) / Real.log 2)) ≤ s) := by
  have bound := entropy_range (bitsOut n s hn) (by positivity : 0 < (n+1)^s)
    (range_size hn)
  rw [Nat.cast_pow,Nat.cast_add,Nat.cast_one,Real.log_pow,mul_div_assoc] at bound
  refine ⟨bound,?_⟩
  intro h
  have hp : 0 < Real.log ((n:ℝ)+1) / Real.log 2 :=
    div_pos (Real.log_pos (by
      have hp : 0 < (n:ℝ) := by exact_mod_cast hn
      linarith))
      (Real.log_pos (by norm_num))
  apply (div_le_iff₀ (mul_pos (by norm_num : (0:ℝ)<10) hp)).mpr
  linarith only [h.trans bound]

end Circulant.RowCount
end
