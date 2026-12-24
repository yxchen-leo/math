module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.InformationTheory.CirculantEntropy.Online

/-!
# Information transfer for online convolution

The address space and word alphabet each have 2^w elements. The proof
counts distinct touched addresses at each update, so it also bounds
models which charge for repeated probes.
-/

@[expose] public section
noncomputable section

open OMA.S_mo_176987 Finset Circulant Circulant.Conditional

namespace BinaryToeplitz.Online

set_option maxHeartbeats 750000

abbrev Cell (w : ℕ) := Fin (2^w)
abbrev Message (w : ℕ) := Cell w → Option (Cell w)

variable {w N : ℕ}

/-- The number of transmitted addresses. An absent address has no payload. -/
def sent (m : Message w) : Finset (Cell w) := univ.filter fun c => m c ≠ none

/-- One bit terminates the message. Each nonempty record has one tag,
one w-bit address and one w-bit value. -/
def codeLength (m : Message w) := 1 + (2*w+1)*(sent m).card

private lemma growth_half (w : ℕ) :
    (1 + (2:ℝ)^w * ((2:ℝ)^(2*w+1))⁻¹) ^ (2^w : ℕ) ≤ 2 := by
  let a : ℝ := 2^w * ((2:ℝ)^(2*w+1))⁻¹
  have he : ((2^w : ℕ) : ℝ) * a = 1 / 2 := by
    dsimp only [a]
    push_cast
    rw [pow_succ, two_mul, pow_add]
    field_simp
  have h : 1 + a ≤ Real.exp a := by
    rw [add_comm]
    exact Real.add_one_le_exp _
  have hp : 0 ≤ 1 + a := by unfold a; positivity
  refine (pow_le_pow_left₀ hp h (2^w)).trans ?_
  rw [← Real.exp_nat_mul, he]
  exact (Real.le_log_iff_exp_le (by norm_num : (0:ℝ)<2)).mp
    (by linarith only [Real.log_two_gt_d9])

/-- A Kraft bound for the whole address-indexed message space. This counts
all messages, including those a particular algorithm never sends. -/
theorem message_mass (w : ℕ) :
    ∑ m : Message w, ((2:ℝ)^(codeLength m))⁻¹ ≤ 1 := by
  let p : Cell w → Option (Cell w) → ℝ :=
    fun _ z => if z ≠ none then ((2:ℝ)^(2*w+1))⁻¹ else 1
  have he (m : Message w) : ((2:ℝ)^(codeLength m))⁻¹ = 2⁻¹ * ∏ i, p i (m i) := by
    dsimp only [p]
    rw [← prod_filter (fun i => m i ≠ none) (fun _ => ((2:ℝ)^(2*w+1))⁻¹),
      prod_const, inv_pow, ← pow_mul, codeLength, pow_add, pow_one, mul_inv, sent]
  have hk (i : Cell w) : ∑ j, p i j = 1 + (2:ℝ)^w * ((2:ℝ)^(2*w+1))⁻¹ := by
    rw [Fintype.sum_option]
    simp [p, Cell]
  simp_rw [he]
  rw [← Finset.mul_sum, ← Fintype.prod_sum p]
  simp_rw [hk, prod_const, card_univ, Cell, Fintype.card_fin]
  linarith only [growth_half w]

/-- No decoder can reveal more entropy than the mean number of
transmitted bits. The source is uniform on an arbitrary finite set. -/
theorem message_bound {Ω V : Type} [Fintype Ω] [Nonempty Ω] [DecidableEq V]
    (m : Ω → Message w) (v : Ω → V) (hd : ∀ x y, m x = m y → v x = v y) :
    entropy v ≤ (∑ x, (codeLength (m x) : ℝ)) / Fintype.card Ω := by
  have hv : entropy v ≤ entropy m :=
    entropy_le_of_fibre_le m v fun x => fibre_le_of_eq_imp fun y => hd y x
  let q := fun a : Message w => ((2:ℝ)^(codeLength a))⁻¹
  have hp (a : Message w) : 0 < q a := by unfold q; positivity
  have hm : ∑ a ∈ univ.image m, q a ≤ 1 := by
    refine le_trans ?_ (message_mass w)
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun a _ _ => (hp a).le)
  have hh := info_sum m q (fun x => hp _) hm
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he (x : Ω) : (codeLength (m x) : ℝ) = -(Real.log (q (m x)) / Real.log 2) := by
    unfold q
    rw [Real.log_inv,Real.log_pow,neg_div,neg_neg,mul_div_cancel_right₀ _ hl.ne']
  apply hv.trans
  rw [entropy_eq_average_information]
  simp_rw [he,sum_neg_distrib,← sum_div]
  exact div_le_div_of_nonneg_right (neg_le_neg (div_le_div_of_nonneg_right hh hl.le))
    (by positivity)


end BinaryToeplitz.Online
end
