module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.InformationTheory.CirculantEntropy.ProbeInput

/-!
# Information transferred at one start and one scale
-/

@[expose] public section
noncomputable section

open OMA.S_mo_176987 Finset Circulant Circulant.Conditional

namespace BinaryToeplitz.Online

set_option maxHeartbeats 950000

variable {w N : ℕ}


/-- The number of addresses probed in both the first and the remaining
part of an interval. The gap and third-block cases are counted once
between them. -/
def amount (p : Machine w) (x : Fin N → Bool) (t a g h : ℕ) : ℝ :=
  (sent (transfer p x t (t+a) (t+a+g+h))).card

private lemma solve_length {H L D B W : ℝ}
    (hh : 2400 ≤ H*L) (hd : 0 ≤ D) (hb : 0 ≤ B) (hw : 1 ≤ W)
    (h : D * (H*L/1200) ≤ D + (2*W+1)*B) :
    D*(H*L/(7200*W)) ≤ B := by
  rw [← mul_div_assoc,div_le_iff₀ (by linarith : 0 < 7200*W)]
  nlinarith [mul_le_mul_of_nonneg_left hh hd, mul_le_mul_of_nonneg_right hw hb]

/-- At a single scale and a single start the mean number of listed
addresses is at least hL/(7200 w). We sum over the uniform input set
instead of dividing by its size. -/
theorem transfer_lower {F : Fin N → Bool} {t a g h : ℕ} {L : ℝ}
    (fit : t+a+g+h ≤ N) {M : Matrix (Fin h) (Fin a) ℤ}
    (place : ∀ (i : Fin h) (j : Fin a) (u : Fin N),
      position N a g i j = u.val → bit (F u) = M i j)
    (he : (h:ℝ)*L/1200 ≤ entropy (outputs M)) (hh : 2400 ≤ (h:ℝ)*L)
    (hw : 1 ≤ w) {p : Machine w} (ok : Correct F p) :
    (Fintype.card (Fin N → Bool) : ℝ) * ((h:ℝ)*L/(7200*w)) ≤
      ∑ x : Fin N → Bool, amount p x t a g h := by
  apply solve_length hh (by positivity) (by unfold amount; positivity) (by exact_mod_cast hw)
  apply le_trans (mul_le_mul_of_nonneg_left he (by positivity))
  apply le_trans (block_entropy fit place ok)
  simp only [codeLength, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat,
    sum_add_distrib, sum_const,card_univ,nsmul_eq_mul,mul_one,← Finset.mul_sum, amount]
  exact le_rfl

end BinaryToeplitz.Online
end
