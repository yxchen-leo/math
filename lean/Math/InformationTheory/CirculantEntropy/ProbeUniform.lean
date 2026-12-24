module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.InformationTheory.CirculantEntropy.ProbeSchedule

/-!
# From the integral schedule to the uniform lower bound
-/

@[expose] public section
noncomputable section

open OMA.S_mo_176987 Finset Circulant Circulant.Conditional

namespace BinaryToeplitz.Online

set_option maxHeartbeats 950000

variable {w N : ℕ}


namespace Schedule

variable {D : ℕ}

lemma delay_sum (hd : 65 ≤ D) :
    (∑ j, (delay D j:ℝ)/(2:ℝ)^power D j) ≤ 2 := by
  have hd' : (0:ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hl (j : Fin (count D)) : (delay D j:ℝ)/(2:ℝ)^power D j ≤ 2/(D:ℝ) := by
    have hr : delay D j * D ≤ 2 * 2^power D j := by
      unfold delay
      rw [Nat.add_mul,one_mul]
      have := Nat.div_mul_le_self (2^power D j) D
      have := height hd j
      omega
    rw [div_le_div_iff₀ (by positivity) hd']
    exact_mod_cast hr
  have hc : count D ≤ D := by
    unfold count
    have h := Nat.div_le_self (D/4) (stride D)
    omega
  calc
    _ ≤ ∑ _j : Fin (count D), 2/(D:ℝ) := sum_le_sum (fun j _ => hl j)
    _ ≤ _ := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
        ← mul_div_assoc,div_le_iff₀ hd',mul_comm (count D : ℝ)]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hc) (by norm_num)

lemma mean (hd : 65 ≤ D) (hn : 2^(D-1) ≤ N) :
    ∃ F : Fin N → Bool, ∀ w : ℕ, 1 ≤ w → ∀ p : Machine w, Correct F p →
      (Fintype.card (Fin N → Bool) : ℝ) * (((N/2:ℕ):ℝ)*count D*D/(21600*w)) ≤
        ∑ x : Fin N → Bool, (total p x : ℝ) := by
  apply scale_family (power D) (delay D) (fit hd hn) _ (delay_sum hd)
  · intro j
    have hh := height hd j
    exact_mod_cast (show 2400 ≤ 2^power D j * D by nlinarith)
  · intro j
    exact_mod_cast level j
  · intro i j hij
    exact (lt_or_gt_of_ne hij).imp (separated hd) (separated hd)

end Schedule

end BinaryToeplitz.Online
end
