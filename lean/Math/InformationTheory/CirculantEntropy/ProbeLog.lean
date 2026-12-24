module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.InformationTheory.CirculantEntropy.ProbeUniform

/-!
# An explicit bound in terms of the two binary logarithms
-/

@[expose] public section
noncomputable section

open OMA.S_mo_176987 Finset Circulant Circulant.Conditional

namespace BinaryToeplitz.Online

set_option maxHeartbeats 950000

variable {w N : ℕ}


/-- Logarithms in the online lower bound are base two. -/
def lg (x : ℝ) := Real.log x / Real.log 2

private lemma ltwo : 0 < Real.log 2 := Real.log_pos (by norm_num)

lemma log_bounds {n : ℕ} (hn : 0 < n) :
    (Nat.log 2 n:ℝ) ≤ lg n ∧ lg n < (Nat.log 2 n:ℝ)+1 := by
  have hp : (0:ℝ) < n := by positivity
  have hl : (2:ℝ)^Nat.log 2 n ≤ n := by
    exact_mod_cast Nat.pow_log_le_self 2 hn.ne'
  have hu : (n:ℝ) < 2^(Nat.log 2 n + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  unfold lg
  constructor
  · rw [le_div_iff₀ ltwo, ← Real.log_pow]
    exact Real.log_le_log (by positivity) hl
  · rw [div_lt_iff₀ ltwo]
    have h := Real.log_lt_log hp hu
    simpa only [Real.log_pow,Nat.cast_add,Nat.cast_one] using h

lemma log_mono {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : lg x ≤ lg y :=
  div_le_div_of_nonneg_right (Real.log_le_log hx h) ltwo.le

lemma one_le_lg {x : ℝ} (hx : 2 ≤ x) : 1 ≤ lg x := by
  simpa only [lg,div_self ltwo.ne'] using log_mono (by norm_num : (0:ℝ) < 2) hx

theorem scale_count {N D : ℕ} (hd : D = Nat.log 2 N + 1) (hN : 2^64 ≤ N) :
    64 ≤ lg N ∧ lg N ≤ D ∧ lg N ≤ 32 * lg (lg N) * Schedule.count D := by
  have hp : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hl : 64 ≤ Nat.log 2 N := (Nat.le_log_iff_pow_le (by decide) hp.ne').mpr hN
  obtain ⟨hl',hu⟩ := log_bounds hp
  have hx : 64 ≤ lg N := le_trans (by exact_mod_cast hl) hl'
  have hy : lg N ≤ (D:ℝ) := by rw [hd,Nat.cast_add,Nat.cast_one]; exact hu.le
  have hz : (D:ℝ) ≤ 2 * lg N := by rw [hd,Nat.cast_add,Nat.cast_one]; linarith
  have hz' : (0:ℝ) < D := by linarith
  have hn : lg D ≤ 1 + lg (lg N) := by
    apply (log_mono hz' hz).trans
    have hne : lg N ≠ 0 := by linarith
    unfold lg at hne ⊢
    rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hne, add_div, div_self ltwo.ne']
  have hd' : (Nat.log 2 D:ℝ) ≤ lg D := (log_bounds (by omega : 0 < D)).1
  have h1 := one_le_lg (show 2 ≤ lg N by linarith)
  have ha : (Schedule.stride D:ℝ) ≤ 8 * lg (lg N) := by
    unfold Schedule.stride
    push_cast
    linarith
  refine ⟨hx,hy,hy.trans ?_⟩
  calc
    _ ≤ 4 * (Schedule.stride D:ℝ) * Schedule.count D := by exact_mod_cast Schedule.count_cost D
    _ ≤ _ := by exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- A concrete amortized lower bound. The theorem below applies for
N ≥ 2^64 and even w = 1. -/
def rate (N w : ℕ) := (lg N)^2 / (2073600 * w * lg (lg N))

theorem deterministic (hN : 2^64 ≤ N) :
    ∃ F : Fin N → Bool, ∀ w : ℕ, 1 ≤ w → ∀ p : Machine w, Correct F p →
      (Fintype.card (Fin N → Bool) : ℝ) * ((N:ℝ) * rate N w) ≤
        ∑ x : Fin N → Bool, (total p x : ℝ) := by
  let D := Nat.log 2 N + 1
  have hp : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hl : 64 ≤ Nat.log 2 N := (Nat.le_log_iff_pow_le (by decide) hp.ne').mpr hN
  have hd : 65 ≤ D := by unfold D; omega
  have hn : 2^(D-1) ≤ N := by simpa only [D,Nat.add_sub_cancel] using Nat.pow_log_le_self 2 hp.ne'
  obtain ⟨F,hF⟩ := Schedule.mean hd hn
  refine ⟨F,fun w hw p ok => le_trans ?_ (hF w hw p ok)⟩
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  obtain ⟨hx,hy,hz⟩ := scale_count (N:=N) (D:=D) rfl hN
  have h1 := one_le_lg (show 2 ≤ lg N by linarith)
  have h2 : (N:ℝ) ≤ 3*((N/2:ℕ):ℝ) := by
    exact_mod_cast (show N ≤ 3*(N/2) by omega)
  have h3 : 0 < lg N := by linarith
  have h4 : 0 < lg (lg N) := by linarith
  have h5 : 0 < (w:ℝ) := by positivity
  have h6 := mul_le_mul (mul_le_mul h2 hz h3.le (by positivity)) hy h3.le (by positivity)
  unfold rate
  field_simp
  nlinarith

end BinaryToeplitz.Online
end
