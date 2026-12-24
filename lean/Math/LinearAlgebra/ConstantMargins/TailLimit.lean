module

public import Mathlib.Analysis.Subadditive
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section
/-!
# Fekete's argument above a cutoff

The two indices may have to exceed a threshold. A finite maximum bounds
the deviation from the slope at any index above that threshold.
-/

namespace TailLimit
open Filter Set Topology
noncomputable section
set_option autoImplicit false

theorem linear_bound (u : ℕ → ℝ) (L : ℕ)
    (hs : ∀ i j, L ≤ i → L ≤ j → u (i+j) ≤ u i + u j)
    {t : ℕ} (ht : L ≤ t) (ht₀ : 0 < t) :
    ∃ K : ℝ, ∀ n : ℕ, L ≤ n → u n ≤ n * (u t / t) + K := by
  let f (i : ℕ) : ℝ := u i - i * (u t / t)
  have hb : BddAbove (f '' Set.Ico L (L+t)) :=
    ((Set.finite_Ico L (L+t)).image f).bddAbove
  obtain ⟨K, hK⟩ := hb
  refine ⟨K, fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hL
    by_cases e : n < L + t
    · apply sub_le_iff_le_add'.mp
      exact hK (mem_image_of_mem f (show n ∈ Set.Ico L (L+t) from ⟨hL, e⟩))
    · have hi := ih (n-t) (by omega) (by omega)
      have hj := hs (n-t) t (by omega) ht
      have hn : t ≤ n := by omega
      rw [Nat.sub_add_cancel hn] at hj
      rw [Nat.cast_sub hn] at hi
      have ht' : (t : ℝ) ≠ 0 := by positivity
      have he : (t : ℝ) * (u t / t) = u t := by field_simp
      linarith only [hi,hj,he]

theorem tail_limit (u : ℕ → ℝ) (L : ℕ) (hL : 0 < L)
    (hs : ∀ i j, L ≤ i → L ≤ j → u (i+j) ≤ u i + u j)
    (hb : BddBelow ((fun i : ℕ => u i / i) '' Ici L)) :
    Tendsto (fun i : ℕ => u i / i) atTop
      (𝓝 (sInf ((fun i : ℕ => u i / i) '' Ici L))) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb' => ?_⟩
  · filter_upwards [eventually_ge_atTop L] with i hi
    exact ha.trans_le (csInf_le hb ⟨i, hi, rfl⟩)
  · obtain ⟨x, ⟨t,ht,rfl⟩,hx⟩ := exists_lt_of_csInf_lt
      (show ((fun i : ℕ => u i / i) '' Ici L).Nonempty from ⟨_,L,Set.self_mem_Ici,rfl⟩) hb'
    change L ≤ t at ht
    change u t / t < b at hx
    obtain ⟨K,hK⟩ := linear_bound u L hs ht (hL.trans_le ht)
    have h : Tendsto (fun n : ℕ => u t / t + K / n) atTop (𝓝 (u t / t + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at h
    filter_upwards [h.eventually (gt_mem_nhds hx), eventually_ge_atTop L] with n hn hn'
    refine lt_of_le_of_lt ?_ hn
    have hn₀ : (0:ℝ) < n := by exact_mod_cast hL.trans_le hn'
    change u n / n ≤ u t / t + K / n
    rw [div_le_iff₀ hn₀, add_mul, div_mul_cancel₀ K hn₀.ne', mul_comm]
    exact hK n hn'

theorem log_limit (P : ℕ → ℝ) (L : ℕ) (hL : 0 < L) (h : ℝ) (hh : 0 < h)
    (lo : ∀ n : ℕ, L ≤ n → h^n ≤ P n)
    (hi : ∀ i j, L ≤ i → L ≤ j → P (i+j) ≤ P i * P j) :
    Tendsto (fun n : ℕ => Real.log (P n) / n) atTop
      (𝓝 (sInf ((fun n : ℕ => Real.log (P n) / n) '' Ici L))) := by
  have hp (i) (hLi : L ≤ i) : 0 < P i := lt_of_lt_of_le (pow_pos hh i) (lo i hLi)
  apply tail_limit (fun i => Real.log (P i)) L hL
  · intro i j hLi hLj
    have ht := Real.log_le_log (hp (i+j) (by omega)) (hi i j hLi hLj)
    rwa [Real.log_mul (hp i hLi).ne' (hp j hLj).ne'] at ht
  · refine ⟨Real.log h, ?_⟩
    rintro x ⟨n, hn, rfl⟩
    change L ≤ n at hn
    have hr : (0:ℝ) < n := by exact_mod_cast hL.trans_le hn
    have ht := Real.log_le_log (pow_pos hh n) (lo n hn)
    rw [Real.log_pow, mul_comm] at ht
    exact (le_div_iff₀ hr).2 ht

end
end TailLimit
