module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.InformationTheory.CirculantEntropy.ProbeWeight

/-!
# Summing the charges over every update
-/

@[expose] public section
noncomputable section

open OMA.S_mo_176987 Finset Circulant Circulant.Conditional

namespace BinaryToeplitz.Online

set_option maxHeartbeats 950000

variable {w N : ℕ}


/-- Exchange a sum over scales and starts with one over probe events. -/
private lemma reverse_sums {ι κ α β : Type} (u : Finset ι) (v : Finset κ)
    (s : Finset α) (T : α → Finset β) (f : ι → κ → α → β → ℝ) :
    (∑ j ∈ u, ∑ t ∈ v, ∑ r ∈ s, ∑ c ∈ T r, f j t r c) =
      ∑ r ∈ s, ∑ c ∈ T r, ∑ j ∈ u, ∑ t ∈ v, f j t r c := by
  have k (j : ι) : (∑ t ∈ v, ∑ r ∈ s, ∑ c ∈ T r, f j t r c) =
      ∑ r ∈ s, ∑ c ∈ T r, ∑ t ∈ v, f j t r c := by
    rw [sum_comm]
    exact sum_congr rfl (fun r _ => sum_comm)
  simp_rw [k]
  rw [sum_comm]
  exact sum_congr rfl (fun r _ => sum_comm)

variable {b : ℕ} {a g h : Fin b → ℕ}

theorem weighted_total (p : Machine w) (x : Fin N → Bool) (n : ℕ)
    (hh : ∀ j, 0 < h j)
    (fit : ∀ j, n + a j + g j + h j ≤ N)
    (sep : ∀ i j, i ≠ j → a i + g i + h i < g j ∨ a j + g j + h j < g i) :
    (∑ j, ∑ t ∈ range n, amount p x t (a j) (g j) (h j) / h j) ≤
      ((∑ j, (g j:ℝ)/h j) + 1) * total p x := by
  let f := fun j t r c => toll p x r c t (a j) (g j) (h j) / h j
  calc
    _ ≤ ∑ j, ∑ t ∈ range n,
        ∑ r ∈ range N, ∑ c ∈ (runAt p x r).touched, f j t r c := by
      refine sum_le_sum fun j _ => sum_le_sum fun t ht => ?_
      have hf : t + a j + g j + h j ≤ N := by
        have hj := fit j
        rw [mem_range] at ht
        omega
      simpa only [sum_div,f] using div_le_div_of_nonneg_right (amount_upper p x hf)
        (by positivity : (0:ℝ) ≤ h j)
    _ = ∑ r ∈ range N, ∑ c ∈ (runAt p x r).touched, ∑ j, ∑ t ∈ range n, f j t r c :=
      reverse_sums _ _ _ (fun r => (runAt p x r).touched) f
    _ ≤ ∑ r ∈ range N, ∑ _c ∈ (runAt p x r).touched, ((∑ j, (g j:ℝ)/h j) + 1) :=
      sum_le_sum fun r _ => sum_le_sum fun c _ => one_probe p x r c n hh sep
    _ = _ := by
      unfold total
      rw [Nat.cast_sum,Finset.mul_sum]
      apply sum_congr rfl
      intro r _
      rw [sum_const,nsmul_eq_mul,mul_comm]

end BinaryToeplitz.Online
end
