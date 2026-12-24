module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.InformationTheory.CirculantEntropy.ProbeUpper

/-!
# The uniform-input lower bound at any separated family of scales
-/

@[expose] public section
noncomputable section

open OMA.S_mo_176987 Finset Circulant Circulant.Conditional

namespace BinaryToeplitz.Online

set_option maxHeartbeats 950000

variable {w N : ℕ}


variable {b n : ℕ} {a g h : Fin b → ℕ} {L : ℝ}

private lemma average (p : Machine w)
    (hh : ∀ j, 0 < h j) (fit : ∀ j, n + a j + g j + h j ≤ N)
    (sep : ∀ i j, i ≠ j → a i + g i + h i < g j ∨ a j + g j + h j < g i)
    (small : (∑ j, (g j:ℝ)/h j) ≤ 2)
    (cost : ∀ j, ∀ t < n, (Fintype.card (Fin N → Bool) : ℝ) *
      ((h j:ℝ)*L/(7200*w)) ≤ ∑ x : Fin N → Bool, amount p x t (a j) (g j) (h j)) :
    (Fintype.card (Fin N → Bool) : ℝ) * ((n:ℝ)*b*L/(21600*w)) ≤
      ∑ x : Fin N → Bool, (total p x : ℝ) := by
  let D := (Fintype.card (Fin N → Bool) : ℝ)
  let f (j : Fin b) (t : ℕ) (x : Fin N → Bool) := amount p x t (a j) (g j) (h j) / (h j:ℝ)
  have hl (j : Fin b) (t : ℕ) (ht : t ∈ range n) :
      D*(L/(7200*w)) ≤ ∑ x : Fin N → Bool, f j t x := by
    have hp : (0:ℝ) < h j := by exact_mod_cast hh j
    have hd := cost j t (mem_range.mp ht)
    dsimp only [f]
    rw [← sum_div,le_div_iff₀ hp]
    change _ ≤ ∑ x : Fin N → Bool, amount p x t (a j) (g j) (h j)
    refine le_trans (le_of_eq ?_) hd
    dsimp only [D]
    ring
  have hu (x : Fin N → Bool) :
      (∑ j, ∑ t ∈ range n, f j t x) ≤ 3 * (total p x : ℝ) :=
    le_trans (weighted_total p x n hh fit sep)
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have hm : D*((n:ℝ)*b*L/(21600*w))*3 ≤ (∑ x : Fin N → Bool, (total p x : ℝ))*3 := by
    calc
      _ = ∑ _j : Fin b, ∑ _t ∈ range n, D*(L/(7200*w)) := by
        rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_const,card_range,nsmul_eq_mul]
        ring
      _ ≤ ∑ j, ∑ t ∈ range n, ∑ x, f j t x :=
        sum_le_sum fun j _ => sum_le_sum (hl j)
      _ = ∑ x, ∑ j, ∑ t ∈ range n, f j t x := by
        have hk (j : Fin b) : (∑ t ∈ range n, ∑ x, f j t x) =
            ∑ x, ∑ t ∈ range n, f j t x := sum_comm
        simp_rw [hk]
        rw [sum_comm]
      _ ≤ ∑ x : Fin N → Bool, 3 * (total p x : ℝ) := sum_le_sum fun x _ => hu x
      _ = _ := by rw [← mul_sum,mul_comm]
  exact (mul_le_mul_iff_left₀ (by norm_num : (0:ℝ) < 3)).mp hm

/-- A single fixed F works for every correct deterministic algorithm.
The number of cells may vary with w. The scales and F do not. -/
theorem scale_family (e g : Fin b → ℕ)
    (fit : ∀ j, n + 2^e j * e j + g j + 2^e j ≤ N)
    (sep : ∀ i j, i ≠ j → 2^e i * e i + g i + 2^e i < g j ∨
      2^e j * e j + g j + 2^e j < g i)
    (small : (∑ j, (g j:ℝ)/2^e j) ≤ 2)
    (big : ∀ j, 2400 ≤ (2:ℝ)^e j * L)
    (level : ∀ j, L ≤ 4*(e j:ℝ)) :
    ∃ F : Fin N → Bool, ∀ w : ℕ, 1 ≤ w → ∀ p : Machine w, Correct F p →
      (Fintype.card (Fin N → Bool) : ℝ) * ((n:ℝ)*b*L/(21600*w)) ≤
        ∑ x : Fin N → Bool, (total p x : ℝ) := by
  obtain ⟨F,hF⟩ := simultaneous (N:=N) e g (by
    intro j
    have h' := fit j
    omega) sep
  refine ⟨F,fun w hw p ok => ?_⟩
  refine average (a:=fun j => 2^e j * e j) (h:=fun j => 2^e j) p
    (fun j => by positivity) fit sep (by simpa using small) ?_
  intro j t ht
  obtain ⟨M,_,_,he,place⟩ := hF j
  have ft : t + 2^e j * e j + g j + 2^e j ≤ N := by
    have hj := fit j
    omega
  refine transfer_lower ft place ?_ ?_ hw ok
  · push_cast
    nlinarith [mul_le_mul_of_nonneg_left (level j) (by positivity : 0 ≤ (2:ℝ)^e j)]
  · simpa using big j

end BinaryToeplitz.Online
end
