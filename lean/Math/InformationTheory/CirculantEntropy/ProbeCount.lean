module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.InformationTheory.CirculantEntropy.ProbeLower

/-!
# Charging a transferred cell to its first later visit
-/

@[expose] public section
noncomputable section

open OMA.S_mo_176987 Finset Circulant Circulant.Conditional

namespace BinaryToeplitz.Online

set_option maxHeartbeats 950000

variable {w N : ℕ}


/-- A third-block charge goes to time r only if an address occurred
in the first block and there was no intervening visit after that block. -/
def charge (p : Machine w) (x : Fin N → Bool) (r : ℕ) (c : Cell w)
    (t a g h : ℕ) : Prop :=
  t+a+g ≤ r ∧ r < t+a+g+h ∧ visits p x c t (t+a) ∧ ¬visits p x c (t+a) r

open scoped Classical in
def toll (p : Machine w) (x : Fin N → Bool) (r : ℕ) (c : Cell w)
    (t a g h : ℕ) : ℝ :=
  (if t+a ≤ r ∧ r < t+a+g then 1 else 0) +
  (if charge p x r c t a g h then 1 else 0)

lemma toll_nonneg (p : Machine w) (x : Fin N → Bool) (r : ℕ) (c : Cell w)
    (t a g h : ℕ) : 0 ≤ toll p x r c t a g h := by
  unfold toll
  split_ifs <;> norm_num

private lemma first_touch (p : Machine w) (x : Fin N → Bool) {c : Cell w} {t a g h : ℕ}
    (fit : t+a+g+h ≤ N) (hc : c ∈ sent (transfer p x t (t+a) (t+a+g+h))) :
    ∃ r ∈ range N, c ∈ (runAt p x r).touched ∧ 1 ≤ toll p x r c t a g h := by
  classical
  obtain ⟨hf,hv⟩ := (sent_iff p x t (t+a) (t+a+g+h) c).mp hc
  unfold visits at hv
  let r := Nat.find hv
  obtain ⟨hs,he,ht⟩ := Nat.find_spec hv
  change t+a ≤ r at hs
  change r < t+a+g+h at he
  have hn : ¬ visits p x c (t+a) r := by
    rintro ⟨u,hu,hur,hc'⟩
    exact Nat.find_min hv hur ⟨hu,by omega,hc'⟩
  refine ⟨r,mem_range.mpr (by omega),ht,?_⟩
  unfold toll
  by_cases hr : r < t+a+g
  · rw [ite_eq_left ⟨hs,hr⟩]
    split <;> norm_num
  · have hd : charge p x r c t a g h := ⟨by omega,he,hf,hn⟩
    simp [hd,hr]

/-- A transferred address contributes at least one unit to the sum of
the two charges. The upper bound only uses distinct cells per update. -/
theorem amount_upper (p : Machine w) (x : Fin N → Bool) {t a g h : ℕ}
    (fit : t+a+g+h ≤ N) :
    amount p x t a g h ≤
      ∑ r ∈ range N, ∑ c ∈ (runAt p x r).touched, toll p x r c t a g h := by
  classical
  let S := sent (transfer p x t (t+a) (t+a+g+h))
  let f (r : ℕ) (c : Cell w) :=
    if c ∈ (runAt p x r).touched then toll p x r c t a g h else (0:ℝ)
  have hf (r : ℕ) (c : Cell w) : 0 ≤ f r c := by
    unfold f
    split
    · exact toll_nonneg ..
    · exact le_rfl
  calc
    _ = ∑ _c ∈ S, (1:ℝ) := by simp [S,amount]
    _ ≤ ∑ c ∈ S, ∑ r ∈ range N, f r c := by
      refine Finset.sum_le_sum fun c hc => ?_
      obtain ⟨r,hr,hm,hg⟩ := first_touch p x fit hc
      exact le_trans (by simpa only [f, hm, ite_true] using hg : 1 ≤ f r c)
        (single_le_sum (f:=fun i => f i c) (fun i _ => hf i c) hr)
    _ ≤ ∑ c, ∑ r ∈ range N, f r c :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun c _ _ => sum_nonneg fun i _ => hf i c)
    _ = _ := by
      rw [sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [f,← sum_filter]
      have ht : univ.filter (fun c => c ∈ (runAt p x r).touched) = (runAt p x r).touched := by
        ext c
        simp
      rw [ht]

end BinaryToeplitz.Online
end
