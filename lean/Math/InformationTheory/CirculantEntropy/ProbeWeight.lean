module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.InformationTheory.CirculantEntropy.ProbeCount

/-!
# A probe can be charged outside the gap at only one scale
-/

@[expose] public section
noncomputable section

open OMA.S_mo_176987 Finset Circulant Circulant.Conditional

namespace BinaryToeplitz.Online

set_option maxHeartbeats 950000

variable {w N : ℕ}


/-- At most d starting times put r inside a block of length d beginning
at a fixed offset from the start. -/
lemma start_count (r off d n : ℕ) (b : ℕ → Prop) [DecidablePred b]
    (inside : ∀ t, b t → t+off ≤ r ∧ r < t+off+d) :
    (∑ t ∈ range n, if b t then (1:ℝ) else 0) ≤ d := by
  rw [← Finset.sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have hs : (range n).filter b ⊆ Ico (r+1-(off+d)) (r+1-off) := by
    intro t ht
    have hi := inside t (Finset.mem_filter.mp ht).2
    rw [Finset.mem_Ico]
    omega
  have hc := card_le_card hs
  rw [Nat.card_Ico] at hc
  exact_mod_cast (show ((range n).filter b).card ≤ d by omega)

def eligible (p : Machine w) (x : Fin N → Bool) (r : ℕ) (c : Cell w)
    (a g h : ℕ) := ∃ t, charge p x r c t a g h

private lemma incompatible (p : Machine w) (x : Fin N → Bool) (r : ℕ) (c : Cell w)
    {a g h a' g' h' : ℕ} (sep : a+g+h < g') :
    eligible p x r c a g h → ¬eligible p x r c a' g' h' := by
  rintro ⟨t,ht₀,ht,⟨u,hu,hu',hc⟩,_⟩ ⟨s,hs,_,_,hn⟩
  exact hn ⟨u,by omega,by omega,hc⟩

open scoped Classical in
private lemma one_scale (p : Machine w) (x : Fin N → Bool) (r : ℕ) (c : Cell w)
    (a g h n : ℕ) (hh : 0 < h) :
    (∑ t ∈ range n, toll p x r c t a g h / h) ≤
      (g:ℝ)/h + (if eligible p x r c a g h then 1 else 0) := by
  have hg := start_count r a g n (fun t => t+a ≤ r ∧ r < t+a+g) (fun _ hb => hb)
  have ht := start_count r (a+g) h n (fun t => charge p x r c t a g h) (by
    intro t hd
    unfold charge at hd
    omega)
  rw [← sum_div]
  unfold toll
  rw [sum_add_distrib,add_div]
  refine add_le_add (div_le_div_of_nonneg_right hg (by positivity)) ?_
  by_cases he : eligible p x r c a g h
  · rw [ite_eq_left he, div_le_iff₀ (by positivity : (0:ℝ) < h), one_mul]
    exact ht
  · have hz (t : ℕ) : ¬ charge p x r c t a g h := fun h' => he ⟨t,h'⟩
    simp [he,hz]

variable {b : ℕ} {a g h : Fin b → ℕ}

/-- At most one scale admits any third-block charge. At every scale the
total weight of the gap charges at (r,c) is at most g/h. -/
theorem one_probe (p : Machine w) (x : Fin N → Bool) (r : ℕ) (c : Cell w)
    (n : ℕ) (hh : ∀ j, 0 < h j)
    (sep : ∀ i j, i ≠ j → a i + g i + h i < g j ∨ a j + g j + h j < g i) :
    (∑ j, ∑ t ∈ range n, toll p x r c t (a j) (g j) (h j) / (h j:ℝ)) ≤
      (∑ j, (g j:ℝ)/h j) + 1 := by
  classical
  let e j := eligible p x r c (a j) (g j) (h j)
  have hs : (univ.filter e).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    have hi' := (Finset.mem_filter.mp hi).2
    have hj' := (Finset.mem_filter.mp hj).2
    by_contra hij
    rcases sep i j hij with h' | h'
    · exact incompatible p x r c h' hi' hj'
    · exact incompatible p x r c h' hj' hi'
  have he : (∑ j, if e j then (1:ℝ) else 0) ≤ 1 := by
    rw [← Finset.sum_filter, sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast hs
  have hl := sum_le_sum (s:=univ) fun j _ => one_scale p x r c (a j) (g j) (h j) n (hh j)
  rw [sum_add_distrib] at hl
  exact hl.trans (add_le_add le_rfl he)

end BinaryToeplitz.Online
end
