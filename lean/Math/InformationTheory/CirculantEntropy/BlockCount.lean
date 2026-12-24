module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.InformationTheory.CirculantEntropy.ConditionalEntropy

/-!
# Exact counts for the rectangular binary blocks in Section 2
-/

@[expose] public section
noncomputable section

open OMA.S_mo_176987 Finset Circulant Circulant.Conditional

namespace Circulant.BlockCount

set_option maxHeartbeats 950000

variable {n s L d : ℕ}

def event (hn : 0 < n) (L d : ℕ) (a : Fin s → B) : Finset (Bits n) :=
  univ.filter fun r => ∀ j : Fin n, L ≤ j.val → j.val < L + d →
    (∑ i, a i * (bit (r (shiftIdx n hn i.val j)) : B)) = 0

/-- Every nonempty fibre of the binary linear observation injects into the
zero fibre by adding one of its elements. This also handles a zero row. -/
theorem at_least (hn : 0 < n) (hfit : L + d ≤ n) (a : Fin s → B) :
    2^(n-d) ≤ (event hn L d a).card := by
  let observe (r : Bits n) (k : Fin d) :=
    ∑ i, a i * (bit (r (shiftIdx n hn i.val ⟨L+k.val,by omega⟩)) : B)
  have bound (y : Fin d → B) :
      (univ.filter fun r => observe r = y).card ≤ (event hn L d a).card := by
    by_cases hex : ∃ x, observe x = y
    · obtain ⟨x,rfl⟩ := hex
      let tr (r : Bits n) : Bits n := fun j => xor (r j) (x j)
      have inverse (r : Bits n) : tr (tr r) = r := by
        funext i
        simp only [tr]
        cases r i <;> cases x i <;> rfl
      have hi : Function.Injective tr := Function.LeftInverse.injective (g:=tr) inverse
      refine card_le_card_of_injOn tr ?_ hi.injOn
      intro r hr
      have he : observe r = observe x := (mem_filter.mp hr).2
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      intro j hj hj'
      let k : Fin d := ⟨j.val-L,by omega⟩
      have hjk : (⟨L+k.val, by omega⟩ : Fin n) = j := by
        apply Fin.ext
        simp [k,Nat.add_sub_of_le hj]
      have hsum := congrFun he k
      simp only [observe,hjk] at hsum
      have diff : ∀ u v : Bool, (bit (xor u v) : B) = (bit u : B) - bit v := by decide
      simp only [tr,diff,mul_sub,sum_sub_distrib]
      exact sub_eq_zero.mpr hsum
    · have hz : (univ.filter fun r => observe r = y) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro r h
        exact hex ⟨r,(mem_filter.mp h).2⟩
      rw [hz,card_empty]
      exact Nat.zero_le _
  have hcount := sum_le_sum (s:=univ) (fun y _ => bound y)
  rw [sum_card_fiberwise_eq_card_filter] at hcount
  have hh : 2^n ≤ 2^d * (event hn L d a).card := by
    simpa [Bits,B,ZMod.card] using hcount
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^d by positivity)
  rw [← pow_add,Nat.add_sub_of_le (by omega : d ≤ n)]
  exact hh

/-- A nonzero row has exactly probability 2^(-d) of annihilating
the specified block, even though the entries overlap. -/
theorem exact_count (hn : 0 < n) (hs : 0 < s) (hL : s ≤ L) (hfit : L+d ≤ n)
    (a : Fin s → B) (ha : a ≠ 0) :
    (event hn L d a).card = 2^(n-d) :=
  le_antisymm (blockKernel n s L d hn hs hL hfit a ha) (at_least hn hfit a)


/-- The exceptional first rows for the 22 rectangular blocks. -/
def bad (s : ℕ) (hn : 0 < n) : Finset (Bits n) :=
  univ.biUnion fun b : Fin 22 =>
    ((univ : Finset (Fin s → B)).erase 0).biUnion (event hn (start s b) (s+15))

/-- Keep the exact number of nonzero rows in the union bound. -/
theorem bad_bound (hn : 0 < n) (hs : 0 < s) (h : fit s n) :
    (bad s hn).card ≤ 22 * ((2^s - 1) * 2^(n-(s+15))) ∧
    2^15 * (bad s hn).card < 22 * 2^n ∧ 1000 * (bad s hn).card < 2^n := by
  let T := (univ : Finset (Fin s → B)).erase 0
  have hT : T.card = 2^s - 1 := by
    unfold T
    rw [card_erase_of_mem (mem_univ _)]
    simp [B,ZMod.card]
  have hb (b : Fin 22) :
      (T.biUnion (event hn (start s b) (s+15))).card ≤ (2^s - 1) * 2^(n-(s+15)) := by
    rw [← hT]
    apply card_biUnion_le_card_mul
    intro a ha
    exact (exact_count hn hs (Nat.le_add_right _ _) (start_end b h) a
      (mem_erase.mp ha).1).le
  have hu : (bad s hn).card ≤ 22 * ((2^s - 1) * 2^(n-(s+15))) := by
    simpa [bad,T] using card_biUnion_le_card_mul univ _ _ (fun b _ => hb b)
  have hu' : (bad s hn).card < 22 * (2^s * 2^(n-(s+15))) := by
    refine hu.trans_lt (Nat.mul_lt_mul_of_pos_left ?_ (by decide))
    exact Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (by positivity) (by decide)) (by positivity)
  have hv := Nat.mul_lt_mul_of_pos_left hu' (show 0 < 2^15 by decide)
  rw [mul_left_comm (2^15) 22,←pow_add,←pow_add,
    show 15+(s+(n-(s+15)))=n by unfold fit at h; omega] at hv
  exact ⟨hu,hv,by omega⟩

end Circulant.BlockCount
end
