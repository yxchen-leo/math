module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.SieveChain
public import Math.Geometry.RecordTriangles.DirectionEstimate

/-!
# Two short comparisons

At 189 and 315 the coarse cancellation of the divisor count against H
loses too much. Use the split part to compute H and verify the divisor
count from a separate factorization of the square.
-/

@[expose] public section
namespace LatticeTriangles.Sieve
open LatticeDivisors OMA.R_oeis_a372916_R1_H2_R1
set_option autoImplicit false
variable {m n L : ℕ}

theorem exactH (hn : 0 < n) (hc : clean (n/D n)) :
    H n = D n * mass (2*n/D n) := by
  have hd := Marks.split_selected hn hc
  have hp := Weight.parts (show 0 < 2*n by omega)
  rw [hd] at hp
  have he : 2*n/D n = Weight.core (2*n) := calc
    2*n/D n = (D n * Weight.core (2*n))/D n := congrArg (· / D n) hp.symm
    _ = _ := Nat.mul_div_cancel_left _ (Nat.pos_of_dvd_of_pos (Marks.selection n).1 hn)
  have h := (H_formula hn).2
  rw [hd,Weight.mass_sum] at h
  rw [he,mass]
  apply Nat.cast_injective (R := ℝ)
  rw [Nat.cast_mul,Nat.cast_sum]
  exact h

def refined (n L : ℕ) : Bool :=
  let a := factors (2*n)
  let b := factors (2*n/D n)
  let c := factors (n^2)
  checkedInputs n a b && noSplits b && certified (n^2) c &&
    decide (top n a b + (blocks c).length < L + D n * value b)

theorem short_comparison (hm : m < n) (hu : n ≤ 5000000)
    (h : (acceptEarlier m L && refined n L) = true) : Earlier n := by
  rw [Bool.and_eq_true] at h
  obtain ⟨h₁,h₂,h₃,h₄⟩ := earlier_sound h.1
  have hs := h.2
  simp only [refined,Bool.and_eq_true,decide_eq_true_eq] at hs
  obtain ⟨⟨⟨ha,hb⟩,hc⟩,hs⟩ := hs
  have ht := (scores hu ha).2
  have hn : 0 < n := by omega
  rw [certified_count hc,certified_mass (inputs_ok ha).2,
    ← exactH hn (inputs_clean hn ha hb)] at hs
  exact ⟨m,h₁,hm,h₂,h₃,by omega⟩

set_option maxHeartbeats 1600000 in
theorem at189 : Earlier 189 :=
  short_comparison (m := 180) (L := 55544) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 1600000 in
theorem at315 : Earlier 315 :=
  short_comparison (m := 312) (L := 155524) (by decide) (by decide) (by decide +kernel)

theorem finish (h : Covers 96 5000000) : H2 := by
  intro n hn hu hd
  by_cases h₁ : n = 189
  · subst n
    exact at189
  by_cases h₂ : n = 315
  · subst n
    exact at315
  exact h n ⟨hn,hd,h₁,h₂⟩ (by omega) hu

end LatticeTriangles.Sieve
end
