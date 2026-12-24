module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.InformationTheory.CirculantEntropy.ProbeMean

/-!
# An explicit schedule of separated power-of-two scales
-/

@[expose] public section
noncomputable section

open OMA.S_mo_176987 Finset Circulant Circulant.Conditional

namespace BinaryToeplitz.Online

set_option maxHeartbeats 950000

variable {w N : ℕ}


namespace Schedule

/-- D will be the bit-length of N. The exponent is increased by at
least 2 log₂ D + 2. All schedules are independent of the word size. -/
def stride (D : ℕ) := 2*Nat.log 2 D + 4
def count (D : ℕ) := (D/4)/stride D + 1
def power (D : ℕ) (j : Fin (count D)) := D/4 + 1 + j.val * stride D
def delay (D : ℕ) (j : Fin (count D)) := 2^power D j / D + 1

variable {D : ℕ}

lemma stride_pos (D : ℕ) : 0 < stride D := by unfold stride; omega

lemma count_cost (D : ℕ) : D ≤ 4 * stride D * count D := by
  have hd : D/4 < stride D * count D := Nat.lt_mul_div_succ _ (stride_pos D)
  rw [mul_assoc]
  omega

lemma level (j : Fin (count D)) : D ≤ 4 * power D j := by
  unfold power
  omega

lemma top (j : Fin (count D)) : power D j ≤ 2*(D/4)+1 := by
  have hj : j.val ≤ D/4 / stride D := Nat.le_of_lt_succ j.isLt
  have hi := (Nat.mul_le_mul_right (stride D) hj).trans (Nat.div_mul_le_self (D/4) (stride D))
  unfold power
  omega

private lemma growth (q : ℕ) (hq : 16 ≤ q) : 8*q+10 ≤ 2^q := by
  induction q, hq using Nat.le_induction with
  | base => norm_num
  | succ q h ih => rw [pow_succ]; omega

lemma wide (hd : 65 ≤ D) : 2 * (D+2) ≤ 2^(D/4) := by
  have := growth (D/4) (by omega)
  omega

lemma height (hd : 65 ≤ D) (j : Fin (count D)) : D ≤ 2 ^ power D j := by
  have hl := level j
  exact le_trans (le_trans (by omega : D ≤ 2 * (D+2)) (wide hd))
    (Nat.pow_le_pow_right (by decide) (by omega))

lemma short (hd : 65 ≤ D) (j : Fin (count D)) : delay D j ≤ 2^power D j := by
  have hh := height hd j
  have hp : 2^power D j / D < 2^power D j :=
    (Nat.div_lt_iff_lt_mul (by omega)).mpr (by nlinarith)
  exact hp

lemma length_bound (hd : 65 ≤ D) (j : Fin (count D)) :
    2^power D j * power D j + delay D j + 2^power D j ≤ 2^power D j * (D+2) := by
  have ht := top j
  have he := Nat.mul_le_mul_left (2^power D j) (show power D j ≤ D by omega)
  have hs := short hd j
  rw [Nat.mul_add _ D 2]
  omega

lemma fit (hd : 65 ≤ D) (hn : 2^(D-1) ≤ N) (j : Fin (count D)) :
    N/2 + 2^power D j * power D j + delay D j + 2^power D j ≤ N := by
  have ht := top j
  have hs := length_bound hd j
  have hp : 2^power D j * (2*(D+2)) ≤ N := calc
    _ ≤ 2^power D j * 2^(D/4) := Nat.mul_le_mul_left _ (wide hd)
    _ = 2^(power D j + D/4) := (pow_add _ _ _).symm
    _ ≤ 2^(D-1) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ N := hn
  rw [← mul_assoc,mul_right_comm] at hp
  omega

lemma wide_gap (D : ℕ) : 4*D^2 ≤ 2^stride D := by
  have hl : D ≤ 2^(Nat.log 2 D + 1) :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) D).le
  calc
    _ ≤ 4*(2^(Nat.log 2 D + 1))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl _)
    _ = 2^stride D := by
      rw [show (4:ℕ) = 2^2 by decide, ← pow_mul, ← pow_add]
      unfold stride
      congr 1
      omega

lemma separated (hd : 65 ≤ D) {i j : Fin (count D)} (hij : i < j) :
    2^power D i * power D i + delay D i + 2^power D i < delay D j := by
  have hp : power D i + stride D ≤ power D j := by
    have hm := Nat.mul_le_mul_right (stride D) (show i.val+1 ≤ j.val from hij)
    rw [Nat.add_mul,one_mul] at hm
    unfold power
    omega
  have hr : 2^power D i * (D+2) * D ≤ 2^power D j := by
    rw [mul_assoc]
    calc
      _ ≤ 2^power D i * 2^stride D :=
        Nat.mul_le_mul_left _ (le_trans (by nlinarith : (D+2)*D ≤ 4*D^2) (wide_gap D))
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) hp
  exact Nat.lt_succ_of_le ((length_bound hd i).trans ((Nat.le_div_iff_mul_le (by omega)).mpr hr))

end Schedule

end BinaryToeplitz.Online
end
