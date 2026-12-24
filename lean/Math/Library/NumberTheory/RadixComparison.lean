module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Bits
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Comparing bounded coefficient arrays by integer arithmetic

Encode a finite family of coefficients as digits with a spare high bit.
If the difference of two encodings has no high bit set and subtraction
does not truncate, each coefficient of the subtrahend is at most the
corresponding coefficient of the minuend. The index map can be sparse.
-/

@[expose] public section
open Finset
/- A comparison by integer arithmetic. A word has L digits in radix
2^(b+1), with the high bit of each digit reserved for detecting borrows. -/

namespace RadixComparison

def digit (B x k : ℕ) := x / B^k % B

def flags (b L : ℕ) :=
  let B := 2^(b+1)
  2^b * ((B^L - 1) / (B-1))

lemma flags_step (b L : ℕ) : flags b (L+1) = 2^b + 2^(b+1) * flags b L := by
  let B := 2^(b+1)
  have b2 : 1 < B := one_lt_pow₀ (by decide) (by omega)
  have s : B^(L+1) - 1 = B^L-1 + B^L * (B-1) := by
    have e : 1 ≤ B^L := one_le_pow₀ b2.le
    rw [pow_succ,Nat.mul_sub, mul_one]
    have := Nat.mul_le_mul_left (B^L) b2.le
    omega
  have q (i : ℕ) : (B^i-1)/(B-1) * (B-1) = B^i-1 := by
    induction i with
    | zero => simp
    | succ i ih =>
      have z : B^(i+1) - 1 = B^i-1 + B^i * (B-1) := by
        have e : 1 ≤ B^i := one_le_pow₀ b2.le
        rw [pow_succ,Nat.mul_sub,mul_one]
        have := Nat.mul_le_mul_left (B^i) b2.le
        omega
      rw [z,Nat.add_mul_div_right _ _ (by omega),add_mul,ih]
  change 2^b*((B^(L+1)-1)/(B-1)) = 2^b + B * (2^b*((B^L-1)/(B-1)))
  have u := q L
  rw [s,Nat.add_mul_div_right _ _ (by omega)]
  have t : (B^L-1)/(B-1)+B^L = 1+B*((B^L-1)/(B-1)) := by
    have h := Nat.mul_le_mul_right ((B^L-1)/(B-1)) b2.le
    rw [one_mul] at h
    have : 1 ≤ B^L := one_le_pow₀ b2.le
    rw [mul_comm,Nat.sub_mul,one_mul] at u
    omega
  rw [t]
  ring

lemma flags_digit (b : ℕ) {k L : ℕ} (h : k < L) :
    digit (2^(b+1)) (flags b L) k = 2^b := by
  have lt : 2^b < (2:ℕ)^(b+1) := pow_lt_pow_right₀ (by decide) (by omega)
  induction k generalizing L with
  | zero =>
    cases L with
    | zero => omega
    | succ L =>
      rw [flags_step,digit,pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lt]
  | succ k ih =>
    cases L with
    | zero => omega
    | succ L =>
      rw [flags_step,digit,pow_succ' (2^(b+1):ℕ) k,← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt lt,zero_add]
      exact ih (by omega)

lemma bit (b u k : ℕ) :
    (digit (2^(b+1)) u k).testBit b = u.testBit (b+(b+1)*k) := by
  rw [digit,← pow_mul,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow]
  simp

lemma clear_bit {b L k x : ℕ} (h : k < L) (z : x &&& flags b L = 0) :
    digit (2^(b+1)) x k < 2^b := by
  have t := congrArg (fun u : ℕ => u.testBit (b+(b+1)*k)) z
  change (x &&& flags b L).testBit _ = Nat.testBit 0 _ at t
  rw [Nat.testBit_and,← bit,← bit,flags_digit b h,Nat.testBit_two_pow_self] at t
  by_contra! w
  have e := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt w
    (Nat.mod_lt _ (show (0:ℕ)<2^(b+1) by positivity))
  simp [e] at t

lemma digit_le {b k x y : ℕ} (u : digit (2^(b+1)) y k < 2^b)
    (v : digit (2^(b+1)) x k < 2^b) :
    digit (2^(b+1)) y k ≤ digit (2^(b+1)) (y+x) k := by
  let B := 2^(b+1)
  have e : B = 2^b * 2 := pow_succ _ _
  change y / B^k % B < 2^b at u
  change x / B^k % B < 2^b at v
  change y / B^k % B ≤ (y+x) / B^k % B
  have z : 0 < B^k := by unfold B; positivity
  rw [Nat.add_div z]
  split
  · rw [Nat.add_mod _ 1, Nat.add_mod (y / B^k),Nat.mod_eq_of_lt (show 1<B by omega),
        Nat.mod_eq_of_lt (show y / B^k % B + x / B^k % B < B by omega),
        Nat.mod_eq_of_lt (show y / B^k % B + x / B^k % B + 1 < B by omega)]
    omega
  · rw [add_zero,Nat.add_mod,Nat.mod_eq_of_lt (show y / B^k % B + x / B^k % B < B by omega)]
    omega

end RadixComparison


namespace RadixComparison

variable {ι : Type*} [DecidableEq ι] {s : Finset ι} {c idx : ι → ℕ}

/-- A digit of the encoding. The bound on the sum of coefficients
ensures that all lower powers combined fit below the selected place. -/
lemma lookup {B : ℕ} (hB : 1 < B) (hc : ∑ j ∈ s, c j < B)
    (hi : Set.InjOn idx s) {i : ι} (h : i ∈ s) :
    digit B (∑ j ∈ s, c j * B ^ idx j) (idx i) = c i := by
  let L := (s.erase i).filter (fun j => idx j < idx i)
  let H := (s.erase i).filter (fun j => ¬ idx j < idx i)
  have z : 0 < B := by omega
  have a : (∑ j ∈ L, c j * B ^ idx j) < B ^ idx i := by
    by_cases e : idx i = 0
    · simp [L,e]
    calc
      _ ≤ (∑ j ∈ L, c j)*B^(idx i-1) := by
        rw [sum_mul]
        refine sum_le_sum fun j hj => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right z ?_)
        have := (mem_filter.mp hj).2
        omega
      _ < B * B^(idx i-1) := by
        have sub : L ⊆ s := (filter_subset _ _).trans (erase_subset _ _)
        exact Nat.mul_lt_mul_of_pos_right
          ((sum_le_sum_of_subset sub).trans_lt hc) (by positivity)
      _ = _ := by rw [← pow_succ',Nat.sub_add_cancel (by omega)]
  have b : B^(idx i+1) ∣ ∑ j ∈ H, c j * B ^ idx j := by
    apply dvd_sum
    intro j hj
    obtain ⟨hs,hg⟩ := mem_filter.mp hj
    obtain ⟨ne,hj'⟩ := mem_erase.mp hs
    have r : idx j ≠ idx i := fun he => ne (hi hj' h he)
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _
  obtain ⟨t,ht⟩ := b
  have u : c i < B := (single_le_sum (f:=c) (fun _ _ => Nat.zero_le _) h).trans_lt hc
  have eq : (∑ j ∈ s, c j * B ^ idx j) =
      (∑ j ∈ L, c j * B ^ idx j) + B ^ idx i * (c i + B*t) := by
    have decomp := sum_filter_add_sum_filter_not (s.erase i)
      (fun j => idx j < idx i) (fun j => c j * B ^ idx j)
    change (∑ j ∈ L, c j * B ^ idx j) + (∑ j ∈ H, c j * B ^ idx j) = _ at decomp
    rw [← sum_erase_add _ _ h,← decomp,ht,pow_succ]
    ring
  rw [eq,digit,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt a,
      zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt u]

end RadixComparison


namespace RadixComparison

variable {ι : Type*} [DecidableEq ι] {s : Finset ι} {p q idx : ι → ℕ}

def encode (b : ℕ) (s : Finset ι) (idx p : ι → ℕ) :=
  ∑ i ∈ s, p i * (2^(b+1)) ^ idx i

/-- One comparison of two words and one mask test suffice. -/
theorem coeff_le {b L : ℕ} (hi : Set.InjOn idx s) (hl : ∀ i ∈ s, idx i < L)
    (hp : ∑ i ∈ s, p i < 2^b) (hq : ∑ i ∈ s, q i < 2^b)
    (h : encode b s idx q ≤ encode b s idx p)
    (e : (encode b s idx p - encode b s idx q) &&& flags b L = 0)
    {i : ι} (w : i ∈ s) : q i ≤ p i := by
  have z : 1 < (2:ℕ)^(b+1) := one_lt_pow₀ (by decide) (by omega)
  have v : 2^b < (2:ℕ)^(b+1) := pow_lt_pow_right₀ (by decide) (by omega)
  have a : digit (2^(b+1)) (encode b s idx p) (idx i) = p i := lookup z (hp.trans v) hi w
  have c : digit (2^(b+1)) (encode b s idx q) (idx i) = q i := lookup z (hq.trans v) hi w
  have u := c.trans_lt ((single_le_sum (f:=q) (fun _ _ => Nat.zero_le _) w).trans_lt hq)
  have t := digit_le u (clear_bit (hl i w) e)
  rwa [Nat.add_sub_of_le h,c,a] at t

end RadixComparison
