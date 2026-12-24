module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Nat.Prime.Basic

/-!
# Computing a row of partition numbers with one integer

`PackedPartitions.pack` uses one exact radix division per permitted part
size. Its low-order digits encode the largest indices. The universal
theorem `card_eq` relates the computation to `Nat.Partition` without
enumerating the partitions. The lemmas `scan_ok` and `checked_range`
also verify lists of prime divisors of exact multiplicity one.
-/

@[expose] public section

namespace PackedPartitions

open scoped Classical

noncomputable section

/-- Partitions of `n` using only parts at most `k`. -/
def Small (k n : ℕ) := {p : Nat.Partition n // ∀ i ∈ p.parts, i ≤ k}

instance (k n : ℕ) : Fintype (Small k n) := by unfold Small; infer_instance

def count (k n : ℕ) : ℕ := Fintype.card (Small k n)

theorem count_all {n k : ℕ} (hn : n ≤ k) :
    count k n = Fintype.card (Nat.Partition n) := by
  let e : Small k n ≃ Nat.Partition n :=
    { toFun := fun p => p.1
      invFun := fun p => ⟨p, fun _ hi => (Nat.Partition.le_of_mem_parts hi).trans hn⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Fintype.card_congr e

theorem count_empty (k : ℕ) : count k 0 = 1 := by
  rw [count_all (Nat.zero_le k)]
  exact Fintype.card_unique

theorem count_zero (n : ℕ) : count 0 (n+1) = 0 := by
  have : IsEmpty (Small 0 (n+1)) := by
    refine ⟨fun p => ?_⟩
    have h : p.1.parts = 0 := Multiset.eq_zero_of_forall_notMem fun i hi =>
      (p.1.parts_pos hi).not_ge (p.2 i hi)
    have hs := p.1.parts_sum
    rw [h, Multiset.sum_zero] at hs
    omega
  exact Fintype.card_of_isEmpty

theorem count_le (k n : ℕ) : count k n ≤ 2 ^ (n-1) := by
  refine le_trans (Fintype.card_subtype_le (α := Nat.Partition n)
    (fun p => ∀ i ∈ p.parts, i ≤ k)) ?_
  rw [← composition_card]
  exact Fintype.card_le_of_surjective _ (Nat.Partition.ofComposition_surj (n := n))

/-- Adjoining one part of size `k+1`. -/
def insertPart (k n : ℕ) (p : Small (k+1) n) : Small (k+1) (n+(k+1)) :=
  ⟨⟨(k+1) ::ₘ p.1.parts,
      fun {i} hi => by
        rcases Multiset.mem_cons.mp hi with rfl|h
        · exact Nat.succ_pos _
        · exact p.1.parts_pos h,
      by rw [Multiset.sum_cons, p.1.parts_sum, add_comm]⟩,
    fun i hi => by
      rcases Multiset.mem_cons.mp hi with rfl|h
      · exact le_rfl
      · exact p.2 i h⟩

def withMax (k m : ℕ) := {p : Small (k+1) m // k+1 ∈ p.1.parts}
instance (k m : ℕ) : Fintype (withMax k m) := by unfold withMax; infer_instance

def dropPart (k n : ℕ) (p : withMax k (n+(k+1))) : Small (k+1) n :=
  ⟨⟨p.1.1.parts.erase (k+1),
      fun {_} hi => p.1.1.parts_pos (Multiset.mem_of_mem_erase hi),
      by
        have h := congrArg Multiset.sum (Multiset.cons_erase p.2)
        rw [Multiset.sum_cons, add_comm, p.1.1.parts_sum] at h
        exact Nat.add_right_cancel h⟩,
    fun i hi => p.1.2 i (Multiset.mem_of_mem_erase hi)⟩

theorem withMax_card (k n : ℕ) : Fintype.card (withMax k (n+(k+1))) = count (k+1) n := by
  let e : withMax k (n+(k+1)) ≃ Small (k+1) n :=
    { toFun := dropPart k n
      invFun := fun p => ⟨insertPart k n p, Multiset.mem_cons_self _ _⟩
      left_inv := fun p => by
        apply Subtype.ext
        apply Subtype.ext
        apply Nat.Partition.ext
        exact Multiset.cons_erase p.2
      right_inv := fun p => by
        apply Subtype.ext
        apply Nat.Partition.ext
        exact Multiset.erase_cons_head _ _ }
  exact Fintype.card_congr e

theorem withoutMax_card (k n : ℕ) :
    Fintype.card {p : Small (k+1) n // k+1 ∉ p.1.parts} = count k n := by
  let e : {p : Small (k+1) n // k+1 ∉ p.1.parts} ≃ Small k n :=
    { toFun := fun p => ⟨p.1.1, fun i hi => by
        have h := p.1.2 i hi
        have ne : i ≠ k+1 := fun eq => p.2 (eq ▸ hi)
        omega⟩
      invFun := fun p => ⟨⟨p.1, fun i hi => Nat.le_succ_of_le (p.2 i hi)⟩, fun h =>
        (Nat.not_succ_le_self k) (p.2 _ h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Fintype.card_congr e

theorem count_step (k n : ℕ) :
    count (k+1) n = count k n + if k+1 ≤ n then count (k+1) (n-(k+1)) else 0 := by
  split
  · rename_i h
    let P := fun p : Small (k+1) n => k+1 ∈ p.1.parts
    have eq : Fintype.card {p : Small (k+1) n // ¬P p} = count k n := withoutMax_card k n
    have le := Fintype.card_subtype_le P
    rw [Fintype.card_subtype_compl] at eq
    have e : Fintype.card {p : Small (k+1) n // P p} = count (k+1) (n-(k+1)) := by
      change Fintype.card (withMax k n) = _
      have u := withMax_card k (n-(k+1))
      rw [Nat.sub_add_cancel h] at u
      exact u
    change Fintype.card (Small (k+1) n) = _
    omega
  · rename_i h
    rw [count_all (show n ≤ k+1 by omega), count_all (show n ≤ k by omega), add_zero]

/-- Pack a row from the largest place (constant coefficient) downwards. -/
def digits (b k : ℕ) : ℕ → ℕ
  | 0 => count k 0
  | n+1 => digits b k n * b + count k (n+1)

theorem digits_zero (b n : ℕ) : digits b 0 n = b ^ n := by
  induction n with
  | zero => rw [digits, count_empty, pow_zero]
  | succ n ih => rw [digits, ih, count_zero, add_zero, pow_succ]

theorem digits_step (b k n : ℕ) :
    digits b (k+1) n = digits b k n +
      if k+1 ≤ n then digits b (k+1) (n-(k+1)) else 0 := by
  induction n with
  | zero => simp [digits, count_empty]
  | succ n ih =>
    rw [digits.eq_2, ih, count_step k (n+1), digits.eq_2]
    by_cases e : k+1 ≤ n
    · rw [ite_eq_left e, ite_eq_left (show k+1 ≤ n+1 by omega), ite_eq_left (show k+1 ≤ n+1 by omega),
          show n+1-(k+1) = n-(k+1)+1 by omega, digits.eq_2 (n := n-(k+1)), add_mul]
      omega
    rw [ite_eq_right e, add_zero]
    by_cases t : k+1 ≤ n+1
    · rw [ite_eq_left t, ite_eq_left t, show n+1-(k+1)=0 by omega, digits]
      omega
    · rw [ite_eq_right t, ite_eq_right t, add_zero, add_zero]

theorem digit_bound {b n : ℕ} (h : 2^n+1 < b) (k : ℕ) :
    count k n + 1 < b := by
  have h0 := (count_le k n).trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le n 1))
  omega

theorem digits_mod {b n : ℕ} (h : 2^n+1 < b) (k : ℕ) :
    digits b k n % b = count k n := by
  have e := digit_bound h k
  cases n with
  | zero => rw [digits, Nat.mod_eq_of_lt (by omega)]
  | succ n =>
    rw [digits, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

theorem digits_div {b n : ℕ} (h : 2^n+1 < b) (k d : ℕ) :
    digits b k n / b^d = if d ≤ n then digits b k (n-d) else 0 := by
  induction d generalizing n with
  | zero => simp
  | succ d ih =>
    rw [pow_succ', ← Nat.div_div_eq_div_mul]
    have hn := digit_bound h k
    cases n with
    | zero =>
      rw [digits, Nat.div_eq_of_lt (by omega : count k 0 < b), Nat.zero_div, ite_eq_right (by omega)]
    | succ n =>
      have e : 2^n+1 < b :=
        Nat.lt_of_le_of_lt (Nat.add_le_add_right
          (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ n)) 1) h
      rw [digits, mul_comm, Nat.mul_add_div (by omega : 0 < b),
          Nat.div_eq_of_lt (by omega : count k (n+1) < b), add_zero, ih e]
      simp only [Nat.succ_le_succ_iff, Nat.succ_sub_succ_eq_sub]

theorem digits_get {b n : ℕ} (h : 2^n+1 < b) {i : ℕ} (hi : i ≤ n) :
    digits b n n / b^(n-i) % b = Fintype.card (Nat.Partition i) := by
  have e : 2^i+1 < b :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide : 0 < 2) hi) 1) h
  rw [digits_div h, ite_eq_left (Nat.sub_le n i), Nat.sub_sub_self hi, digits_mod e, count_all hi]

/-- If `u = x + u / D`, floor division by `D-1` recovers `u` except at a
terminal digit string of all maximal digits. -/
theorem recover {x u D b : ℕ} (h : u = x + u / D) (hd : 1 < D)
    (hdiv : b ∣ D) (last : u % b + 1 < b) :
    x * D / (D - 1) = u := by
  have ht : u % D < D - 1 := by
    have upper := Nat.mod_lt u (by omega : 0 < D)
    by_contra hn
    have one : u % D + 1 = D := by omega
    have hv := congrArg (fun t => t % b) one
    change (u % D + 1) % b = D % b at hv
    rw [Nat.mod_eq_zero_of_dvd hdiv, Nat.add_mod, Nat.mod_mod_of_dvd _ hdiv,
        Nat.mod_eq_of_lt (show 1 < b by omega), Nat.mod_eq_of_lt last] at hv
    omega
  have a := congrArg (fun t => D * t) h
  change D * u = D * (x + u / D) at a
  rw [Nat.mul_add, Nat.mul_comm D x] at a
  have r := Nat.div_add_mod u D
  have s : u * (D-1) + u = D * u := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ D), Nat.mul_comm]
  apply Nat.div_eq_of_lt_le
  · omega
  · rw [Nat.succ_mul]
    omega

/-- Ascending part-size recurrence using a single natural number. -/
def pack (b n : ℕ) : ℕ → ℕ
  | 0 => b^n
  | k+1 => pack b n k * b^(k+1) / (b^(k+1)-1)

theorem pack_eq {b n : ℕ} (h : 2^n+1 < b) (k : ℕ) : pack b n k = digits b k n := by
  induction k with
  | zero => rw [pack, digits_zero]
  | succ k ih =>
    rw [pack, ih]
    apply recover (b := b)
    · rw [digits_div h]
      exact digits_step b k n
    · have hb : 1 < b := lt_of_le_of_lt (Nat.le_add_left _ _) h
      exact Nat.one_lt_pow (by omega) hb
    · exact dvd_pow_self b (by omega : k+1 ≠ 0)
    · rw [digits_mod h]
      exact digit_bound h (k+1)

/-- One division and a remainder extract a partition number. -/
theorem card_eq {b n : ℕ} (h : 2^n+1 < b) {i : ℕ} (hi : i ≤ n) :
    Fintype.card (Nat.Partition i) = pack b n n / b^(n-i) % b := by
  rw [pack_eq h, digits_get h hi]

/-- Check candidate divisors between 2 and `t+1` inclusive. -/
def trial (p : ℕ) : ℕ → Bool
  | 0 => true
  | t+1 => (p % (t+2) != 0) && trial p t

theorem trial_ok {p t : ℕ} (h : trial p t = true) (d : ℕ)
    (lo : 2 ≤ d) (hi : d ≤ t+1) : ¬ d ∣ p := by
  induction t with
  | zero => omega
  | succ t ih =>
    rw [trial, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le hi with he|he
    · rw [he]
      intro dvd
      have := Nat.mod_eq_zero_of_dvd dvd
      have ne : p % (t+2) ≠ 0 := by simpa using h.1
      exact ne this
    · exact ih h.2 (by omega)

/-- A prime divisor of exact multiplicity one. The second entry bounds
the number of trial divisions needed to certify primality. -/
def witness (m p t : ℕ) : Bool :=
  decide (2 ≤ p) && decide (p < (t+2)^2) && trial p t &&
  (m % p == 0) && (m % (p*p) != 0)

theorem witness_ok {m p t : ℕ} (h : witness m p t = true)
    (b e : ℕ) (he : 2 ≤ e) : m ≠ b^e := by
  simp only [witness, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at h
  obtain ⟨⟨⟨⟨hp, hu⟩, test⟩, dv⟩, ndv⟩ := h
  have prime : Nat.Prime p := by
    apply Nat.prime_def_le_sqrt.mpr
    refine ⟨hp, fun d hd hm => trial_ok test d hd ?_⟩
    have hh := Nat.sqrt_lt.mpr (show p < (t+2)*(t+2) by rwa [← pow_two])
    omega
  intro eq
  have h₁ : p ∣ m := Nat.dvd_of_mod_eq_zero dv
  rw [eq] at h₁
  have h₂ := prime.dvd_of_dvd_pow h₁
  apply ndv
  apply Nat.mod_eq_zero_of_dvd
  rw [eq, ← pow_two]
  exact (pow_dvd_pow_of_dvd h₂ 2).trans (Nat.pow_dvd_pow b he)

/-- The certificates in the list are in decreasing order of the partition index. -/
def scan (B : ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | u, (p,t)::xs => witness (u%B) p t && scan B (u/B) xs

theorem scan_ok {B u : ℕ} {xs : List (ℕ × ℕ)} (h : scan B u xs = true)
    (j : ℕ) (hj : j < xs.length) (b e : ℕ) (he : 2 ≤ e) :
    u / B^j % B ≠ b^e := by
  induction xs generalizing u j with
  | nil => simp at hj
  | cons x xs ih =>
    obtain ⟨p,t⟩ := x
    rw [scan, Bool.and_eq_true] at h
    cases j with
    | zero =>
      rw [pow_zero, Nat.div_one]
      exact witness_ok h.1 b e he
    | succ j =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
      exact ih h.2 j (by simpa using hj)

theorem checked_range {B N : ℕ} (base : 2^N+1 < B) (xs : List (ℕ × ℕ))
    (h : scan B (pack B N N) xs = true) (n : ℕ) (hi : n ≤ N)
    (lo : N - n < xs.length) (b e : ℕ) (he : 2 ≤ e) :
    Fintype.card (Nat.Partition n) ≠ b^e := by
  rw [card_eq base hi]
  exact scan_ok h _ lo b e he

end
end PackedPartitions
