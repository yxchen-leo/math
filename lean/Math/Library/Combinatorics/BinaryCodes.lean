module

public import Mathlib.Data.Finset.Image
public import Mathlib.Data.List.Infix
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Data.Rat.Floor
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-!
# Finite binary codes

The finite residual criterion, weighted prefix counting and McMillan's
inequality for arbitrary finite sets of binary words. In a trie, an
accepting vertex represents the word on its root-to-vertex path.

Adapted for Lean 4.35 from the proof by Chen Yanxi with Codex in
https://github.com/lefttosolve2/open-math-agents/pull/349673.
The definitions agree with the statement by @592pmp4wyd-dot at
https://lefttosolve.com/p/commutative-equivalence-maximal-codes.
Only general arguments are included here.
-/

open Finset
namespace FiniteBinaryCode

abbrev Word := List Bool
abbrev Lang := Finset Word

/-- Unique factorization, also allowing the empty list of codewords. -/
def IsCode (A : Lang) : Prop :=
  ∀ u v : List Word, (∀ w ∈ u, w ∈ A) → (∀ w ∈ v, w ∈ A) →
    u.flatten = v.flatten → u = v

/-- Every single-word extension of the code fails unique decipherability. -/
def IsMaximalCode (A : Lang) : Prop :=
  IsCode A ∧ ∀ w : Word, w ∉ A → ¬ IsCode (insert w A)

/-- An antichain in the prefix order. -/
def IsPrefixCode (A : Lang) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ x <+: y

/-- Every quotient of a word of B by an initial word of A is in D. -/
def Closed (A B D : Lang) : Prop :=
  ∀ x ∈ A, ∀ r : Word, x ++ r ∈ B → r ∈ D

/-- A finite invariant for the Sardinas–Patterson procedure suffices.
    No assumption on the length of a putative ambiguous message is needed. -/
theorem code_of_residuals (A R : Lang)
    (ha : [] ∉ A) (hr : [] ∉ R)
    (first : Closed A A (insert [] R)) (left : Closed A R R) (right : Closed R A R) :
    IsCode A := by
  have sep (n : ℕ) (s t : List Word) (hn : s.length + t.length ≤ n)
      (hs : ∀ x ∈ s, x ∈ A) (ht : ∀ x ∈ t, x ∈ A) (r : Word) (h : r ∈ R) :
      s.flatten ≠ r ++ t.flatten := by
    induction n generalizing s t r with
    | zero =>
      have hz : s = [] := List.length_eq_zero_iff.mp (by omega)
      subst s
      intro he
      have z : r = [] := (List.append_eq_nil_iff.mp he.symm).1
      exact hr (z ▸ h)
    | succ n ih =>
      intro he
      cases s with
      | nil =>
        have z : r = [] := (List.append_eq_nil_iff.mp he.symm).1
        exact hr (z ▸ h)
      | cons x s =>
        have hx := hs x (by simp)
        have hs' : ∀ y ∈ s, y ∈ A := fun y hy => hs y (by simp [hy])
        simp only [List.length_cons] at hn
        rw [List.flatten_cons] at he
        rcases List.append_eq_append_iff.mp he with ⟨w,hw,he'⟩ | ⟨w,hw,he'⟩
        · exact ih s t (by omega) hs' ht w (left x hx w (hw ▸ h)) he'
        · exact ih t s (by omega) ht hs' w (right r h w (hw ▸ hx)) he'
  intro s
  induction s with
  | nil =>
    rintro (_ | ⟨x,t⟩) _ ht h
    · rfl
    · rw [List.flatten_cons] at h
      exact (ha ((List.append_eq_nil_iff.mp h.symm).1 ▸ ht x (by simp))).elim
  | cons x s ih =>
    intro t hs ht h
    have hx := hs x (by simp)
    have hs' : ∀ y ∈ s, y ∈ A := fun y hy => hs y (by simp [hy])
    rw [List.flatten_cons] at h
    cases t with
    | nil => exact (ha ((List.append_eq_nil_iff.mp h).1 ▸ hx)).elim
    | cons y t =>
      have hy := ht y (by simp)
      have ht' : ∀ z ∈ t, z ∈ A := fun z hz => ht z (by simp [hz])
      rw [List.flatten_cons] at h
      by_cases hxy : x = y
      · subst y
        rw [List.append_cancel_left_eq] at h
        exact congrArg (List.cons x) (ih t hs' ht' h)
      exfalso
      rcases List.append_eq_append_iff.mp h with ⟨w,hw,he⟩ | ⟨w,hw,he⟩
      · rcases mem_insert.mp (first x hx w (hw ▸ hy)) with rfl | hw'
        · simp [hw] at hxy
        · exact sep _ s t le_rfl hs' ht' w hw' he
      · rcases mem_insert.mp (first y hy w (hw ▸ hx)) with rfl | hw'
        · simp [hw] at hxy
        · exact sep _ t s le_rfl ht' hs' w hw' he

/-- A finite dictionary, with one bit recording acceptance at the root. -/
inductive Trie where
  | leaf
  | node (accept : Bool) (zero one : Trie)

namespace Trie

def liftBit (b : Bool) (A : Lang) : Lang := A.image (List.cons b)

def words : Trie → Lang
  | leaf => ∅
  | node p a b => (if p then {[]} else ∅) ∪ (liftBit false a.words ∪ liftBit true b.words)

@[simp] theorem nil_node (p : Bool) (a b : Trie) :
    [] ∈ (node p a b).words ↔ p = true := by
  cases p <;> simp [words, liftBit]

@[simp] theorem zero_node (p : Bool) (a b : Trie) (x : Word) :
    false :: x ∈ (node p a b).words ↔ x ∈ a.words := by
  cases p <;> simp [words, liftBit]

@[simp] theorem one_node (p : Bool) (a b : Trie) (x : Word) :
    true :: x ∈ (node p a b).words ↔ x ∈ b.words := by
  cases p <;> simp [words, liftBit]

def sub : Trie → Trie → Bool
  | leaf, _ => true
  | node _ _ _, leaf => false
  | node p a b, node q c d => (!p || q) && sub a c && sub b d

theorem sub_sound (s t : Trie) (h : sub s t = true) : s.words ⊆ t.words := by
  induction s generalizing t with
  | leaf => simp [words]
  | node p a b ia ib =>
    cases t with
    | leaf => simp [sub] at h
    | node q c d =>
      simp only [sub, Bool.and_eq_true] at h
      rintro (_ | ⟨e,x⟩) hx
      · rw [nil_node] at hx ⊢
        simpa [hx] using h.1.1
      · cases e
        · exact (zero_node ..).mpr (ia c h.1.2 ((zero_node ..).mp hx))
        · exact (one_node ..).mpr (ib d h.2 ((one_node ..).mp hx))

/-- Synchronously descend the two tries. At each accepting vertex of the
    first trie the subtree of the second must lie in the residual set. -/
def check (r : Trie) : Trie → Trie → Bool
  | leaf, _ => true
  | node _ _ _, leaf => true
  | node p a b, node q c d =>
    (!p || sub (node q c d) r) && check r a c && check r b d

theorem check_sound (r s t : Trie) (h : check r s t = true) :
    Closed s.words t.words r.words := by
  induction s generalizing t with
  | leaf => simp [Closed, words]
  | node p a b ia ib =>
    cases t with
    | leaf => simp [Closed, words]
    | node q c d =>
      simp only [check, Bool.and_eq_true] at h
      rintro (_ | ⟨e,x⟩) hx w hw
      · rw [nil_node] at hx
        exact sub_sound (node q c d) r (by simpa [hx] using h.1.1) hw
      · cases e
        · exact ia c h.1.2 x ((zero_node ..).mp hx) w ((zero_node ..).mp hw)
        · exact ib d h.2 x ((one_node ..).mp hx) w ((one_node ..).mp hw)

def withNil : Trie → Trie
  | leaf => node true leaf leaf
  | node _ a b => node true a b

theorem withNil_words (r : Trie) : r.withNil.words = insert [] r.words := by
  ext x
  cases r with
  | leaf => simp [withNil, words, liftBit]
  | node p a b =>
    cases x with
    | nil => simp [withNil]
    | cons e x => cases e <;> simp [withNil]

end Trie

/-- A check on two finite trees certifies a code. -/
theorem trie_code (A R : Trie) (ha : [] ∉ A.words) (hr : [] ∉ R.words)
    (first : Trie.check R.withNil A A = true)
    (left : Trie.check R A R = true) (right : Trie.check R R A = true) : IsCode A.words := by
  refine code_of_residuals A.words R.words ha hr ?_ (Trie.check_sound _ _ _ left)
    (Trie.check_sound _ _ _ right)
  rw [← Trie.withNil_words]
  exact Trie.check_sound _ _ _ first

open Trie

theorem split_sum {M : Type} [AddCommMonoid M] (f : Word → M) (p : Bool) (a b : Lang) :
    ∑ w ∈ ((if p then {[]} else ∅) ∪ (liftBit false a ∪ liftBit true b) : Lang), f w =
      (if p then f [] else 0) + (∑ w ∈ a, f (false :: w)) + ∑ w ∈ b, f (true :: w) := by
  have h : Disjoint (if p then ({[]} : Lang) else ∅) (liftBit false a ∪ liftBit true b) := by
    cases p <;> simp [liftBit]
  have k : Disjoint (liftBit false a) (liftBit true b) := by
    simp [liftBit, disjoint_left]
  rw [sum_union h, sum_union k, liftBit, liftBit, sum_image, sum_image, add_assoc]
  · cases p <;> simp
  · intro x _ y _ e
    exact (List.cons.inj e).2
  · intro x _ y _ e
    exact (List.cons.inj e).2

def tails (P : Lang) (e : Bool) : Lang :=
  (P.filter fun x => x.head? = some e).image List.tail

@[simp] theorem mem_tails (P : Lang) (e : Bool) (x : Word) :
    x ∈ tails P e ↔ e :: x ∈ P := by
  simp only [tails, mem_image, mem_filter]
  constructor
  · rintro ⟨(_ | ⟨u,v⟩),⟨h,g⟩,rfl⟩
    · simp at g
    · simp at g
      subst u
      exact h
  · exact fun h => ⟨e :: x, ⟨h,rfl⟩,rfl⟩

theorem tails_prefix (P : Lang) (h : IsPrefixCode P) (e : Bool) :
    IsPrefixCode (tails P e) := by
  intro x hx y hy ne
  rintro ⟨v,rfl⟩
  exact h _ ((mem_tails ..).mp hx) _ ((mem_tails ..).mp hy)
    (fun he => ne (List.cons.inj he).2) ⟨v,rfl⟩

theorem split_of_nil_not_mem (P : Lang) (h : [] ∉ P) :
    P = ((if (false : Bool) then {[]} else ∅) ∪
      (liftBit false (tails P false) ∪ liftBit true (tails P true)) : Lang) := by
  ext x
  cases x with
  | nil => simp [h, liftBit]
  | cons e x => cases e <;> simp [liftBit]

/-- Number of extensions of a word to a word of composition (i,j). -/
def extCount (i j : ℕ) (x : Word) : ℕ :=
  if x.count false ≤ i ∧ x.count true ≤ j then
    ((i - x.count false) + (j - x.count true)).choose (i - x.count false)
  else 0

theorem ext_nil (i j : ℕ) : extCount i j [] = (i+j).choose i := by
  simp [extCount]

theorem ext_zero (i j : ℕ) (x : Word) :
    extCount i j (false :: x) = if i = 0 then 0 else extCount (i-1) j x := by
  cases i <;> simp [extCount]

theorem ext_one (i j : ℕ) (x : Word) :
    extCount i j (true :: x) = if j = 0 then 0 else extCount i (j-1) x := by
  cases j <;> simp [extCount]

def score (P : Lang) (i j : ℕ) := ∑ x ∈ P, extCount i j x

theorem score_split (p : Bool) (a b : Lang) (i j : ℕ) :
    score ((if p then {[]} else ∅) ∪ (liftBit false a ∪ liftBit true b)) i j =
      (if p then (i+j).choose i else 0) +
      (if i = 0 then 0 else score a (i-1) j) +
      (if j = 0 then 0 else score b i (j-1)) := by
  unfold score
  rw [split_sum, ext_nil]
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [ext_zero, ext_one, hi, hj]

theorem prefix_bound (n : ℕ) (P : Lang) (hp : IsPrefixCode P)
    (i j : ℕ) (hn : i + j ≤ n) : score P i j ≤ (i+j).choose i := by
  induction n using Nat.strong_induction_on generalizing P i j with
  | h n ih =>
    by_cases h : [] ∈ P
    · have e : P = {[]} := by
        ext x
        simp only [mem_singleton]
        constructor
        · intro hx
          by_contra ne
          exact hp [] h x hx (Ne.symm ne) ⟨x,rfl⟩
        · rintro rfl
          exact h
      simp [e, score, ext_nil]
    have split := score_split false (tails P false) (tails P true) i j
    rw [← split_of_nil_not_mem P h] at split
    rw [split]
    have aux (P' : Lang) (hp' : IsPrefixCode P') (i' j' : ℕ)
        (hn' : i' + j' < n) : score P' i' j' ≤ (i'+j').choose i' :=
      ih _ hn' _ hp' _ _ le_rfl
    cases i <;> cases j
    · simp
    · next b => simpa using aux _ (tails_prefix P hp true) 0 b (by omega)
    · next a => simpa using aux _ (tails_prefix P hp false) a 0 (by omega)
    · next a b =>
        have hl := aux _ (tails_prefix P hp false) a (b+1) (by omega)
        have hr := aux _ (tails_prefix P hp true) (a+1) b (by omega)
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.succ_ne_zero,
          Nat.zero_add, Nat.add_sub_cancel, Nat.succ_add] at hl hr ⊢
        rw [Nat.choose_succ_succ]
        exact Nat.add_le_add hl hr

theorem score_transport {A P : Lang} (e : A ≃ P)
    (he : ∀ c : A, (e c : Word).count false = (c : Word).count false ∧
      (e c : Word).count true = (c : Word).count true) (i j : ℕ) :
    score A i j = score P i j := by
  unfold score
  rw [← sum_attach A, ← sum_attach P]
  exact Fintype.sum_equiv e _ _ fun x => by simp only [extCount, (he x).1, (he x).2]

def Trie.points : Trie → ℕ → ℕ → ℕ
  | .leaf, _, _ => 0
  | .node p a b, i, j =>
      (if p then (i+j).choose i else 0) +
      (if i = 0 then 0 else a.points (i-1) j) +
      (if j = 0 then 0 else b.points i (j-1))

theorem score_words (s : Trie) (i j : ℕ) : score s.words i j = s.points i j := by
  induction s generalizing i j with
  | leaf => simp [words, score, points]
  | node p a b ha hb => rw [words, score_split, ha, hb, points]

/-- An obstruction valid for all compositions, irrespective of maximality. -/
theorem composition_bound {A P : Lang} (hp : IsPrefixCode P) (e : A ≃ P)
    (he : ∀ c : A, (e c : Word).count false = (c : Word).count false ∧
      (e c : Word).count true = (c : Word).count true) (i j : ℕ) :
    score A i j ≤ (i+j).choose i := by
  rw [score_transport e he]
  exact prefix_bound _ P hp i j le_rfl

/-- The Kraft weight of a binary word. -/
def wt (w : Word) : ℚ := (1/2 : ℚ) ^ w.length
def mass (A : Lang) : ℚ := ∑ w ∈ A, wt w

theorem mass_split (p : Bool) (a b : Lang) :
    mass ((if p then {[]} else ∅) ∪ (liftBit false a ∪ liftBit true b)) =
      (if p then (1 : ℚ) else 0) + (mass a + mass b) / 2 := by
  unfold mass
  rw [split_sum]
  simp only [wt, List.length_nil, pow_zero, List.length_cons, pow_succ, ← sum_mul]
  ring

def ball : ℕ → Lang
  | 0 => {[]}
  | n+1 => (if true then {[]} else ∅) ∪ (liftBit false (ball n) ∪ liftBit true (ball n))

theorem mass_ball (n : ℕ) : mass (ball n) = (n : ℚ) + 1 := by
  induction n with
  | zero => simp [mass, ball, wt]
  | succ n ih =>
    rw [ball, mass_split, ih]
    push_cast
    simp only [↓reduceIte]
    ring

theorem mem_ball (n : ℕ) (w : Word) (h : w.length ≤ n) : w ∈ ball n := by
  induction n generalizing w with
  | zero =>
    rw [List.length_eq_zero_iff.mp (by omega : w.length = 0)]
    simp [ball]
  | succ n ih =>
    cases w with
    | nil => simp [ball]
    | cons e w =>
      have g := ih w (by simpa using h)
      cases e <;> simp [ball, liftBit, g]

def blocks (A : Lang) : ℕ → Finset (List Word)
  | 0 => {[]}
  | n+1 => (A ×ˢ blocks A n).image fun z => z.1 :: z.2

theorem blocks_ok (A : Lang) (L : ℕ) (h : ∀ x ∈ A, List.length x ≤ L)
    (n : ℕ) (s : List Word) (hs : s ∈ blocks A n) :
    (∀ x ∈ s, x ∈ A) ∧ s.flatten.length ≤ n * L := by
  induction n generalizing s with
  | zero =>
    simp only [blocks, mem_singleton] at hs
    simp [hs]
  | succ n ih =>
    rw [blocks] at hs
    obtain ⟨⟨x,t⟩,hxt,rfl⟩ := mem_image.mp hs
    obtain ⟨hx,ht⟩ := mem_product.mp hxt
    obtain ⟨ht',hl⟩ := ih t ht
    change x ∈ A at hx
    constructor
    · simpa using And.intro hx ht'
    · simp only [List.flatten_cons, List.length_append, Nat.succ_mul]
      have := h x hx
      omega

theorem mass_blocks (A : Lang) (n : ℕ) :
    ∑ s ∈ blocks A n, wt s.flatten = mass A ^ n := by
  induction n with
  | zero => simp [blocks, wt]
  | succ n ih =>
    rw [blocks, sum_image, sum_product, pow_succ', ← ih]
    · simp only [List.flatten_cons, wt, List.length_append, pow_add, ← mul_sum, ← sum_mul, mass]
    · rintro ⟨x,s⟩ _ ⟨y,t⟩ _ e
      obtain ⟨rfl,rfl⟩ := List.cons.inj e
      rfl

theorem block_bound (A : Lang) (ha : IsCode A) (L : ℕ)
    (hl : ∀ x ∈ A, List.length x ≤ L) (n : ℕ) :
    mass A ^ n ≤ (n : ℚ) * L + 1 := by
  have inj : Set.InjOn List.flatten (↑(blocks A n) : Set (List Word)) := by
    intro u hu v hv e
    exact ha u v (blocks_ok A L hl n u hu).1 (blocks_ok A L hl n v hv).1 e
  have sub : (blocks A n).image List.flatten ⊆ ball (n * L) := by
    intro x hx
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
    exact mem_ball _ _ (blocks_ok A L hl n s hs).2
  rw [← mass_blocks A, ← sum_image inj, ← Nat.cast_mul, ← mass_ball]
  exact sum_le_sum_of_subset_of_nonneg sub fun w _ _ => by unfold wt; positivity

/-- McMillan's inequality, by comparing an exponential with a linear bound. -/
theorem mcmillan (A : Lang) (ha : IsCode A) : mass A ≤ 1 := by
  by_contra! h
  let x := mass A - 1
  have hx : 0 < x := sub_pos.mpr h
  let L : ℕ := A.sup List.length
  have hl : ∀ w ∈ A, List.length w ≤ L := fun _ hw => le_sup hw
  obtain ⟨k,hk⟩ := exists_nat_gt ((2 * (L : ℚ)) / x^2)
  have hpos : 0 < (k : ℚ) := lt_of_le_of_lt (by positivity) hk
  have strict := mul_lt_mul_of_pos_left ((div_lt_iff₀ (by positivity : 0 < x^2)).mp hk) hpos
  have hpow := pow_le_pow_left₀ (by positivity)
    (one_add_mul_le_pow (by linarith : (-2:ℚ) ≤ x) k) 2
  have he : 1+x = mass A := by unfold x; ring
  rw [he, ← pow_mul] at hpow
  have bound := hpow.trans (block_bound A ha L hl (k * 2))
  push_cast at bound
  nlinarith [mul_pos hpos hx]

theorem maximal_of_mass (A : Lang) (ha : IsCode A) (hm : mass A = 1) :
    IsMaximalCode A := by
  refine ⟨ha, fun w hw hw' => ?_⟩
  have h := mcmillan _ hw'
  unfold mass at h hm
  rw [sum_insert hw, hm] at h
  have hp : 0 < wt w := by unfold wt; positivity
  linarith

def Trie.depth : Trie → ℕ
  | .leaf => 0
  | .node _ a b => max a.depth b.depth + 1

def Trie.units : Trie → ℕ → ℕ
  | .leaf, _ => 0
  | .node p a b, n => (if p then 2^n else 0) + a.units (n-1) + b.units (n-1)

theorem units_mass (s : Trie) (n : ℕ) (h : s.depth ≤ n) :
    (s.units n : ℚ) = 2 ^ n * mass s.words := by
  induction s generalizing n with
  | leaf => simp [units, words, mass]
  | node p a b ha hb =>
    rw [depth] at h
    cases n with
    | zero => omega
    | succ n =>
      rw [units, words, mass_split, Nat.succ_sub_one]
      push_cast
      rw [ha n (by omega), hb n (by omega), pow_succ]
      cases p <;> simp <;> ring

/-- Integer weight at any height greater than the maximal word length. -/
theorem maximal_of_units (s : Trie) (hs : IsCode s.words)
    (n : ℕ) (h : s.depth ≤ n) (hu : s.units n = 2^n) : IsMaximalCode s.words := by
  apply maximal_of_mass _ hs
  have hm := units_mass s n h
  rw [hu, Nat.cast_pow, Nat.cast_ofNat] at hm
  exact (mul_eq_left₀ (by positivity : (2:ℚ)^n ≠ 0)).mp hm.symm

end FiniteBinaryCode
