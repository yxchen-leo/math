module

public import Math.Library.Combinatorics.BinaryCodes
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Card
public import Math.Library.Algebra.PackedCoefficients

@[expose] public section

/-!
# Prefix realizations of finite binary languages

This module treats letter counts with multiplicity. In particular, the
test-function formulation of a profile still yields a bijection of words.
Suppose that the bound on extensions to (i,j) fails for a language and
that deleting one occurrence of (i,j) permits a prefix realization.
Then the words with counts at most (i,j) form the unique minimal
non-realizable sublanguage. The argument includes arbitrary sublanguages.
The packed computation uses the digit lemma of PackedCoefficients.
-/

open Finset FiniteBinaryCode
namespace PrefixRealization

abbrev Shape := ℕ × ℕ

/-- The two letter counts of a binary word. -/
def comp (w : Word) : Shape := (w.count false, w.count true)

/-- Existence of a finite prefix code with the same letter counts, with multiplicity. -/
def Realizable (A : Lang) : Prop :=
  ∃ P : Lang, IsPrefixCode P ∧ ∃ e : A ≃ P, ∀ w : A, comp (e w) = comp w

/-- Integrate a test function against the multiset of letter counts. -/
def profile (f : Shape → ℕ) (A : Lang) := ∑ w ∈ A, f (comp w)

theorem card_fiber (A : Lang) (s : Shape) :
    Fintype.card {w : A // comp w = s} = profile (fun t => if t = s then 1 else 0) A := by
  rw [Fintype.card_subtype, card_filter, profile, ← sum_attach A, attach_eq_univ]

theorem equiv_of_profile {A T : Lang} (h : ∀ f, profile f A = profile f T) :
    ∃ e : A ≃ T, ∀ w : A, comp (e w) = comp w := by
  let b (s : Shape) : {w : A // comp w = s} ≃ {t : T // comp t = s} :=
    Fintype.equivOfCardEq (by rw [card_fiber, card_fiber, h])
  exact ⟨Equiv.ofFiberEquiv (f := fun w : A => comp w) (g := fun t : T => comp t) b,
    Equiv.ofFiberEquiv_map b⟩

theorem Realizable.mono {A U : Lang} (h : Realizable A) (hu : U ⊆ A) : Realizable U := by
  obtain ⟨P, hp, e, he⟩ := h
  let i : U → A := fun w => ⟨w.val, hu w.property⟩
  let f : U → Word := fun w => (e (i w)).val
  let Q := univ.image f
  have hq : Q ⊆ P := by
    intro x hx
    obtain ⟨w, _, rfl⟩ := mem_image.mp hx
    exact (e (i w)).property
  let g : U → Q := fun w => ⟨f w, mem_image.mpr ⟨w, mem_univ _, rfl⟩⟩
  have hg : Function.Bijective g := by
    constructor
    · intro x y hxy
      have h' : e (i x) = e (i y) := Subtype.ext (congrArg (fun v : Q => v.val) hxy)
      exact Subtype.ext (congrArg (fun v : A => v.val) (e.injective h'))
    · rintro ⟨x, hx⟩
      obtain ⟨w, _, rfl⟩ := mem_image.mp hx
      exact ⟨w, rfl⟩
  exact ⟨Q, fun x hx y hy => hp x (hq hx) y (hq hy), Equiv.ofBijective g hg, fun w => he (i w)⟩

theorem Realizable.bound {A : Lang} (h : Realizable A) (i j : ℕ) :
    score A i j ≤ (i + j).choose i := by
  obtain ⟨P, hp, e, he⟩ := h
  exact composition_bound hp e (fun w => Prod.mk.inj (he w)) i j

/-- Replacing a leaf by any descendant preserves prefix-freeness. -/
theorem extend_leaf {T : Lang} (hp : IsPrefixCode T) {t : Word} (ht : t ∈ T) (r : Word) :
    t ++ r ∉ T.erase t ∧ IsPrefixCode (insert (t ++ r) (T.erase t)) := by
  have h1 : ∀ v ∈ T.erase t, ¬ t ++ r <+: v := by
    intro v hv h
    obtain ⟨hn, hm⟩ := mem_erase.mp hv
    exact hp t ht v hm hn.symm ((List.prefix_append t r).trans h)
  have h2 : ∀ v ∈ T.erase t, ¬ v <+: t ++ r := by
    intro v hv h
    obtain ⟨hn, hm⟩ := mem_erase.mp hv
    rcases List.prefix_or_prefix_of_prefix h (List.prefix_append t r) with hv | ht'
    · exact hp v hm t ht hn hv
    · exact hp t ht v hm hn.symm ht'
  refine ⟨fun h => h1 _ h (List.prefix_refl _), ?_⟩
  intro x hx y hy hne
  rcases mem_insert.mp hx with rfl | hx <;> rcases mem_insert.mp hy with rfl | hy
  · exact (hne rfl).elim
  · exact h1 _ hy
  · exact h2 _ hx
  · exact hp _ (mem_of_mem_erase hx) _ (mem_of_mem_erase hy) hne

theorem fill_counts (t : Word) (i j : ℕ) (hi : t.count false ≤ i) (hj : t.count true ≤ j) :
    ∃ r, comp (t ++ r) = (i,j) := by
  refine ⟨List.replicate (i - t.count false) false ++ List.replicate (j - t.count true) true, ?_⟩
  simp [comp, List.count_replicate, Nat.add_sub_of_le hi, Nat.add_sub_of_le hj]

theorem profile_erase {A : Lang} {w : Word} (hw : w ∈ A) (f : Shape → ℕ) :
    profile f (A.erase w) + f (comp w) = profile f A :=
  sum_erase_add A (fun x => f (comp x)) hw

/-- If deleting a single occurrence of shape (i,j) makes the profile realizable,
deleting any one word whose counts are at most (i,j) also works. -/
theorem delete_smaller {A T : Lang} {i j : ℕ} (hp : IsPrefixCode T)
    (h : ∀ f, profile f A = f (i,j) + profile f T) {w : Word} (hw : w ∈ A)
    (hi : w.count false ≤ i) (hj : w.count true ≤ j) : Realizable (A.erase w) := by
  have hh (f : Shape → ℕ) := (profile_erase hw f).trans (h f)
  by_cases hc : comp w = (i,j)
  · refine ⟨T, hp, equiv_of_profile ?_⟩
    intro f
    have h' := hh f
    rw [hc] at h'
    omega
  have hex : ∃ t ∈ T, comp t = comp w := by
    by_contra! hn
    let f : Shape → ℕ := fun s => if s = comp w then 1 else 0
    have hz : profile f T = 0 := sum_eq_zero fun t ht => ite_eq_right (hn t ht)
    have h' := hh f
    rw [hz, show f (comp w) = 1 from ite_eq_left rfl,
      show f (i,j) = 0 from ite_eq_right (Ne.symm hc)] at h'
    omega
  obtain ⟨t, ht, he⟩ := hex
  obtain ⟨r, hr⟩ := fill_counts t i j ((Prod.mk.inj he).1.trans_le hi)
    ((Prod.mk.inj he).2.trans_le hj)
  obtain ⟨hn, hq⟩ := extend_leaf hp ht r
  refine ⟨_, hq, equiv_of_profile ?_⟩
  intro f
  have e := profile_erase ht f
  rw [he] at e
  have h' := hh f
  unfold profile at e h' ⊢
  rw [sum_insert hn, hr]
  omega

/-- All words contributing to the extension count at (i,j). -/
def core (A : Lang) (i j : ℕ) : Lang := A.filter fun w => w.count false ≤ i ∧ w.count true ≤ j

theorem core_card (A : Lang) (i j : ℕ) :
    (core A i j).card =
      profile (fun t => if t.1 ≤ i ∧ t.2 ≤ j then 1 else 0) A := by
  rw [core, card_filter]
  rfl

/-- A single prefix realization at the deficient shape classifies all sublanguages. -/
theorem sublanguage_iff {A T : Lang} {i j : ℕ}
    (hs : (i + j).choose i < score A i j) (hp : IsPrefixCode T)
    (h : ∀ f, profile f A = f (i,j) + profile f T) {U : Lang} (hu : U ⊆ A) :
    Realizable U ↔ ¬ core A i j ⊆ U := by
  constructor
  · intro hr hk
    have eq : score U i j = score A i j := by
      refine sum_subset hu ?_
      intro w hw hn
      exact ite_eq_right (fun hle => hn (hk (mem_filter.mpr ⟨hw, hle⟩)))
    exact hs.not_ge (eq ▸ hr.bound i j)
  · intro hn
    obtain ⟨w, hw, hwu⟩ := not_subset.mp hn
    obtain ⟨hw', hi, hj⟩ := mem_filter.mp hw
    exact (delete_smaller hp h hw' hi hj).mono (fun v hv =>
      mem_erase.mpr ⟨by rintro rfl; exact hwu hv, hu hv⟩)

open Trie

def prefixTest : Trie → Bool
  | .leaf => true
  | .node true .leaf .leaf => true
  | .node true _ _ => false
  | .node false l r => prefixTest l && prefixTest r

theorem prefixTest_sound (s : Trie) (h : prefixTest s = true) : IsPrefixCode s.words := by
  induction s with
  | leaf =>
    simp [words, IsPrefixCode]
  | node p l r hl hr =>
    cases p with
    | true =>
      cases l <;> cases r <;> simp [prefixTest] at h
      simp [words, liftBit, IsPrefixCode]
    | false =>
      rw [prefixTest, Bool.and_eq_true] at h
      intro x hx y hy hne
      rintro ⟨v, rfl⟩
      cases x with
      | nil => simp at hx
      | cons a x =>
        cases a
        · exact hl h.1 x ((zero_node ..).mp hx) (x ++ v) ((zero_node ..).mp hy)
            (fun e => hne (congrArg (List.cons false) e)) ⟨v, rfl⟩
        · exact hr h.2 x ((one_node ..).mp hx) (x ++ v) ((one_node ..).mp hy)
            (fun e => hne (congrArg (List.cons true) e)) ⟨v, rfl⟩

/-- Evaluate a letter-count statistic on the trie without materializing its language. -/
def scan (f : Shape → ℕ) : Trie → ℕ → ℕ → ℕ
  | .leaf, _, _ => 0
  | .node p a b, i, j =>
    (if p then f (i,j) else 0) + scan f a (i+1) j + scan f b i (j+1)

theorem scan_sum (f : Shape → ℕ) (s : Trie) (i j : ℕ) :
    scan f s i j = ∑ w ∈ s.words, f (i + w.count false, j + w.count true) := by
  induction s generalizing i j with
  | leaf => simp [scan, words]
  | node p a b ha hb =>
    rw [words, split_sum, scan, ha, hb]
    simp [Nat.add_assoc, Nat.add_comm 1]

theorem profile_scan (f : Shape → ℕ) (s : Trie) :
    profile f s.words = scan f s 0 0 := by
  rw [scan_sum]
  simp [profile, comp]

theorem card_scan (s : Trie) : s.words.card = scan (fun _ => 1) s 0 0 := by
  rw [← profile_scan]
  simp [profile]

theorem length_lt_depth (s : Trie) (w : Word) (hw : w ∈ s.words) : w.length < s.depth := by
  induction s generalizing w with
  | leaf => simp [words] at hw
  | node p a b ha hb =>
    rw [depth]
    cases w with
    | nil => simp
    | cons v w =>
      rw [List.length_cons]
      cases v
      · have := ha w ((zero_node ..).mp hw)
        omega
      · have := hb w ((one_node ..).mp hw)
        omega

def indexOf (d : ℕ) (s : Shape) := s.1 + d * s.2

def fromIndex (d k : ℕ) : Shape := (k % d, k / d)

theorem index_lt {d : ℕ} {s : Shape} (hi : s.1 < d) (hj : s.2 < d) :
    indexOf d s < d*d := by
  calc
    _ < d + d*s.2 := Nat.add_lt_add_right hi _
    _ = d * (s.2+1) := by ring
    _ ≤ d*d := Nat.mul_le_mul_left d hj

theorem index_inverse {d : ℕ} {s : Shape} (hi : s.1 < d) :
    fromIndex d (indexOf d s) = s := by
  have hd : 0 < d := by omega
  simp [indexOf, fromIndex, Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]

def freq (d : ℕ) (A : Lang) (k : ℕ) := (A.filter fun w => indexOf d (comp w) = k).card

theorem by_index {d : ℕ} {s : Trie} (hs : s.depth ≤ d) (f : Shape → ℕ) :
    profile f s.words =
      ∑ k ∈ range (d*d), freq d s.words k * f (fromIndex d k) := by
  unfold freq profile
  simp_rw [card_filter, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro w hw
  have hw' := lt_of_lt_of_le (length_lt_depth s w hw) hs
  have hi : (comp w).1 < d := lt_of_le_of_lt (List.count_le_length ..) hw'
  have hj : (comp w).2 < d := lt_of_le_of_lt (List.count_le_length ..) hw'
  simp only [ite_mul, one_mul, zero_mul, sum_ite_eq, ite_eq_left (mem_range.mpr (index_lt hi hj)),
    index_inverse hi]

theorem by_index_insert {d : ℕ} {s : Trie} {t : Shape} (hs : s.depth ≤ d)
    (hi : t.1 < d) (hj : t.2 < d) (f : Shape → ℕ) :
    f t + profile f s.words =
      ∑ k ∈ range (d*d), ((if indexOf d t = k then 1 else 0) + freq d s.words k) *
        f (fromIndex d k) := by
  rw [by_index hs]
  simp only [add_mul, sum_add_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq,
    ite_eq_left (mem_range.mpr (index_lt hi hj)), index_inverse hi]

theorem from_inverse (d k : ℕ) : indexOf d (fromIndex d k) = k :=
  Nat.mod_add_div k d

/-- One no-carry identity in base b transfers to every letter-count statistic. -/
theorem profile_of_evaluation {s q : Trie} {d b : ℕ} {t : Shape}
    (hs : s.depth ≤ d) (hq : q.depth ≤ d) (hi : t.1 < d) (hj : t.2 < d)
    (cs : s.words.card < b) (cq : q.words.card + 1 < b)
    (h : scan (fun u => b ^ indexOf d u) s 0 0 =
      b ^ indexOf d t + scan (fun u => b ^ indexOf d u) q 0 0) (f : Shape → ℕ) :
    profile f s.words = f t + profile f q.words := by
  rw [← profile_scan, ← profile_scan] at h
  have h' := (by_index hs (fun u => b ^ indexOf d u)).symm.trans
    (h.trans (by_index_insert hq hi hj (fun u => b ^ indexOf d u)))
  simp only [from_inverse] at h'
  have hb : 1 < b := by omega
  rw [by_index hs, by_index_insert hq hi hj]
  refine sum_congr rfl ?_
  intro k hk
  have hk' := mem_range.mp hk
  have cs' (j : ℕ) (_ : j < d*d) : freq d s.words j < b :=
    lt_of_le_of_lt (card_filter_le ..) cs
  have cq' (j : ℕ) (_ : j < d*d) :
      (if indexOf d t = j then 1 else 0) + freq d q.words j < b := by
    have bnd : freq d q.words j ≤ q.words.card := card_filter_le ..
    split <;> omega
  rw [← PackedCoefficients.digit _ _ _ _ hb hk' cs', h',
    PackedCoefficients.digit _ _ _ _ hb hk' cq']

end PrefixRealization
