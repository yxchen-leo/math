module

public import Mathlib

-- Reorganized for Lean 4.35.0. See NOTICE for sources and credits.

@[expose] public section

/-!
# OEIS A053617: Permutations avoiding 1234 and 1324

Source: https://oeis.org/A053617
Credit: Sudharsan Rajendiran

A053617(n) is the number of permutations of length `n` that avoid the patterns 1234 and
1324. Jay Pantone (Oct 2015, see Albert et al.) conjectured that the generating function is not
D-finite.

A power series is D-finite exactly when its coefficient sequence is P-recursive, i.e. satisfies
`Sum_{i=0..r} p_i(n) a(n+i) = 0` for all `n ≥ 0`, with polynomials `p_i ∈ ℚ[n]` and `p_r ≠ 0`.
We state the conjecture as: no such recurrence exists for this sequence.

Conventions: a permutation of length `n` is `σ : Equiv.Perm (Fin n)`; an occurrence of a pattern
`q : Fin 4 → ℕ` is a strictly increasing choice of 4 positions `idx : Fin 4 → Fin n` with
`σ (idx i) < σ (idx j) ↔ q i < q j` for all `i, j`. Offset 0 (`a(0) = 1`, the empty permutation).
The definition reproduces the listed terms for `n ≤ 8` (checked numerically).
-/

namespace OMA.S_oeis_a053617

/-- The number of occurrences of the pattern `q` (given by its values on `Fin 4`) in `σ`. -/
def occ {n : ℕ} (σ : Equiv.Perm (Fin n)) (q : Fin 4 → ℕ) : ℕ :=
  (Finset.univ.filter (fun idx : Fin 4 → Fin n =>
    (∀ i j : Fin 4, i < j → idx i < idx j) ∧
      ∀ i j : Fin 4, (σ (idx i) < σ (idx j) ↔ q i < q j))).card

/-- A053617(n): permutations of length `n` avoiding 1234 and 1324. -/
def a (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
    occ σ ![1, 2, 3, 4] = 0 ∧ occ σ ![1, 3, 2, 4] = 0)).card

/-- A sequence is P-recursive: it satisfies a linear recurrence with polynomial coefficients
`Sum_{i=0..r} p_i(n) u(n+i) = 0` for all `n`, with nonzero leading coefficient `p_r`. -/
def IsPRecursive (u : ℕ → ℚ) : Prop :=
  ∃ (r : ℕ) (p : ℕ → Polynomial ℚ), p r ≠ 0 ∧
    ∀ n : ℕ, ∑ i ∈ Finset.range (r + 1), (p i).eval (n : ℚ) * u (n + i) = 0

end OMA.S_oeis_a053617

-- Problem: A053617. Permutations avoiding 1234 and 1324.
-- Credit: @yxchen-leo with Codex (GPT-6)
-- Background: Albert et al., arXiv:1510.00269, Section 5.2.
-- For the complement and related avoidance classes see desk notes
-- by @12fn and @HamsaOmar-dev. The proof below works from the definitions.

/- The proof has four parts. First encode permutations by two three-letter
   words and enforce the path constraints, including reflection by inversion.
   Next derive the transfer system, then exclude a quadratic relation by
   reduction modulo two. Arithmetic.via_square gives an arithmetic obstruction
   to a differential equation under a local analytic representation. Finally
   Layers.H_local constructs that representation from the transfer system. -/

namespace Avoidance
open OMA.S_oeis_a053617 Finset
variable {n : ℕ}
abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)

def avoids (σ : Perm n) :=
  occ σ ![1, 2, 3, 4] = 0 ∧ occ σ ![1, 3, 2, 4] = 0

def comp (σ : Perm n) := σ.trans Fin.revPerm

def good (π : Perm n) : Prop :=
  ∀ i j k l : Fin n, i < j → j < k → k < l →
    π l < π j → π j < π i → π l < π k → π k < π i → False

theorem ccomp (σ : Perm n) : comp (comp σ) = σ := by
  ext i
  simp [comp]

theorem occ_iff (σ : Perm n) (q : Fin 4 → ℕ) :
    occ σ q ≠ 0 ↔ ∃ t : Fin 4 → Fin n, (∀ i j, i<j → t i<t j) ∧
      ∀ i j, (σ (t i) < σ (t j) ↔ q i < q j) := by
  simp [occ]

set_option maxHeartbeats 800000 in
theorem good_iff (σ : Perm n) : good (comp σ) ↔ avoids σ := by
  constructor
  · intro hg
    constructor
    · by_contra he
      obtain ⟨t,ht,hp⟩ := (occ_iff _ _).mp he
      apply hg (t 0) (t 1) (t 2) (t 3) (ht _ _ (by decide)) (ht _ _ (by decide)) (ht _ _ (by decide))
      all_goals simp only [comp,Equiv.trans_apply,Fin.revPerm_apply,Fin.rev_lt_rev,hp];decide
    · by_contra he
      obtain ⟨t,ht,hp⟩ := (occ_iff _ _).mp he
      apply hg (t 0) (t 1) (t 2) (t 3) (ht _ _ (by decide)) (ht _ _ (by decide)) (ht _ _ (by decide))
      all_goals simp only [comp,Equiv.trans_apply,Fin.revPerm_apply,Fin.rev_lt_rev,hp];decide
  · rintro ⟨h1,h2⟩ i j k l hij hjk hkl hlj hji hlk hki
    simp only [comp,Equiv.trans_apply,Fin.revPerm_apply,Fin.rev_lt_rev] at hlj hji hlk hki
    have ht : ∀ a b : Fin 4, a < b → ![i,j,k,l] a < ![i,j,k,l] b := by
      intro a b
      fin_cases a <;> fin_cases b <;> simp <;> omega
    rcases lt_or_gt_of_ne (σ.injective.ne hjk.ne) with h|h
    · apply (occ_iff _ _).mpr _ h1
      refine ⟨_,ht,?_⟩
      intro a b
      fin_cases a <;> fin_cases b <;> simp <;> omega
    · apply (occ_iff _ _).mpr _ h2
      refine ⟨_,ht,?_⟩
      intro a b
      fin_cases a <;> fin_cases b <;> simp <;> omega



open scoped Classical

noncomputable def allGood (n : ℕ) := univ.filter (@good n)
theorem count_good (n : ℕ) : a n = (allGood n).card := by
  apply Finset.card_bij (fun σ _ => comp σ)
  · intro σ hσ
    exact mem_filter.mpr ⟨mem_univ _,(good_iff _).mpr (mem_filter.mp hσ).2⟩
  · intro σ _ τ _ he
    simpa only [ccomp] using congrArg comp he
  · intro σ hσ
    have hh := (good_iff (comp σ)).mp (by rw [ccomp];exact (mem_filter.mp hσ).2)
    exact ⟨comp σ,mem_filter.mpr ⟨mem_univ _,hh⟩, ccomp σ⟩

theorem good_inv {π : Perm n} (h : good π) : good π.symm := by
  intro i j k l hij hjk hkl hlj hji hlk hki
  rcases lt_or_gt_of_ne (π.symm.injective.ne hjk.ne) with ht|ht
  · apply h _ _ _ _ hlj ht hki <;> simp only [Equiv.apply_symm_apply] <;> omega
  · apply h _ _ _ _ hlk ht hji <;> simp only [Equiv.apply_symm_apply] <;> omega

noncomputable def invols (n : ℕ) := (allGood n).filter (fun π => π.symm = π)
theorem parity (n : ℕ) : (a n:ZMod 2) = ((invols n).card : ZMod 2) := by
  let s := (allGood n).filter (fun π => π.symm ≠ π)
  have h : ∑ _π ∈ s, (1:ZMod 2) = 0 := by
    apply Finset.sum_involution (fun π _ => π.symm)
    · intros;decide
    · intro π hπ _
      exact (mem_filter.mp hπ).2
    · intros; rfl
    · intro π hπ
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hπ
      apply mem_filter.mpr
      exact ⟨mem_filter.mpr ⟨mem_univ _,good_inv (mem_filter.mp h₁).2⟩,
        by rw [Equiv.symm_symm];exact Ne.symm h₂⟩
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at h
  have he : (invols n).card + s.card = (allGood n).card :=
    Finset.card_filter_add_card_filter_not _
  rw [count_good,←he,Nat.cast_add,h,add_zero]



def upper (π : Perm n) (i : Fin n) := ∀ j < i, π j < π i
def lower (π : Perm n) (i : Fin n) := ∀ j > i, π i < π j
def mid (π : Perm n) (i : Fin n) := ¬upper π i ∧ ¬lower π i
def down (π : Perm n) (i : Fin n) := ¬upper π i ∧ lower π i

theorem trich (π : Perm n) (i : Fin n) : upper π i ∨ down π i ∨ mid π i := by
  unfold down mid
  tauto

theorem up_wit {π : Perm n} {i : Fin n} (h : ¬upper π i) :
    ∃ j, upper π j ∧ j < i ∧ π i < π j := by
  unfold upper at h
  push Not at h
  obtain ⟨j,hji,hij⟩ := h
  have h' := lt_of_le_of_ne hij (π.injective.ne (Ne.symm hji.ne))
  let S := univ.filter (fun x => π i < π x)
  have hs : S.Nonempty := ⟨j,mem_filter.mpr ⟨mem_univ _,h'⟩⟩
  let k := S.min' hs
  have hk : π i < π k := (mem_filter.mp (S.min'_mem hs)).2
  refine ⟨k,?_,lt_of_le_of_lt (S.min'_le _ (mem_filter.mpr ⟨mem_univ j,h'⟩)) hji,hk⟩
  intro l hl
  by_contra! he
  have : k ≤ l := S.min'_le _ (mem_filter.mpr ⟨mem_univ _,hk.trans_le he⟩)
  exact this.not_gt hl

theorem down_wit {π : Perm n} {i : Fin n} (h : ¬lower π i) :
    ∃ j, down π j ∧ i < j ∧ π j < π i := by
  unfold lower at h
  push Not at h
  obtain ⟨j,hij,hji⟩ := h
  have h' := lt_of_le_of_ne hji (π.injective.ne (Ne.symm hij.ne))
  let S := univ.filter (fun x => π x < π i)
  have hs : S.Nonempty := ⟨j,mem_filter.mpr ⟨mem_univ _,h'⟩⟩
  let k := S.max' hs
  have hk : π k < π i := (mem_filter.mp (S.max'_mem hs)).2
  have hi : i < k := lt_of_lt_of_le hij (S.le_max' _ (mem_filter.mpr ⟨mem_univ j,h'⟩))
  refine ⟨k,⟨fun hu => hk.asymm (hu _ hi),?_⟩,hi,hk⟩
  intro l hl
  by_contra! he
  have : l ≤ k := S.le_max' _ (mem_filter.mpr ⟨mem_univ _,he.trans_lt hk⟩)
  exact this.not_gt hl

theorem inc_mid {π : Perm n} (g : good π) {i j : Fin n}
    (hi : mid π i) (hj : mid π j) (h : i<j) : π i < π j := by
  obtain ⟨l,_,hl,hli⟩ := up_wit hi.1
  obtain ⟨r,_,hr,hrj⟩ := down_wit hj.2
  by_contra! he
  exact g _ _ _ _ hl h hr (hrj.trans_le he) hli hrj (he.trans_lt hli)

theorem crossing_criterion (π : Perm n) : good π ↔
    (∀ i j, mid π i → mid π j → i<j → π i<π j) ∧
    (∀ i j k l, upper π i → mid π j → mid π k → down π l →
      i < j → j < k → k < l → π k < π i → π l < π j → False) := by
  constructor
  · intro hg
    refine ⟨fun _ _ => inc_mid hg,?_⟩
    intro i j k l _ hj hk _ hij hjk hkl hki hlj
    have H := inc_mid hg hj hk hjk
    exact hg i j k l hij hjk hkl hlj (H.trans hki) (hlj.trans H) hki
  · rintro ⟨_,h⟩ i j k l hij hjk hkl hlj hji hlk hki
    have hmj : mid π j := ⟨fun u => hji.asymm (u _ hij),fun u => hlj.asymm (u _ (hjk.trans hkl))⟩
    have hmk : mid π k := ⟨fun u => hki.asymm (u _ (hij.trans hjk)),fun u => hlk.asymm (u _ hkl)⟩
    have hup : ∃ a, upper π a ∧ a ≤ i ∧ π i ≤ π a := by
      by_cases hi : upper π i
      · exact ⟨i,hi,le_rfl,le_rfl⟩
      obtain ⟨a,ha,hai,hia⟩ := up_wit hi
      exact ⟨a,ha,hai.le,hia.le⟩
    have hdn : ∃ b, down π b ∧ l ≤ b ∧ π b ≤ π l := by
      by_cases hl : lower π l
      · exact ⟨l,⟨fun hu => hlk.asymm (hu _ hkl), hl⟩,le_rfl,le_rfl⟩
      obtain ⟨b,hb,hlb,hbl⟩ := down_wit hl
      exact ⟨b,hb,hlb.le,hbl.le⟩
    obtain ⟨a,ha,hai,hia⟩ := hup
    obtain ⟨b,hb,hlb,hbl⟩ := hdn
    exact h a j k b ha hmj hmk hb (hai.trans_lt hij) hjk (hkl.trans_le hlb)
      (hki.trans_le hia) (hbl.trans_lt hlj)



abbrev Hue := Fin 3
abbrev U : Hue := 0
abbrev D : Hue := 1
abbrev M : Hue := 2
abbrev Word (n : ℕ) := Fin n → Hue

def slots (w : Word n) (a : Hue) := univ.filter (fun i => w i = a)
def cnt (w : Word n) (a : Hue) := (slots w a).card
def before (w : Word n) (a : Hue) (i : Fin n) := ((slots w a).filter (· < i)).card

variable {w z : Word n} {a : Hue} {i j k l : Fin n}

theorem before_mono (w : Word n) (a : Hue) (h : i ≤ j) : before w a i ≤ before w a j :=
  card_le_card (fun _ hx => mem_filter.mpr
    ⟨(mem_filter.mp hx).1,lt_of_lt_of_le (mem_filter.mp hx).2 h⟩)

theorem before_lt (hi : w i = a) (h : i < j) : before w a i < before w a j := by
  apply card_lt_card
  constructor
  · exact fun _ hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,lt_trans (mem_filter.mp hx).2 h⟩
  · intro he
    have hi' : i ∈ (slots w a).filter (· < j) :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hi⟩,h⟩
    exact lt_irrefl i (mem_filter.mp (he hi')).2

theorem before_bound (hi : w i = a) : before w a i < cnt w a := by
  apply card_lt_card
  refine ⟨filter_subset _ _,fun he => ?_⟩
  exact lt_irrefl i (mem_filter.mp (he (mem_filter.mpr ⟨mem_univ _,hi⟩))).2

theorem before_le (w : Word n) (a : Hue) (i : Fin n) : before w a i ≤ cnt w a :=
  card_filter_le _ _

theorem before_inj (hi : w i = a) (hj : w j = a) (e : before w a i = before w a j) :
    i=j := by
  rcases lt_trichotomy i j with h|h|h
  · exact ((before_lt hi h).ne e).elim
  · exact h
  · exact ((before_lt hj h).ne e.symm).elim

theorem slot_exists {k : ℕ} (h : k < cnt w a) : ∃ i, w i = a ∧ before w a i = k := by
  let v (i : ↥(slots w a)) : Fin (cnt w a) :=
    ⟨before w a i.val, before_bound (mem_filter.mp i.property).2⟩
  have hv : Function.Injective v := by
    intro i j e
    exact Subtype.ext (before_inj (mem_filter.mp i.property).2 (mem_filter.mp j.property).2
      (congrArg Fin.val e))
  have hb : Function.Bijective v := (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hv,by rw [Fintype.card_fin,Fintype.card_coe];rfl⟩
  obtain ⟨i,hi⟩ := hb.surjective ⟨k,h⟩
  exact ⟨i.val,(mem_filter.mp i.property).2,congrArg Fin.val hi⟩

def paired (w z : Word n) (i j : Fin n) :=
  w i = z j ∧ before w (w i) i = before z (w i) j

theorem paired_inj (h : paired w z i j) (g : paired w z i k) : j=k :=
  before_inj h.1.symm g.1.symm (h.2.symm.trans g.2)

theorem paired_symm (h : paired w z i j) : paired z w j i :=
  ⟨h.1.symm,by rw [←h.1];exact h.2.symm⟩

def standard (w z : Word n) (π : Perm n) := ∀ i, paired w z i (π i)
theorem matched (h : ∀ a, cnt w a = cnt z a) : ∃ π, standard w z π := by
  have hm (i : Fin n) : ∃ j, paired w z i j := by
    obtain ⟨j,hj,he⟩ := slot_exists (w:=z) (a:=w i) (k:=before w (w i) i)
      (by rw [← h];exact before_bound rfl)
    exact ⟨j,hj.symm,he.symm⟩
  choose f hf using hm
  have hi : Function.Injective f := by
    intro i j he
    exact paired_inj (paired_symm (hf i)) (by rw [he];exact paired_symm (hf j))
  exact ⟨Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hi,rfl⟩),hf⟩



variable {π : Perm n}
theorem standard.of_inc (π : Perm n) (w : Word n)
    (hi : ∀ i j, w i = w j → i < j → π i < π j) :
    standard w (w ∘ π.symm) π := by
  intro i
  refine ⟨by simp,?_⟩
  unfold before slots
  apply Finset.card_bij' (fun j _ => π j) (fun j _ => π.symm j)
  · intro j hj
    simp at hj ⊢
    exact ⟨hj.1,hi j i hj.1 hj.2⟩
  · intro j hj
    simp at hj ⊢
    refine ⟨hj.1,?_⟩
    rcases lt_trichotomy (π.symm j) i with h|h|h
    · exact h
    · have h' := congrArg π h
      rw [Equiv.apply_symm_apply] at h'
      exact (hj.2.ne h').elim
    · have h' := hi _ _ hj.1.symm h
      rw [Equiv.apply_symm_apply] at h'
      exact (h'.asymm hj.2).elim
  · simp
  · simp

theorem standard.inc (p : standard w z π) (h : w i = w j) (hl : i < j) : π i < π j := by
  by_contra! e
  have hh := before_lt (w:=w) (i:=i) rfl hl
  have hj := (p j).2
  rw [←h] at hj
  rw [(p i).2,hj] at hh
  exact hh.not_ge (before_mono _ _ e)

theorem standard.count (p : standard w z π) (a : Hue) : cnt w a = cnt z a := by
  unfold cnt slots
  apply Finset.card_bij' (fun j _ => π j) (fun j _ => π.symm j)
  · intro j hj
    simpa [←(p j).1] using (mem_filter.mp hj).2
  · intro j hj
    have h := (p (π.symm j)).1
    rw [Equiv.apply_symm_apply] at h
    exact mem_filter.mpr ⟨mem_univ _,h.trans (mem_filter.mp hj).2⟩
  · simp
  · simp

theorem left_exists (p : standard w z π) (hj : w j ≠ a) :
    before z a (π j) < before w a i ↔ ∃ l, w l=a ∧ l < i ∧ π j<π l := by
  constructor
  · intro h
    obtain ⟨l,hl,he⟩ := slot_exists (h.trans_le (before_le w a i))
    have hc := (p l).2
    rw [hl,he] at hc
    refine ⟨l,hl,?_,?_⟩
    · by_contra! h'
      exact h.not_ge (he ▸ before_mono w a h')
    · rcases lt_trichotomy (π j) (π l) with h'|h'|h'
      · exact h'
      · exact (hj ((congrArg w (π.injective h')).trans hl)).elim
      have hh := before_lt (((p l).1.symm).trans hl) h'
      exact (hh.ne hc.symm).elim
  · rintro ⟨l,hl,hli,hjl⟩
    have hh := (p l).2
    rw [hl] at hh
    exact (before_mono z a hjl.le).trans_lt (hh ▸ before_lt hl hli)

theorem right_exists (p : standard w z π) (hi : w i ≠ a) :
    before w a i < before z a (π j) ↔ ∃ l, w l=a ∧ i < l ∧ π l<π j := by
  have hp : standard z w π.symm := by
    intro r
    simpa using paired_symm (p (π.symm r))
  have hh := left_exists hp (i:=π j) (j:=π i) (a:=a) (by rw [←(p i).1];exact hi)
  rw [Equiv.symm_apply_apply] at hh
  rw [hh]
  constructor
  · rintro ⟨l,hl,hlj,hil⟩
    refine ⟨π.symm l,?_,hil,by simpa using hlj⟩
    rw [(p _).1,Equiv.apply_symm_apply,hl]
  · rintro ⟨l,hl,hil,hlj⟩
    exact ⟨π l,(p l).1.symm.trans hl,hlj,by simpa using hil⟩



noncomputable def coloring (π : Perm n) (i : Fin n) : Hue :=
  if upper π i then U else if lower π i then D else M

theorem isU : coloring π i = U ↔ upper π i := by
  by_cases h : upper π i <;> by_cases h' : lower π i <;> simp [coloring,U,D,M,h,h']
theorem isD : coloring π i = D ↔ down π i := by
  by_cases h : upper π i <;> by_cases h' : lower π i <;> simp [coloring,U,D,M,down,h,h']
theorem isM : coloring π i = M ↔ mid π i := by
  by_cases h : upper π i <;> by_cases h' : lower π i <;> simp [coloring,U,D,M,mid,h,h']

theorem hue_cases (a : Hue) : a = U ∨ a = D ∨ a = M := by fin_cases a <;> decide
noncomputable def code (π : Perm n) : Word n × Word n :=
  (coloring π,coloring π ∘ π.symm)
theorem std_code (g : good π) : standard (code π).1 (code π).2 π := by
  apply standard.of_inc
  intro i j he hj
  rcases hue_cases (coloring π i) with h|h|h
  · exact (isU.mp (he.symm.trans h)) i hj
  · exact (isD.mp h).2 j hj
  · exact inc_mid g (isM.mp h) (isM.mp (he.symm.trans h)) hj

def rules (w z : Word n) (π : Perm n) :=
  (∀ i, w i ≠ U → before z U (π i) < before w U i) ∧
  (∀ i, w i = M → before w D i < before z D (π i)) ∧
  ∀ i j, w i = M → w j = M → i<j →
    before w U i ≤ before z U (π j) ∨ before z D (π i) ≤ before w D j

theorem code_rules (g : good π) : rules (code π).1 (code π).2 π := by
  have h := std_code g
  let w := (code π).1
  have hu (i : Fin n) : w i = U ↔ upper π i := isU
  have hd (i : Fin n) : w i = D ↔ down π i := isD
  have hm (i : Fin n) : w i = M ↔ mid π i := isM
  refine ⟨?_,?_,?_⟩
  · intro i hi
    obtain ⟨l,hl,hli,hil⟩ := up_wit (fun h' => hi ((hu i).mpr h'))
    exact (left_exists h hi).mpr ⟨l,(hu _).mpr hl,hli,hil⟩
  · intro i hi
    obtain ⟨l,hl,hil,hli⟩ := down_wit ((hm _).mp hi).2
    exact (right_exists h (a:=D) (by rw [hi];decide)).mpr ⟨l,(hd _).mpr hl,hil,hli⟩
  · intro i j hi hj hij
    by_contra! hn
    obtain ⟨l,hl,hli,hjl⟩ := (left_exists h (a:=U) (j:=j) (by rw [hj];decide)).mp hn.1
    obtain ⟨r,hr,hjr,hri⟩ := (right_exists h (a:=D) (i:=j) (by rw [hj];decide)).mp hn.2
    exact ((crossing_criterion _).mp g).2 _ _ _ _ ((hu _).mp hl) ((hm _).mp hi)
      ((hm _).mp hj) ((hd _).mp hr) hli hij hjr hjl hri



theorem rules.upper_iff (h : rules w z π) (p : standard w z π) : w i = U ↔ upper π i := by
  constructor
  · intro hi j hj
    by_cases hj' : w j = U
    · exact p.inc (hj'.trans hi.symm) hj
    have hu := (h.1 j hj').trans_le (before_mono w U hj.le)
    have hh := (p i).2
    rw [hi] at hh
    rw [hh] at hu
    by_contra! he
    exact hu.not_ge (before_mono _ _ he)
  · intro hi
    by_contra hn
    obtain ⟨l,_,hl,he⟩ := (left_exists p hn).mp (h.1 _ hn)
    exact he.asymm (hi l hl)

theorem rules.down_iff (h : rules w z π) (p : standard w z π) : w i = D ↔ down π i := by
  constructor
  · intro hi
    refine ⟨fun hu => (by decide : D ≠ U) (hi.symm.trans ((h.upper_iff p).mpr hu)),?_⟩
    intro j hj
    rcases hue_cases (w j) with h'|h'|h'
    · exact (h.upper_iff p).mp h' i hj
    · exact p.inc (hi.trans h'.symm) hj
    · have hd := (before_mono w D hj.le).trans_lt (h.2.1 _ h')
      have hh := (p i).2
      rw [hi] at hh
      rw [hh] at hd
      by_contra! he
      exact hd.not_ge (before_mono _ _ he)
  · rintro ⟨hi,hd⟩
    rcases hue_cases (w i) with h'|h'|h'
    · exact (hi ((h.upper_iff p).mp h')).elim
    · exact h'
    obtain ⟨l,_,hl,he⟩ := (right_exists p (a:=D) (by rw [h'];decide)).mp (h.2.1 _ h')
    exact (he.asymm (hd l hl)).elim

theorem rules.recover (h : rules w z π) (p : standard w z π) : code π = (w,z) := by
  have hc : coloring π = w := by
    funext i
    rcases hue_cases (w i) with hi|hi|hi
    · exact ((isU.mpr ((h.upper_iff p).mp hi))).trans hi.symm
    · exact ((isD.mpr ((h.down_iff p).mp hi))).trans hi.symm
    · rcases hue_cases (coloring π i) with h'|h'|h'
      · exact h'.trans ((h.upper_iff p).mpr (isU.mp h')).symm
      · exact h'.trans ((h.down_iff p).mpr (isD.mp h')).symm
      · exact h'.trans hi.symm
  unfold code
  rw [hc]
  congr 1
  funext j
  simpa using (p (π.symm j)).1

theorem rules.good_perm (h : rules w z π) (p : standard w z π) : good π := by
  have he : coloring π = w := congrArg Prod.fst (h.recover p)
  have hm (i) : mid π i → w i = M := by rw [←he];exact isM.mpr
  apply (crossing_criterion _).mpr
  refine ⟨fun i j hi hj => p.inc ((hm i hi).trans (hm j hj).symm),?_⟩
  intro i j k l hi hj hk hl hij hjk hkl hki hlj
  have hu := (left_exists p (i:=j) (j:=k) (a:=U) (by rw [hm k hk];decide)).mpr
    ⟨i,(h.upper_iff p).mpr hi,hij,hki⟩
  have hd := (right_exists p (i:=k) (j:=j) (a:=D) (by rw [hm k hk];decide)).mpr
    ⟨l,(h.down_iff p).mpr hl,hkl,hlj⟩
  exact (h.2.2 j k (hm _ hj) (hm _ hk) hjk).elim hu.not_ge hd.not_ge



def valid (w z : Word n) : Prop :=
  (∀ a, cnt w a = cnt z a) ∧
  (∀ i j, paired w z i j → w i ≠ U → before z U j < before w U i) ∧
  (∀ i j, paired w z i j → w i = M → before w D i < before z D j) ∧
  (∀ i j k l, paired w z i j → paired w z k l → w i = M → w k = M → i < k →
    before w U i ≤ before z U l ∨ before z D j ≤ before w D k)

theorem valid_iff (p : standard w z π) : valid w z ↔ rules w z π := by
  constructor
  · rintro ⟨_,h1,h2,h3⟩
    exact ⟨fun i => h1 _ _ (p i),fun i => h2 _ _ (p i), fun i j => h3 _ _ _ _ (p i) (p j)⟩
  · rintro ⟨h1,h2,h3⟩
    refine ⟨p.count,?_,?_,?_⟩
    · intro i j h
      rw [paired_inj h (p i)]
      exact h1 _
    · intro i j h
      rw [paired_inj h (p i)]
      exact h2 _
    · intro i j k l h g
      rw [paired_inj h (p i),paired_inj g (p k)]
      exact h3 _ _

noncomputable def paths (n : ℕ) :=
  univ.filter (fun wz : Word n × Word n => valid wz.1 wz.2)

theorem count_paths (n : ℕ) : OMA.S_oeis_a053617.a n = (paths n).card := by
  rw [count_good]
  apply Finset.card_bij (fun π _ => code π)
  · intro π hπ
    have hg : good π := (mem_filter.mp hπ).2
    exact mem_filter.mpr ⟨mem_univ _,(valid_iff (std_code hg)).mpr (code_rules hg)⟩
  · intro π hp τ ht e
    have h₁ := std_code (π:=π) (mem_filter.mp hp).2
    have h₂ := std_code (π:=τ) (mem_filter.mp ht).2
    rw [e] at h₁
    apply Equiv.ext
    intro i
    exact paired_inj (h₁ _) (h₂ _)
  · rintro ⟨w,z⟩ h
    have hv : valid w z := (mem_filter.mp h).2
    obtain ⟨π,hπ⟩ := matched hv.1
    have hr := (valid_iff hπ).mp hv
    exact ⟨π,mem_filter.mpr ⟨mem_univ _,hr.good_perm hπ⟩,hr.recover hπ⟩



abbrev L := List Hue
abbrev u (x : L) := x.count U
abbrev d (x : L) := x.count D
abbrev m (x : L) := x.count M
def atL (x : L) (a : Hue) (p : L) := ∃ y, x=p++a::y

theorem count_take (w : Word n) (a : Hue) (k : ℕ) (h : k≤n) :
    ((List.ofFn w).take k).count a = ((slots w a).filter (fun i => i.val<k)).card := by
  induction k with
  | zero => simp
  | succ k ih =>
    let j : Fin n := ⟨k,h⟩
    rw [List.take_succ_eq_append_getElem (by simp;exact h), List.count_append,
      List.count_singleton,List.getElem_ofFn,ih (by omega)]
    simp only [beq_iff_eq]
    change _ + (if w j = a then _ else _) = _
    by_cases hj : w j = a
    · have he : (slots w a).filter (fun i => i.val<k+1) =
          insert j ((slots w a).filter (fun i => i.val<k)) := by
        ext i
        simp only [mem_filter,mem_insert,slots,mem_univ,true_and]
        by_cases hi : i=j
        · subst i; simp [hj,j]
        · have : i.val ≠ k := fun h => hi (Fin.ext h)
          simp only [hi,false_or]
          exact and_congr_right' (by omega)
      rw [he,card_insert_of_notMem (by simp [j]),ite_eq_left hj]
    · have he : (slots w a).filter (fun i => i.val<k+1) =
          (slots w a).filter (fun i => i.val<k) := by
        ext i
        simp only [mem_filter,slots,mem_univ,true_and]
        by_cases hi : i=j
        · subst i; simp [hj]
        · have : i.val ≠ k := fun h => hi (Fin.ext h)
          exact and_congr_right' (by omega)
      rw [he,ite_eq_right hj,add_zero]

theorem count_of (w : Word n) (a : Hue) : (List.ofFn w).count a = cnt w a := by
  have he := count_take w a n le_rfl
  rw [List.take_of_length_le (by simp),filter_true_of_mem (fun i _ => i.isLt)] at he
  exact he

abbrev pre (w : Word n) (i : Fin n) := (List.ofFn w).take i.val
theorem before_eq (w : Word n) (a : Hue) (i : Fin n) :
    (pre w i).count a = before w a i := count_take w a i.val i.isLt.le

theorem at_pre (w : Word n) (i : Fin n) : atL (List.ofFn w) (w i) (pre w i) := by
  have h := List.take_append_drop i.val (List.ofFn w)
  rw [List.drop_eq_getElem_cons (by simp), List.getElem_ofFn] at h
  exact ⟨_,h.symm⟩

theorem exists_pre {p : L} (h : atL (List.ofFn w) a p) : ∃ i, w i=a ∧ p=pre w i := by
  obtain ⟨l,hl⟩ := h
  have hi : p.length<n := by
    have := congrArg List.length hl
    simp only [List.length_ofFn,List.length_append,List.length_cons] at this
    omega
  refine ⟨⟨p.length,hi⟩,?_,?_⟩
  · have hh : ((List.ofFn w)[p.length]'(by simp;exact hi)) = a := by
      simp [hl]
    rwa [List.getElem_ofFn] at hh
  · unfold pre
    rw [hl]
    exact List.take_left.symm

theorem len (x : L) : x.length = u x + d x + m x := by
  induction x with
  | nil => simp [u,d,m]
  | cons i x ih =>
    fin_cases i <;> simp [u,d,m,U,D,M] at ih ⊢ <;> omega



def regular (h k : ℕ) (x y : L) : Prop :=
  ∀ p q, atL x D p → atL y D q → d p = k+d q → u q < h+u p

def mark (x y p q : L) := atL x M p ∧ atL y M q ∧ m p=m q

def clearMark (h k : ℕ) (p q : L) :=
  u q < h+u p ∧ d p < k+d q ∧ (h ≤ u q ∨ k ≤ d p)

def later (h k : ℕ) (p q r s : L) :=
  h+u p ≤ u s ∨ k+d q ≤ d r

def walk (h k : ℕ) (x y : L) : Prop :=
  h+u x = u y ∧ k+d y = d x ∧ m x=m y ∧ regular h k x y ∧
    (∀ p q, mark x y p q → clearMark h k p q) ∧
    (∀ p q r s, mark x y p q → mark x y r s → m p < m r → later h k p q r s)

theorem mark_exists {p q : L} (h : mark (List.ofFn w) (List.ofFn z) p q) :
    ∃ i j, w i = M ∧ paired w z i j ∧ p=pre w i ∧ q=pre z j := by
  obtain ⟨i,hi,rfl⟩ := exists_pre h.1
  obtain ⟨j,hj,rfl⟩ := exists_pre h.2.1
  have he := h.2.2
  simp only [m,before_eq] at he
  exact ⟨i,j,hi,⟨hi.trans hj.symm,by rw [hi];exact he⟩,rfl,rfl⟩

theorem mark_pre (h : paired w z i j) (a : w i = M) :
    mark (List.ofFn w) (List.ofFn z) (pre w i) (pre z j) := by
  have hi := at_pre w i
  have hj := at_pre z j
  rw [a] at hi
  rw [← h.1,a] at hj
  have hh := h.2
  rw [a] at hh
  exact ⟨hi,hj,by simp only [m,before_eq,hh]⟩

theorem valid_walk (w z : Word n) :
    valid w z ↔ walk 0 0 (List.ofFn w) (List.ofFn z) := by
  constructor
  · rintro ⟨hc,hU,hD,hM⟩
    refine ⟨by simp [u,count_of,hc],by simp [d,count_of,hc],by simp [m,count_of,hc],?_,?_,?_⟩
    · intro p q hp hq he
      obtain ⟨i,hi,rfl⟩ := exists_pre hp
      obtain ⟨j,hj,rfl⟩ := exists_pre hq
      simp only [d,before_eq,zero_add] at he
      have hh := hU i j ⟨hi.trans hj.symm,by rw [hi];exact he⟩ (by rw [hi];decide)
      simpa only [u,before_eq,zero_add] using hh
    · intro p q h
      obtain ⟨i,j,hi,hij,rfl,rfl⟩ := mark_exists h
      simp only [clearMark,u,d,before_eq,zero_add]
      exact ⟨hU i j hij (by rw [hi];decide),hD i j hij hi,Or.inl (Nat.zero_le _)⟩
    · intro p q r s h g he
      obtain ⟨i,j,hi,hij,rfl,rfl⟩ := mark_exists h
      obtain ⟨k,l,hk,hkl,rfl,rfl⟩ := mark_exists g
      simp only [m,before_eq] at he
      have hik : i < k := by by_contra! hn;exact he.not_ge (before_mono _ _ hn)
      simpa only [later,u,d,before_eq,zero_add] using hM _ _ _ _ hij hkl hi hk hik
  · rintro ⟨hu,hd,hm,hr,hc,hl⟩
    simp only [u,d,m,count_of,zero_add] at hu hd hm
    refine ⟨?_,?_,?_,?_⟩
    · intro b
      rcases hue_cases b with rfl|rfl|rfl
      · exact hu
      · exact hd.symm
      · exact hm
    · intro i j hij hi
      rcases hue_cases (w i) with hi'|hi'|hi'
      · contradiction
      · have h₁ := at_pre w i
        have h₂ := at_pre z j
        have h₃ := hij.2
        rw [hi'] at h₁ h₃
        rw [←hij.1,hi'] at h₂
        simpa only [u,before_eq,zero_add] using hr _ _ h₁ h₂ (by simp [d,before_eq,h₃])
      · simpa only [u,before_eq,zero_add] using (hc _ _ (mark_pre hij hi')).1
    · intro i j hij hi
      simpa only [d,before_eq,zero_add] using (hc _ _ (mark_pre hij hi)).2.1
    · intro i j k l hij hkl hi hk hik
      have hh := hl _ _ _ _ (mark_pre hij hi) (mark_pre hkl hk)
        (by simp only [m,before_eq];exact before_lt hi hik)
      simpa only [later,u,d,before_eq,zero_add] using hh



variable {x y p q r s : L} {h k H K : ℕ}
abbrev cut (p x : L) := p ++ M :: x
theorem cu (p x : L) : u (cut p x) = u p + u x := by simp [u,cut,U,M]
theorem cd (p x : L) : d (cut p x) = d p + d x := by simp [d,cut,D,M]
theorem cm (p x : L) : m (cut p x) = m p + (m x+1) := by simp [m,cut]

theorem atL.le (ha : atL x a p) (b : Hue) : p.count b ≤ x.count b := by
  obtain ⟨y,rfl⟩ := ha
  rw [List.count_append]
  omega

theorem atL.lt (ha : atL x a p) : p.count a < x.count a := by
  obtain ⟨y,rfl⟩ := ha
  simp

theorem atL.cut_iff : atL (cut p x) a r ↔
    atL p a r ∨ (p=r ∧ a=M) ∨ ∃ t, atL x a t ∧ r=cut p t := by
  constructor
  · rintro ⟨y,hy⟩
    rcases List.append_eq_append_iff.mp hy with ⟨l,rfl,hl⟩|⟨l,rfl,hl⟩
    · cases l with
      | nil =>
        simp at hl
        exact Or.inr (Or.inl ⟨by simp,hl.1.symm⟩)
      | cons b l =>
        simp at hl
        obtain ⟨rfl,rfl⟩ := hl
        exact Or.inr (Or.inr ⟨l,⟨y,rfl⟩,rfl⟩)
    · cases l with
      | nil =>
        simp at hl
        exact Or.inr (Or.inl ⟨by simp,hl.1⟩)
      | cons b l =>
        simp at hl
        obtain ⟨rfl,rfl⟩ := hl
        exact Or.inl ⟨l,rfl⟩
  · rintro (⟨y,rfl⟩|⟨rfl,rfl⟩|⟨t,⟨y,rfl⟩,rfl⟩)
    · exact ⟨y ++ M::x,by simp [cut]⟩
    · exact ⟨x,rfl⟩
    · exact ⟨y,by simp [cut]⟩

theorem atD : atL (cut p x) D r ↔ atL p D r ∨ ∃ t, atL x D t ∧ r=cut p t := by
  rw [atL.cut_iff]
  simp [D,M]

theorem atM (hp : m p=0) :
    atL (cut p x) M r ↔ p=r ∨ ∃ t, atL x M t ∧ r=cut p t := by
  have he : ¬ atL p M r := fun h => (show m r < m p from h.lt).not_ge (by omega)
  simp [atL.cut_iff,he]

theorem mark_cut (hp : m p=0) (hq : m q=0) :
    mark (cut p x) (cut q y) r s ↔
    (p=r ∧ q=s) ∨ ∃ t v, mark x y t v ∧ r=cut p t ∧ s=cut q v := by
  unfold mark
  rw [atM hp,atM hq]
  constructor
  · rintro ⟨h1,h2,h3⟩
    rcases h1 with rfl|⟨t,ht,rfl⟩ <;> rcases h2 with rfl|⟨v,hv,rfl⟩
    · exact Or.inl ⟨rfl,rfl⟩
    · rw [cm] at h3; omega
    · rw [cm] at h3; omega
    · rw [cm,cm] at h3
      exact Or.inr ⟨t,v,⟨ht,hv,by omega⟩,rfl,rfl⟩
  · rintro (⟨rfl,rfl⟩|⟨t,v,⟨ht,hv,he⟩,rfl,rfl⟩)
    · exact ⟨Or.inl rfl,Or.inl rfl,by omega⟩
    · exact ⟨Or.inr ⟨_,ht,rfl⟩,Or.inr ⟨_,hv,rfl⟩,by rw [cm,cm];omega⟩



theorem reg_cut (hU : h+u p=H+u q) (hD : k+d q=K+d p) (hH : 0<H) :
    regular h k (cut p x) (cut q y) ↔ regular h k p q ∧ regular H K x y := by
  constructor
  · intro hr
    constructor
    · exact fun _ _ ha hb => hr _ _ (atD.mpr (.inl ha)) (atD.mpr (.inl hb))
    intro r s ha hb he
    have hn := hr _ _ (atD.mpr (.inr ⟨r,ha,rfl⟩)) (atD.mpr (.inr ⟨s,hb,rfl⟩))
      (by rw [cd,cd];omega)
    rw [cu,cu] at hn
    omega
  · rintro ⟨hp,hx⟩ r s ha hb he
    rcases atD.mp ha with hr|⟨t,ht,rfl⟩ <;> rcases atD.mp hb with hs|⟨v,hv,rfl⟩
    · exact hp _ _ hr hs he
    · have hdr : d r < d p := hr.lt
      rw [cd] at he
      omega
    · have hus : u s ≤ u q := hs.le U
      rw [cu]
      omega
    · rw [cd,cd] at he
      have hn := hx _ _ ht hv (by omega)
      rw [cu,cu]
      omega

theorem walk_cut (hp : m p=0) (hq : m q=0) (hU : h+u p=H+u q) (hD : k+d q=K+d p) :
    walk h k (cut p x) (cut q y) ↔
    0<H ∧ 0<K ∧ (h≤u q ∨ k≤d p) ∧ regular h k p q ∧ walk H K x y := by
  have hi : mark (cut p x) (cut q y) p q := (mark_cut hp hq).mpr (.inl ⟨rfl,rfl⟩)
  have lift {r s} (ht : mark x y r s) : mark (cut p x) (cut q y) (cut p r) (cut q s) :=
    (mark_cut hp hq).mpr (.inr ⟨r,s,ht,rfl,rfl⟩)
  unfold walk
  rw [cu,cu,cd,cd,cm,cm]
  constructor
  · rintro ⟨hu,hd,hm,hr,hc,hl⟩
    obtain ⟨hu₀,hd₀,ha⟩ := hc _ _ hi
    have hH : 0<H := by omega
    obtain ⟨hr₀,hr₁⟩ := (reg_cut hU hD hH).mp hr
    refine ⟨hH,by omega,ha,hr₀,by omega,by omega,by omega,hr₁,?_,?_⟩
    · intro r s he
      have hc' := hc _ _ (lift he)
      have hl' := hl _ _ _ _ hi (lift he) (by rw [cm];omega)
      unfold clearMark at *
      unfold later at hl'
      rw [cu,cu,cd,cd] at hc'
      rw [cu,cd] at hl'
      omega
    · intro r s t v he hg he'
      have hl' := hl _ _ _ _ (lift he) (lift hg) (by rw [cm,cm];omega)
      unfold later at *
      rw [cu,cu,cd,cd] at hl'
      omega
  · rintro ⟨hH,hK,ha,hr₀,hu,hd,hm,hr,hc,hl⟩
    refine ⟨by omega,by omega,by omega,(reg_cut hU hD hH).mpr ⟨hr₀,hr⟩,?_,?_⟩
    · intro r s he
      rcases (mark_cut hp hq).mp he with ⟨rfl,rfl⟩|⟨t,v,hv,rfl,rfl⟩
      · exact ⟨by omega,by omega,ha⟩
      · have hh := hc _ _ hv
        unfold clearMark at *
        rw [cu,cu,cd,cd]
        omega
    · intro r s t v he hg ht
      unfold later
      rcases (mark_cut hp hq).mp hg with ⟨rfl,rfl⟩|⟨a,b,hb,rfl,rfl⟩
      · omega
      rcases (mark_cut hp hq).mp he with ⟨rfl,rfl⟩|⟨c,e,he',rfl,rfl⟩
      · have hh := (hc _ _ hb).2.2
        rw [cu,cd]
        omega
      rw [cm,cm] at ht
      have hh := hl _ _ _ _ he' hb (by omega)
      unfold later at hh
      rw [cu,cu,cd,cd]
      omega



def meet (h k : ℕ) (p q : L) : Prop := h+u p=u q ∧ d p=k+1+d q
def cross (h k : ℕ) (x y : L) : Prop :=
  ∃ p q, p <+: x ∧ q <+: y ∧ meet h k p q

theorem cross_le {x y : L} {h k : ℕ} (hx : h+u x ≤ u y) (hy : k+1+d y ≤ d x) : cross h k x y := by
  generalize heq : x.length+y.length = N
  induction N using Nat.strong_induction_on generalizing x y with
  | h N ih =>
  by_cases hh : h+u x = u y
  · by_cases he : d x=k+1+d y
    · exact ⟨x,y,List.prefix_rfl,List.prefix_rfl,hh,he⟩
    cases x using List.reverseRecOn with
    | nil => simp [d] at hy
    | append_singleton t b =>
      have hu : u t ≤ u (t++[b]) := List.IsPrefix.count_le U (List.prefix_append _ _)
      have hd : d (t++[b]) ≤ d t + 1 := by simp [d,List.count_singleton];split <;> omega
      obtain ⟨p,q,hp,hq,hc⟩ := ih (t.length+y.length) (by simp at heq;omega) (x:=t) (y:=y) (by omega) (by omega) rfl
      exact ⟨p,q,hp.trans (List.prefix_append _ _),hq,hc⟩
  · cases y using List.reverseRecOn with
    | nil => simp [u] at hx hh;omega
    | append_singleton t b =>
      have hd : d t ≤ d (t++[b]) := List.IsPrefix.count_le D (List.prefix_append _ _)
      have hu : u (t++[b]) ≤ u t+1 := by simp [u,List.count_singleton];split <;> omega
      obtain ⟨p,q,hp,hq,hc⟩ := ih (x.length+t.length) (by simp at heq;omega) (x:=x) (y:=t) (by omega) (by omega) rfl
      exact ⟨p,q,hp,hq.trans (List.prefix_append _ _),hc⟩


theorem split_first (h : 0 < x.count a) : ∃ p r, x=p++a::r ∧ p.count a=0 := by
  induction x with
  | nil => simp at h
  | cons b x ih =>
    by_cases hb : b=a
    · exact ⟨[],x,by simp [hb],rfl⟩
    simp [hb] at h
    obtain ⟨p,r,rfl,hp⟩ := ih (by simpa using h)
    exact ⟨b::p,r,rfl,by simp [hb,hp]⟩

theorem split_last (h : 0 < x.count a) : ∃ p r, x=p++a::r ∧ r.count a=0 := by
  obtain ⟨p,r,he,hp⟩ := split_first (x:=x.reverse) (a:=a) (by simpa using h)
  refine ⟨r.reverse,p.reverse,?_,by simpa using hp⟩
  simpa using congrArg List.reverse he

theorem cross_iff (hend : d x ≤ k+d y) :
    cross h k x y ↔ ¬ regular h k x y := by
  constructor
  · rintro ⟨p,q,⟨r,rfl⟩,⟨s,rfl⟩,hu,hd⟩ hr
    simp only [d,List.count_append] at hend
    change d p+d r ≤ k+(d q+d s) at hend
    obtain ⟨a,b,hp,hb⟩ := split_last (a:=D) (x:=p) (by change 0<d p;omega)
    obtain ⟨c,e,hs,hc⟩ := split_first (a:=D) (x:=s) (by change 0<d s;omega)
    subst p s
    have hdp : d (a++D::b) = d a+1 := by simp [d,hb]
    have hdc : d (q++c)=d q := by simp [d,hc]
    have hn := hr a (q++c) ⟨b++r,by simp⟩ ⟨e,by simp⟩ (by omega)
    have h1 : u a ≤ u (a++D::b) := List.IsPrefix.count_le U (List.prefix_append _ _)
    have h2 : u q ≤ u (q++c) := List.IsPrefix.count_le U (List.prefix_append _ _)
    omega
  · intro hn
    unfold regular at hn
    push Not at hn
    obtain ⟨p,q,⟨r,rfl⟩,⟨s,rfl⟩,hd,hu⟩ := hn
    have he := cross_le (h:=h) (k:=k) (x:=p++[D]) (y:=q)
      (by simpa [u,D,U] using hu) (by simp [d] at hd ⊢;omega)
    obtain ⟨a,b,ha,hb,he⟩ := he
    exact ⟨a,b,ha.trans ⟨r,by simp⟩,hb.trans (List.prefix_append _ _),he⟩



def firstMeet (h k : ℕ) (x y p q : L) :=
  p <+: x ∧ q <+: y ∧ meet h k p q ∧
    ∀ r s, r <+: x → s <+: y → meet h k r s → p.length ≤ r.length

theorem first_exists (hc : cross h k x y) : ∃ p q, firstMeet h k x y p q := by
  let P (i : ℕ) := ∃ p q, p <+: x ∧ q <+: y ∧ meet h k p q ∧ p.length=i
  have hp : ∃ i, P i := by
    obtain ⟨p,q,ha,hb,he⟩ := hc
    exact ⟨_,p,q,ha,hb,he,rfl⟩
  obtain ⟨p,q,ha,hb,he,hn⟩ := Nat.find_spec hp
  exact ⟨p,q,ha,hb,he,fun r s hr hs h' => hn.le.trans
    (Nat.find_min' hp ⟨r,s,hr,hs,h',rfl⟩)⟩

theorem meet_len (hp : m p=0) (hq : m q=0) (he : meet h k p q) :
    h+p.length=k+1+q.length := by
  rw [len p,len q]
  unfold meet at he
  omega

theorem first_unique (hx : m x=0) (hy : m y=0)
    (hp : firstMeet h k x y p q) (hr : firstMeet h k x y r s) : p=r ∧ q=s := by
  have e := le_antisymm (hp.2.2.2 _ _ hr.1 hr.2.1 hr.2.2.1)
    (hr.2.2.2 _ _ hp.1 hp.2.1 hp.2.2.1)
  have hh {l t : L} (hl : l <+: t) (ht : m t=0) : m l=0 :=
    Nat.eq_zero_of_le_zero ((hl.count_le M).trans ht.le)
  have e₁ := meet_len (hh hp.1 hx) (hh hp.2.1 hy) hp.2.2.1
  have e₂ := meet_len (hh hr.1 hx) (hh hr.2.1 hy) hr.2.2.1
  exact ⟨(List.prefix_of_prefix_length_le hp.1 hr.1 e.le).eq_of_length e,
    (List.prefix_of_prefix_length_le hp.2.1 hr.2.1 (by omega)).eq_of_length (by omega)⟩

theorem first_swap (hp : m p=0) (hq : m q=0) (hr : m r=0) (hs : m s=0)
    (he : firstMeet h k (p++r) (q++s) p q) :
    firstMeet h k (p++s) (q++r) p q := by
  refine ⟨List.prefix_append _ _,List.prefix_append _ _,he.2.2.1,?_⟩
  intro a b ha hb h'
  have hma : m a=0 := Nat.eq_zero_of_le_zero
    ((ha.count_le M).trans (by simp [m] at hp hs ⊢;omega))
  have hmb : m b=0 := Nat.eq_zero_of_le_zero
    ((hb.count_le M).trans (by simp [m] at hq hr ⊢;omega))
  have e₁ := meet_len hp hq he.2.2.1
  have e₂ := meet_len hma hmb h'
  by_contra! ht
  have h₁ : a <+: p := List.prefix_of_prefix_length_le ha (List.prefix_append _ _) ht.le
  have h₂ : b <+: q := List.prefix_of_prefix_length_le hb (List.prefix_append _ _) (by omega)
  exact ht.not_ge (he.2.2.2 _ _ (h₁.trans he.1) (h₂.trans he.2.1) h')



abbrev Pair := L × L
abbrev wt (v : Pair) := v.1.length + v.2.length
def binary (v : Pair) := m v.1=0 ∧ m v.2=0
def dst (h k H K : ℕ) (v : Pair) :=
  h+u v.1=H+u v.2 ∧ k+d v.2=K+d v.1
def revDst (h k H K : ℕ) (v : Pair) :=
  h+u v.1+H=u v.2 ∧ k+1+d v.2+K+1=d v.1
def allowed (h k : ℕ) (v : Pair) := h≤u v.2 ∨ k≤d v.1

noncomputable def reflect (h k : ℕ) (v : Pair) : Pair :=
  if he : cross h k v.1 v.2 then
    let p := (first_exists he).choose
    let q := (first_exists he).choose_spec.choose
    (p++v.2.drop q.length,q++v.1.drop p.length)
  else v

theorem reflect_eq (hp : m p=0) (hq : m q=0) (hr : m r=0) (hs : m s=0)
    (he : firstMeet h k (p++r) (q++s) p q) :
    reflect h k (p++r,q++s) = (p++s,q++r) := by
  have hc : cross h k (p++r) (q++s) := ⟨p,q,he.1,he.2.1,he.2.2.1⟩
  unfold reflect
  rw [dite_eq_left hc]
  obtain ⟨h₁,h₂⟩ := first_unique (by simp [m] at hp hr ⊢;omega)
    (by simp [m] at hq hs ⊢;omega) (first_exists hc).choose_spec.choose_spec he
  dsimp only
  rw [h₂,h₁,List.drop_left,List.drop_left]

theorem reflect_spec {v : Pair} (hb : binary v) (hc : cross h k v.1 v.2) :
    let w := reflect h k v
    binary w ∧ cross h k w.1 w.2 ∧ reflect h k w = v ∧ wt w = wt v ∧
    (dst h k H K v ↔ revDst h k H K w) ∧ (revDst h k H K v ↔ dst h k H K w) := by
  rcases v with ⟨x,y⟩
  obtain ⟨p,q,he⟩ := first_exists hc
  change firstMeet h k x y p q at he
  obtain ⟨r,hx⟩ := he.1
  obtain ⟨s,hy⟩ := he.2.1
  subst x y
  simp only [binary,m,List.count_append] at hb
  have hp : m p=0 := Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_add_right _ _) hb.1.le)
  have hr : m r=0 := Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_add_left _ _) hb.1.le)
  have hq : m q=0 := Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_add_right _ _) hb.2.le)
  have hs : m s=0 := Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_add_left _ _) hb.2.le)
  have hh := first_swap hp hq hr hs he
  dsimp only
  rw [reflect_eq hp hq hr hs he]
  refine ⟨?_,⟨p,q,hh.1,hh.2.1,hh.2.2.1⟩,reflect_eq hp hq hs hr hh,?_,?_,?_⟩
  · simp [binary,m] at hp hq hr hs ⊢
    omega
  · simp [wt];omega
  · have hh' := he.2.2.1
    simp only [meet,dst,revDst,u,d,List.count_append] at hh' ⊢
    omega
  · have hh' := he.2.2.1
    simp only [meet,dst,revDst,u,d,List.count_append] at hh' ⊢
    omega

end Avoidance
