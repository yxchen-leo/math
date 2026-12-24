module

public import Math.Library.Combinatorics.BinaryCodes

@[expose] public section

/-!
# A finite covering criterion for maximal binary codes

Suppose every word of length at most n lies in Q C^{≤n} P, with fixed finite
boundary sets P,Q. The sets of distinct concatenations of exactly d factors
then have mass at least one for each d. Indeed a deficit would give a uniform
bound on the mass of C^{≤n} by chopping off d factors. This contradicts the
linear growth of the mass of the ball. No summability argument is needed.
-/

open Finset FiniteBinaryCode

namespace BinaryCover

def product (A B : Lang) : Lang := (A ×ˢ B).image fun p => p.1 ++ p.2

theorem mem_product {A B : Lang} {x : Word} :
    x ∈ product A B ↔ ∃ u ∈ A, ∃ v ∈ B, u ++ v = x := by
  simp [product]
  constructor
  · rintro ⟨a,b,⟨ha,hb⟩,e⟩
    exact ⟨a,ha,b,hb,e⟩
  · rintro ⟨a,ha,b,hb,e⟩
    exact ⟨a,b,⟨ha,hb⟩,e⟩

theorem wt_pos (x : Word) : 0 < wt x := by
  unfold wt
  positivity

theorem mass_nonneg (A : Lang) : 0 ≤ mass A :=
  sum_nonneg fun x _ => (wt_pos x).le

theorem mass_mono {A B : Lang} (h : A ⊆ B) : mass A ≤ mass B :=
  sum_le_sum_of_subset_of_nonneg h fun x _ _ => (wt_pos x).le

theorem mass_union (A B : Lang) : mass (A ∪ B) ≤ mass A + mass B := by
  have h : mass (A ∪ B) + mass (A ∩ B) = mass A + mass B :=
    sum_union_inter
  exact (le_add_of_nonneg_right (mass_nonneg _)).trans_eq h

theorem mass_product (A B : Lang) : mass (product A B) ≤ mass A * mass B := by
  unfold mass product
  refine (sum_image_le_of_nonneg (fun x _ => (wt_pos x).le)).trans_eq ?_
  rw [sum_product]
  simp only [wt, List.length_append, pow_add, ← mul_sum, ← sum_mul]

/-- All spellings with exactly d factors, repetitions counted just once. -/
def exactWords (C : Lang) (d : ℕ) := (blocks C d).image List.flatten

/-- Spellings with at most n factors. -/
def through (C : Lang) (n : ℕ) := (range (n+1)).biUnion (exactWords C)

theorem mem_blocks_iff (C : Lang) (d : ℕ) (u : List Word) :
    u ∈ blocks C d ↔ u.length = d ∧ ∀ x ∈ u, x ∈ C := by
  induction d generalizing u with
  | zero => cases u <;> simp [blocks]
  | succ d ih =>
    cases u with
    | nil => simp [blocks]
    | cons x u =>
      simp [blocks, ih, and_assoc, and_comm, and_left_comm]

theorem mem_exactWords (C : Lang) (d : ℕ) (x : Word) :
    x ∈ exactWords C d ↔ ∃ u : List Word, u.length = d ∧ (∀ w ∈ u, w ∈ C) ∧ u.flatten = x := by
  simp only [exactWords, mem_image, mem_blocks_iff, and_assoc]

theorem mem_through (C : Lang) (n : ℕ) (x : Word) :
    x ∈ through C n ↔ ∃ u : List Word, u.length ≤ n ∧ (∀ w ∈ u, w ∈ C) ∧ u.flatten = x := by
  simp only [through, mem_biUnion, mem_range, mem_exactWords, Nat.lt_succ_iff]
  constructor
  · rintro ⟨d, hd, u, rfl, hu, eq⟩
    exact ⟨u, hd, hu, eq⟩
  · rintro ⟨u, h, hu, eq⟩
    exact ⟨u.length, h, u, rfl, hu, eq⟩

theorem through_split (C : Lang) (d n : ℕ) :
    through C n ⊆ through C d ∪ product (exactWords C d) (through C n) := by
  intro x hx
  obtain ⟨u,h,hu,rfl⟩ := (mem_through ..).mp hx
  by_cases small : u.length ≤ d
  · exact mem_union.mpr (.inl ((mem_through ..).mpr ⟨u,small,hu,rfl⟩))
  refine mem_union.mpr (.inr (mem_product.mpr ⟨(u.take d).flatten, ?_, (u.drop d).flatten, ?_, ?_⟩))
  · refine (mem_exactWords ..).mpr ⟨u.take d, ?_, fun w hw => hu w (List.mem_of_mem_take hw), rfl⟩
    rw [List.length_take, min_eq_left (by omega)]
  · refine (mem_through ..).mpr ⟨u.drop d, ?_, fun w hw => hu w (List.mem_of_mem_drop hw), rfl⟩
    rw [List.length_drop]
    omega
  · rw [← List.flatten_append, List.take_append_drop]

theorem bounded_of_deficit (C : Lang) (d : ℕ) (h : mass (exactWords C d) < 1) (n : ℕ) :
    mass (through C n) ≤ mass (through C d) / (1 - mass (exactWords C d)) := by
  have g := (mass_mono (through_split C d n)).trans (mass_union _ _)
  have e := mass_product (exactWords C d) (through C n)
  rw [le_div_iff₀ (sub_pos.mpr h)]
  linarith

def Covers (C Q P : Lang) : Prop :=
  ∀ n, ball n ⊆ product Q (product (through C n) P)

theorem exact_mass_ge {C Q P : Lang} (h : Covers C Q P) (d : ℕ) :
    1 ≤ mass (exactWords C d) := by
  by_contra! hd
  let b := mass (through C d) / (1 - mass (exactWords C d))
  obtain ⟨n, hn⟩ := exists_nat_gt (mass Q * (b * mass P))
  have u := bounded_of_deficit C d hd n
  have g : mass (ball n) ≤ mass Q * (b * mass P) :=
    (mass_mono (h n)).trans ((mass_product _ _).trans
      (mul_le_mul_of_nonneg_left ((mass_product _ _).trans
        (mul_le_mul_of_nonneg_right u (mass_nonneg P))) (mass_nonneg Q)))
  rw [mass_ball] at g
  linarith

theorem exact_one (C : Lang) : exactWords C 1 = C := by
  ext x
  rw [mem_exactWords]
  constructor
  · rintro ⟨u,h,hu,rfl⟩
    obtain ⟨y,rfl⟩ := List.length_eq_one_iff.mp h
    simpa using hu y (by simp)
  · intro h
    exact ⟨[x],rfl,by simpa using h,by simp⟩

theorem mass_eq {C Q P : Lang} (h : Covers C Q P) (hm : mass C ≤ 1) : mass C = 1 :=
  le_antisymm hm (by simpa [exact_one] using exact_mass_ge h 1)

theorem equal_size {C Q P : Lang} (h : Covers C Q P) (hm : mass C = 1)
    (d : ℕ) (u v : List Word) (hu : u ∈ blocks C d) (hv : v ∈ blocks C d)
    (e : u.flatten = v.flatten) : u = v := by
  by_contra ne
  let A := blocks C d
  have sub : exactWords C d ⊆ (A.erase u).image List.flatten := by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    by_cases hit : t = u
    · subst t
      exact mem_image.mpr ⟨v,mem_erase.mpr ⟨Ne.symm ne,hv⟩,e.symm⟩
    · exact mem_image.mpr ⟨t,mem_erase.mpr ⟨hit,ht⟩,rfl⟩
  have le : 1 ≤ ∑ t ∈ A.erase u, wt t.flatten :=
    (exact_mass_ge h d).trans ((mass_mono sub).trans
      (sum_image_le_of_nonneg fun x _ => (wt_pos x).le))
  have s : (∑ t ∈ A.erase u, wt t.flatten) + wt u.flatten = 1 := by
    rw [sum_erase_add _ _ hu, mass_blocks, hm, one_pow]
  linarith [wt_pos u.flatten]

theorem empty_tail {C : Lang} (hc : [] ∉ C) (r : List Word)
    (hr : ∀ x ∈ r, x ∈ C) (e : r.flatten = []) : r = [] := by
  cases r with
  | nil => rfl
  | cons x r =>
    have hx : x = [] := (List.append_eq_nil_iff.mp e).1
    exact (hc (hx ▸ hr _ List.mem_cons_self)).elim

/-- The equal-block-count case suffices: concatenate the two lists in both orders. -/
theorem code {C Q P : Lang} (h : Covers C Q P) (he : [] ∉ C) (hm : mass C = 1) :
    IsCode C := by
  intro u v hu hv e
  have e' : u ++ v = v ++ u := by
    apply equal_size h hm (u.length + v.length)
    · rw [mem_blocks_iff]
      exact ⟨List.length_append, fun x hx => (List.mem_append.mp hx).elim (hu x) (hv x)⟩
    · rw [mem_blocks_iff]
      exact ⟨by rw [List.length_append, add_comm],fun x hx =>
        (List.mem_append.mp hx).elim (hv x) (hu x)⟩
    · rw [List.flatten_append, List.flatten_append, e]
  rcases List.append_eq_append_iff.mp e' with ⟨r,hr,_⟩ | ⟨r,hr,_⟩
  · have mem : ∀ x ∈ r, x ∈ C := fun x hx =>
      hv x (by rw [hr]; exact List.mem_append.mpr (.inr hx))
    have flat : r.flatten = [] := by
      rw [hr, List.flatten_append] at e
      exact List.append_cancel_left (show u.flatten ++ r.flatten = u.flatten ++ [] by simpa using e.symm)
    rw [hr, empty_tail he r mem flat, List.append_nil]
  · have mem : ∀ x ∈ r, x ∈ C := fun x hx =>
      hu x (by rw [hr]; exact List.mem_append.mpr (.inr hx))
    have flat : r.flatten = [] := by
      rw [hr, List.flatten_append] at e
      exact List.append_cancel_left (show v.flatten ++ r.flatten = v.flatten ++ [] by simpa using e)
    rw [hr, empty_tail he r mem flat, List.append_nil]

theorem maximal {C Q P : Lang} (h : Covers C Q P) (he : [] ∉ C) (hm : mass C ≤ 1) :
    IsMaximalCode C :=
  maximal_of_mass _ (code h he (mass_eq h hm)) (mass_eq h hm)

end BinaryCover
