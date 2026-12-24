module

public import Math.Library.Combinatorics.SparseTripleSystems
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# A quantitative deficit for (10,8)-free triple systems

For every n ≥ 7, any system E of distinct triples on n vertices in
which eight edges always span at least eleven vertices satisfies

  |E| + n √n / 16384 ≤ 3 n (n−1) / 16.

Theorems `second_order` and `second_order_real` give integral and real
forms. The threshold 7 cannot be reduced, as seven edges on six
points show. There is no claim about the optimal power or constant
in the deficit.

* The deletion lemma uses the projection idea of Delcourt and Postle,
  arXiv:2210.01105, Lemma 2.2. Here the original edges index the
  projected sets. The cut removes at most n−1 edges and at least
  four vertices.
* The base weight comes from the pair method of Liu and Wang,
  arXiv:2612.20709, §2, for the question of Pikhurko and Sun,
  arXiv:2506.01739. We use its finite lemmas in the companion file.
* The deficit argument counts diamonds by missing pairs. A diamond
  with a covered tip pair determines two missing pairs at a center x.
  For each x there are at most min(3n/2, binom(d(x),2)) such diamonds,
  where d(x) counts missing pairs at x. Summing yields Core.holes_bound.
* The second potential clips the base weight at nine. Restoring a
  block of four triples on six vertices increases the two totals by
  at least 129 and 84. This controls the missing pairs of the core
  even when they are covered in the original system.
-/

@[expose] public section

open Finset

namespace EightTriples

variable {X : Type*} [DecidableEq X]
variable {E F G H A B C Q R : Finset (Finset X)} {U V W p q e f g : Finset X}
variable {x y : X} {i j k : ℕ}

lemma weight_outside (u : verts E ⊆ U) (t : p.card = 2) (h : p ∉ pairs U) :
    weight E p = 0 := by
  have hp : ¬ p ⊆ U := fun l => h (in_pairs.mpr ⟨l,t⟩)
  have no (i j : ℕ) : ¬ Seen E i j p := by
    rintro ⟨J,s,_,_,m⟩
    exact hp (m.trans ((verts_sub s).trans u))
  have out : p ∉ shadow E := fun b => hp ((in_pairs.mp (shadow_sub b)).1.trans u)
  exact weight_zero (not_or.mpr ⟨no 4 6,no 6 7⟩) out (no 2 4) (no 3 5)

/-- Restrict the total weight to pairs in any set carrying the edges. -/
lemma supported [Fintype X] (u : verts E ⊆ U) :
    total E = ∑ p ∈ pairs U, weight E p := by
  symm
  refine sum_subset (fun p b => in_pairs.mpr ⟨subset_univ _,(in_pairs.mp b).2⟩) ?_
  intro p t h
  exact weight_outside u (in_pairs.mp t).2 h

/-- A finite family has a largest subfamily satisfying a given
predicate whenever it has one satisfying subfamily. -/
lemma largest {α : Type*} [DecidableEq α] {B : Finset α}
    (P : Finset α → Prop) (ex : ∃ R ⊆ B, P R) :
    ∃ R ⊆ B, P R ∧ ∀ F ⊆ B, P F → F.card ≤ R.card := by
  classical
  obtain ⟨R,s,b⟩ := ex
  obtain ⟨M,h,t⟩ := exists_max_image (B.powerset.filter P) card
    ⟨R,mem_filter.mpr ⟨mem_powerset.mpr s,b⟩⟩
  exact ⟨M,mem_powerset.mp (mem_filter.mp h).1,(mem_filter.mp h).2,
    fun F v w => t F (mem_filter.mpr ⟨mem_powerset.mpr v,w⟩)⟩

/-- Each edge projects to at most two vertices off U. Suppose that
every nonempty set of fewer than k edges has more projected vertices
than edges, and k edges have at least k+2 projected vertices.
Then the total number of edges is at most the number of vertices off U.
Edges are kept as indices, so no projected multiplicity is lost. -/
lemma projected (v : verts B ⊆ V) (pos : 0 < k)
    (sz : ∀ e ∈ B, (e \ U).card ≤ 2)
    (lo : ∀ R ⊆ B, 0 < R.card → R.card < k → R.card < (verts R \ U).card)
    (hi : ∀ R ⊆ B, R.card = k → k + 1 < (verts R \ U).card) :
    B.card ≤ (V \ U).card := by
  classical
  suffices w : B.card ≤ (verts B \ U).card by
    exact w.trans (card_le_card (sdiff_subset_sdiff v (Subset.refl U)))
  clear v
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    rcases B.eq_empty_or_nonempty with rfl|⟨e,m⟩
    · simp
    let P (R : Finset (Finset X)) :=
      0 < R.card ∧ R.card ≤ k ∧ (verts R \ U).card ≤ R.card + 1
    have ex : ∃ R ⊆ B, P R := by
      refine ⟨{e},singleton_subset_iff.mpr m,?_⟩
      unfold P
      rw [card_singleton,verts_one]
      exact ⟨by decide,pos,sz e m⟩
    obtain ⟨R,s,⟨r,n,w⟩,best⟩ := largest P ex
    have lt : R.card < k := by
      by_contra! h
      have := hi R s (by omega)
      omega
    have big := lo R s r lt
    have split : Disjoint (verts R \ U) (verts (B \ R) \ U) := by
      refine disjoint_left.mpr ?_
      intro x hx bx
      obtain ⟨cx,dx⟩ := mem_sdiff.mp bx
      obtain ⟨f,af,bf⟩ := mem_biUnion.mp cx
      obtain ⟨fb,fr⟩ := mem_sdiff.mp af
      have g := share hx (show x ∈ f \ U from mem_sdiff.mpr ⟨bf,dx⟩)
      have b := sz f fb
      have t := best (insert f R) (insert_subset fb s)
      have h : P (insert f R) := by
        unfold P
        rw [card_insert_of_notMem fr,← singleton_union, union_comm,verts_union,
          verts_one,union_sdiff_distrib]
        omega
      have := t h
      rw [card_insert_of_notMem fr] at this
      omega
    have c := card_sdiff_add_card_eq_card s
    have down := ih (B \ R) ⟨sdiff_subset,fun t => by have := card_le_card t; omega⟩
      (fun f m => sz f (mem_sdiff.mp m).1)
      (fun F t => lo F (off t)) (fun F t => hi F (off t))
    have all := union_sdiff_of_subset s
    have add := card_union_of_disjoint split
    rw [← union_sdiff_distrib,← verts_union,all] at add
    omega

/-- A dense subfamily with fewer than eight edges. -/
def SmallDense (Q : Finset (Finset X)) : Prop :=
  1 ≤ Q.card ∧ Q.card ≤ 7 ∧ (verts Q).card ≤ Q.card + 1

lemma Free.tight (a : Free E) (s : Q ⊆ E) (d : SmallDense Q) :
    4 ≤ (verts Q).card := by
  have n : 2 ≤ Q.card := by
    obtain ⟨l,_,r⟩ := d
    by_contra! c
    obtain ⟨e,rfl⟩ := card_eq_one.mp (show Q.card = 1 by omega)
    rw [verts_one,card_singleton] at r
    have := a.size _ (s (mem_singleton_self e))
    omega
  obtain ⟨F,t,h⟩ := pick n
  exact (a.pair (t.trans s) h).trans (card_le_card (verts_sub t))

lemma Free.or_sparse (a : Free E) :
    Sparse E ∨ ∃ Q ⊆ E, SmallDense Q ∧ ∀ R ⊆ E, SmallDense R → R.card ≤ Q.card := by
  by_cases h : ∃ Q ⊆ E, SmallDense Q
  · exact Or.inr (largest _ h)
  have b (R) (t : R ⊆ E) (l : 1 ≤ R.card) (r : R.card ≤ 7) :
      R.card + 2 ≤ (verts R).card := by
    by_contra! c
    exact h ⟨R,t,l,r,by omega⟩
  refine Or.inl ⟨⟨a,fun R t l r _ => b R t l r⟩,?_⟩
  intro R t e
  have := b R t (by omega) (by omega)
  omega

/-- Extending a largest dense family by at most 8-j edges
requires more than one new vertex per added edge on average. -/
lemma Free.expand (a : Free E) (s : Q ⊆ E)
    (best : ∀ T ⊆ E, SmallDense T → T.card ≤ Q.card) (h : R ⊆ E \ Q)
    (p : 0 < R.card) (n : Q.card + R.card ≤ 8) :
    Q.card + R.card + 2 ≤ (verts Q).card + (verts R \ verts Q).card := by
  by_cases eq : Q.card + R.card = 8
  · have := a.ext s (off h) (fresh h) eq
    omega
  rw [← outside,← verts_union]
  have f := card_union_of_disjoint (fresh h)
  by_contra! small
  have := best (Q ∪ R) (union_subset s (off h)) ⟨by omega,by omega,by omega⟩
  omega

lemma Free.touch_count (a : Free E) (s : Q ⊆ E) (d : SmallDense Q)
    (best : ∀ T ⊆ E, SmallDense T → T.card ≤ Q.card)
    (v : verts E ⊆ V) (t : B ⊆ E \ Q)
    (hit : ∀ e ∈ B, (e \ verts Q).card ≤ 2) :
    B.card ≤ (V \ verts Q).card := by
  have z := d.2.1
  have u := d.2.2
  refine projected (k:=8 - Q.card) ((verts_sub (off t)).trans v) (by omega) hit ?_ ?_
  · intro R r h k
    have := a.expand s best (r.trans t) h (by omega)
    omega
  · intro R r h
    have := a.ext s (off (r.trans t)) (fresh (r.trans t)) (by omega)
    omega

/-- In a nonsparse system on at least eight points we can discard
at least four vertices at a cost of at most n-1 edges. -/
theorem Free.cut (a : Free E) (v : verts E ⊆ V) (n : 8 ≤ V.card) :
    Sparse E ∨ ∃ F ⊆ E, ∃ W ⊆ V, verts F ⊆ W ∧ W.card + 4 ≤ V.card ∧
      E.card + 1 ≤ F.card + V.card := by
  classical
  rcases a.or_sparse with b | ⟨Q,s,d,best⟩
  · exact Or.inl b
  right
  let P (e : Finset X) := (e \ verts Q).card ≤ 2
  let B := (E \ Q).filter P
  let F := (E \ Q).filter fun e => ¬ P e
  have t : B ⊆ E \ Q := filter_subset P _
  have f : F ⊆ E := off (filter_subset _ _)
  have hit : ∀ e ∈ B, P e := fun _ h => (mem_filter.mp h).2
  have h := a.touch_count s d best v t hit
  have cut := card_sdiff_add_card_eq_card ((verts_sub s).trans v)
  have out := card_sdiff_add_card_eq_card s
  have part : B.card + F.card = (E \ Q).card :=
    card_filter_add_card_filter_not (s := E \ Q) P
  have thick := a.tight s d
  refine ⟨F,f,V \ verts Q,sdiff_subset,?_,by omega,?_⟩
  · intro x m
    obtain ⟨e,he,hx⟩ := mem_biUnion.mp m
    have big : ¬ (e \ verts Q).card ≤ 2 := (mem_filter.mp he).2
    have := a.size e (f he)
    have eq : e \ verts Q = e := eq_of_subset_of_card_le sdiff_subset (by omega)
    exact mem_sdiff.mpr ⟨v (edge (f he) hx),
      (mem_sdiff.mp (show x ∈ e \ verts Q by rwa [eq])).2⟩
  · have q := d.2.1
    rcases B.eq_empty_or_nonempty with z | ⟨e,m⟩
    · rw [z,card_empty] at part
      omega
    have w := a.expand s best (singleton_subset_iff.mpr (t m)) (by simp)
      (by rw [card_singleton]; omega)
    rw [card_singleton,verts_one] at w
    have y : (e \ verts Q).card ≤ 2 := hit e m
    omega

/-- Count by assigning each object a private witness. -/
lemma private_witness {α β : Type*} {S : Finset α} {T : Finset β}
    (R : α → β → Prop) (has : ∀ a ∈ S, ∃ b ∈ T, R a b)
    (uniq : ∀ a ∈ S, ∀ c ∈ S, ∀ b ∈ T, R a b → R c b → a = c) :
    S.card ≤ T.card := by
  classical
  let f (a : S) : T :=
    ⟨(has _ a.property).choose,(has _ a.property).choose_spec.1⟩
  have spec (a : S) : R a.val (f a).val := (has _ a.property).choose_spec.2
  apply card_le_card_of_injective (f:=f)
  intro a c h
  apply Subtype.ext
  exact uniq _ a.property _ c.property _ (f c).property (by rw [← h]; exact spec a) (spec c)

/-- A book over a set p consists of the edges that contain p. -/
def book (E : Finset (Finset X)) (p : Finset X) := E.filter fun e => p ⊆ e

lemma book_at : e ∈ book E p ↔ e ∈ E ∧ p ⊆ e := mem_filter

lemma book_sub : book E p ⊆ E := filter_subset _ _

/-- No point pair has degree four in the core. -/
lemma Core.codeg (a : Core E) (n : p.card = 2) : (book E p).card ≤ 3 := by
  by_contra! b
  obtain ⟨R,t,h⟩ := pick (show 4 ≤ (book E p).card by omega)
  have v := a.four R (t.trans book_sub) h
  have sub : verts R ⊆ p ∪ R.biUnion (fun e => e \ p) := by
    intro x m
    obtain ⟨e,u,w⟩ := mem_biUnion.mp m
    by_cases z : x ∈ p
    · exact mem_union.mpr (Or.inl z)
    exact mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨e,u,mem_sdiff.mpr ⟨w,z⟩⟩))
  have l := (card_le_card sub).trans (card_union_le _ _)
  have r : (R.biUnion (fun e => e \ p)).card ≤ R.card * 1 := by
    refine card_biUnion_le.trans (tally R (fun e => (e \ p).card) 1 ?_)
    intro e m
    have c := book_at.mp (t m)
    have := a.size _ c.1
    have := card_sdiff_add_card_eq_card c.2
    omega
  omega

def starAt (E : Finset (Finset X)) (x : X) := E.filter fun e => x ∈ e

lemma in_star : e ∈ starAt E x ↔ e ∈ E ∧ x ∈ e := mem_filter

lemma Core.deg (a : Core E) (v : verts E ⊆ V) (x : X) :
    2 * (starAt E x).card ≤ 3 * V.card := by
  have b := cross_count (V.erase x) (starAt E x)
  have s := tally (V.erase x) (fun y => ((starAt E x).filter fun e => y ∈ e).card) 3
  have l : (∑ y ∈ V.erase x, ((starAt E x).filter fun e => y ∈ e).card)
      ≤ (V.erase x).card * 3 := by
    apply s
    intro y hy
    have n : ({x,y} : Finset X).card = 2 := card_pair_eq_two_iff.mpr (mem_erase.mp hy).1.symm
    apply le_trans _ (a.codeg n)
    apply card_le_card
    intro e m
    obtain ⟨m,ey⟩ := mem_filter.mp m
    obtain ⟨t,ex⟩ := in_star.mp m
    exact book_at.mpr ⟨t,insert_subset ex (singleton_subset_iff.mpr ey)⟩
  have eq (e) (h : e ∈ starAt E x) : (e ∩ V.erase x).card = 2 := by
    obtain ⟨q,m⟩ := in_star.mp h
    have u := (edge q).trans v
    have k : e ∩ V.erase x = e.erase x := by
      ext y
      simp only [mem_inter,mem_erase]
      exact ⟨fun r => ⟨r.2.1,r.1⟩,fun r => ⟨r.2,r.1,u r.2⟩⟩
    rw [k,card_erase_of_mem m,a.size _ q]
  rw [b,sum_congr rfl eq,sum_const,Nat.nsmul_eq_mul] at l
  have := card_erase_le (s:=V) (a:=x)
  omega

/-- Each point-pair incidence is counted at exactly one edge and
exactly one book. -/
lemma Free.book_sum (a : Free E) :
    ∑ p ∈ shadow E, (book E p).card = 3 * E.card := by
  have eq (e : Finset X) (m : e ∈ E) :
      ((shadow E).filter fun p => p ⊆ e).card = 3 := by
    have w : (shadow E).filter (fun p => p ⊆ e) = pairs e := by
      ext p
      rw [mem_filter,in_pairs]
      exact ⟨fun h => ⟨h.2,only_shadow E p h.1⟩,
        fun h => ⟨in_shadow.mpr ⟨⟨e,m,h.1⟩,h.2⟩,h.1⟩⟩
    rw [w,pairs_size,a.size _ m]
    decide
  unfold book
  calc
    _ = ∑ p ∈ shadow E, ∑ e ∈ E, if p ⊆ e then 1 else 0 :=
      sum_congr rfl fun p _ => filter_count E (fun e => p ⊆ e)
    _ = ∑ e ∈ E, ∑ p ∈ shadow E, if p ⊆ e then 1 else 0 := sum_comm
    _ = ∑ e ∈ E, 3 := sum_congr rfl fun e m =>
      (filter_count (shadow E) (fun p => p ⊆ e)).symm.trans (eq e m)
    _ = _ := by rw [sum_const,Nat.nsmul_eq_mul,Nat.mul_comm]

/-- Choose two pages in one book. -/
def doubles (E : Finset (Finset X)) (p : Finset X) := (book E p).powersetCard 2

/-- All two-edge diamonds, indexed by their edge sets. -/
def diamonds (E : Finset (Finset X)) := (shadow E).biUnion (doubles E)

lemma Free.diamond_of (a : Free E) (m : A ∈ diamonds E) : A ⊆ E ∧ Diamond A := by
  obtain ⟨p,h,t⟩ := mem_biUnion.mp m
  obtain ⟨s,n⟩ := mem_powersetCard.mp t
  refine ⟨s.trans book_sub,?_⟩
  obtain ⟨e,f,ne,rfl⟩ := card_eq_two.mp n
  have u := book_at.mp (s (show e ∈ ({e,f} : Finset (Finset X)) by simp))
  have v := book_at.mp (s (show f ∈ ({e,f} : Finset (Finset X)) by simp))
  exact a.two u.1 v.1 ne u.2 v.2 (only_shadow _ _ h)

lemma Free.distinct_books (a : Free E) (m : p ∈ shadow E) (l : q ∈ shadow E)
    (u : A ∈ doubles E p) (v : A ∈ doubles E q) : p = q := by
  obtain ⟨s,n⟩ := mem_powersetCard.mp u
  have t := (mem_powersetCard.mp v).1
  have c := only_shadow E p m
  have b := only_shadow E q l
  by_contra ne
  have g : 3 ≤ (p ∪ q).card := by
    have h : p ⊂ p ∪ q := ⟨subset_union_left,fun r =>
      ne (eq_of_subset_of_card_le (subset_union_right.trans r) (by omega)).symm⟩
    have := card_lt_card h
    omega
  have all (f : Finset X) (r : f ∈ A) : p ∪ q = f := by
    have i := book_at.mp (s r)
    refine eq_of_subset_of_card_le (union_subset i.2 (book_at.mp (t r)).2) ?_
    rw [a.size _ i.1]
    exact g
  obtain ⟨e,f,d,rfl⟩ := card_eq_two.mp n
  exact d ((all e (by simp)).symm.trans (all f (by simp)))

lemma Core.diamond_count (a : Core E) :
    3 * E.card ≤ (shadow E).card + (diamonds E).card := by
  have dis : (shadow E : Set (Finset X)).PairwiseDisjoint (doubles E) := by
    intro p m q h ne
    exact disjoint_left.mpr fun _ u v => ne (a.toFree.distinct_books m h u v)
  unfold diamonds
  rw [card_biUnion dis,← a.toFree.book_sum]
  have r (p) (m : p ∈ shadow E) : (book E p).card ≤ 1 + (doubles E p).card := by
    unfold doubles
    rw [card_powersetCard]
    have n := a.codeg (only_shadow E p m)
    have l : (book E p).card = 0 ∨ (book E p).card = 1 ∨ (book E p).card = 2 ∨
        (book E p).card = 3 := by omega
    rcases l with h|h|h|h <;> rw [h] <;> decide
  have b := sum_le_sum r
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at b
  exact b

/-- Two distinct diamonds with two common vertices must share an
edge. Consequently their union is a triple on five vertices. -/
lemma Core.meet_diamonds (a : Core E) (s : A ⊆ E) (d : Diamond A)
    (t : B ⊆ E) (g : Diamond B) (ne : A ≠ B)
    (u : p ∈ pairs (verts A)) (v : p ∈ pairs (verts B)) :
    Triple (A ∪ B) ∧ (verts A ∩ verts B).card = 3 := by
  have h : ¬ Disjoint A B := fun l => disjoint_left.mp (Diamond.avoid a s d t g l) u v
  obtain ⟨e,m,n⟩ := not_disjoint_iff.mp h
  have high := share m n
  have da := d.n
  have db := g.n
  have low : A ⊂ A ∪ B := by
    refine ⟨subset_union_left,fun w => ne ?_⟩
    exact (eq_of_subset_of_card_le (subset_union_right.trans w) (by omega)).symm
  have := card_lt_card low
  exact united a.toSparse d g (union_subset s t) (by omega)

/-- Even if two diamonds share an edge, their uncovered tip pairs
are different. -/
lemma Core.tip_unique (a : Core E) (m : A ∈ diamonds E) (n : B ∈ diamonds E)
    (u : p ∈ pairs (verts A)) (v : p ∈ pairs (verts B))
    (gapA : p ∉ shadow A) : A = B := by
  obtain ⟨s,d⟩ := a.toFree.diamond_of m
  obtain ⟨t,g⟩ := a.toFree.diamond_of n
  by_contra h
  obtain ⟨w,small⟩ := a.meet_diamonds s d t g h u v
  have r := card_union_add_card_inter A B
  rw [d.n,g.n,w.n] at r
  obtain ⟨e,k⟩ := card_pos.mp (show 0 < (A ∩ B).card by omega)
  obtain ⟨b,c⟩ := mem_inter.mp k
  have eq := eq_of_subset_of_card_le (subset_inter (edge b) (edge c))
    (by rw [small,a.size _ (s b)])
  apply gapA
  refine in_shadow.mpr ⟨⟨e,b,?_⟩,(in_pairs.mp u).2⟩
  rw [eq]
  exact subset_inter (in_pairs.mp u).1 (in_pairs.mp v).1

/-- x is the vertex outside a diamond on an edge that joins its tips. -/
def Centered (E : Finset (Finset X)) (x : X) (A : Finset (Finset X)) : Prop :=
  ∃ e p, Arm E A e p ∧ x ∈ e ∧ x ∉ verts A

/-- At a fixed center x the diamond supports cannot share a pair.
Otherwise the common edge gives a three-edge set on five vertices,
and the joining edge through x extends it to four edges on six. -/
lemma Core.center_unique (a : Core E) (l : Centered E x A) (r : Centered E x B)
    (u : p ∈ pairs (verts A)) (v : p ∈ pairs (verts B)) : A = B := by
  obtain ⟨e,q,c,y,h⟩ := l
  obtain ⟨f,t,b,_,k⟩ := r
  by_contra ne
  have z := (a.meet_diamonds c.sub c.d b.sub b.d ne u v).1
  have no : e ∉ A ∪ B := by
    intro m
    rcases mem_union.mp m with w|w
    · exact h (edge w y)
    · exact k (edge w y)
  have count : (insert e (A ∪ B)).card = 4 := by
    rw [card_insert_of_notMem no,z.n]
  have i := a.four _ (insert_subset c.mem (union_subset c.sub b.sub)) count
  rw [← singleton_union,verts_union,verts_one] at i
  have j := glue_card (in_pairs.mp c.point).1
    (c.touch.trans (verts_sub (subset_union_left : A ⊆ A ∪ B)))
  rw [(in_pairs.mp c.point).2,a.size _ c.mem,z.v] at j
  omega

/-- Missing pairs within an ambient vertex set. -/
def holes (E : Finset (Finset X)) (V : Finset X) := pairs V \ shadow E

/-- Neighbors of x in the graph of missing pairs. -/
def misses (E : Finset (Finset X)) (V : Finset X) (x : X) :=
  V.filter fun y => ({x,y} : Finset X) ∈ holes E V

lemma miss_count (E : Finset (Finset X)) (V : Finset X) :
    (∑ x ∈ V, (misses E V x).card) ≤ 2 * (holes E V).card := by
  have cost (x : X) (_ : x ∈ V) : (misses E V x).card ≤ (starAt (holes E V) x).card := by
    refine card_le_card_of_injOn (fun y => ({x,y} : Finset X)) ?_ ?_
    · intro y m
      exact in_star.mpr ⟨(mem_filter.mp m).2,by simp⟩
    · intro y u z v eq
      have p := (mem_sdiff.mp (mem_filter.mp u).2).1
      have n := card_pair_eq_two_iff.mp (in_pairs.mp p).2
      change ({x,y} : Finset X) = {x,z} at eq
      have h : y ∈ ({x,z} : Finset X) := by rw [← eq]; simp
      simpa [n.symm] using h
  have w := sum_le_sum cost
  unfold starAt at w
  rw [cross_count] at w
  have z : (∑ p ∈ holes E V, (p ∩ V).card) ≤ (holes E V).card * 2 := by
    apply tally
    intro p m
    exact (card_le_card inter_subset_left).trans (in_pairs.mp (mem_sdiff.mp m).1).2.le
  rw [Nat.mul_comm 2]
  exact w.trans z

lemma Arm.off_center (c : Arm E A e p) (a : Free E) (m : x ∈ e)
    (h : x ∉ verts A) : e.erase x = p := by
  have sub : p ⊆ e.erase x := by
    intro y v
    exact mem_erase.mpr ⟨fun w => h (w ▸ c.touch v),(in_pairs.mp c.point).1 v⟩
  exact (eq_of_subset_of_card_le sub
    (by rw [card_erase_of_mem m,a.size _ c.mem,(in_pairs.mp c.point).2])).symm

lemma Arm.missing_pair (c : Arm E A e p) (a : Core E) (v : verts E ⊆ V)
    (m : x ∈ e) (h : x ∉ verts A) :
    (verts A \ p) ∈ pairs (misses E V x) ∧ (verts A \ p) ∈ pairs (verts A) := by
  have k := card_sdiff_add_card_eq_card c.touch
  rw [(in_pairs.mp c.point).2,c.d.v] at k
  refine ⟨in_pairs.mpr ⟨?_,by omega⟩,in_pairs.mpr ⟨sdiff_subset,by omega⟩⟩
  intro y b
  obtain ⟨u,t⟩ := mem_sdiff.mp b
  have neq : x ≠ y := fun i => h (i.symm ▸ u)
  have ny : y ∉ e := fun i => t (by rw [← c.off_center a.toFree m h]; exact mem_erase.mpr ⟨neq.symm,i⟩)
  have xv := edge (mem_insert_self e A) m
  have yv := verts_sub (subset_insert e A) u
  have l := (verts_sub c.whole).trans v
  have num : ({x,y} : Finset X).card = 2 := card_pair_eq_two_iff.mpr neq
  refine mem_filter.mpr ⟨l yv,mem_sdiff.mpr
    ⟨in_pairs.mpr ⟨insert_subset (l xv) (singleton_subset_iff.mpr (l yv)),num⟩,
    c.gap_uncovered a ?_⟩⟩
  refine mem_sdiff.mpr ⟨in_pairs.mpr
    ⟨insert_subset xv (singleton_subset_iff.mpr yv),num⟩,?_⟩
  intro z
  obtain ⟨⟨f,r,w⟩,_⟩ := in_shadow.mp z
  rcases mem_insert.mp r with rfl|r
  · exact ny (w (by simp))
  · exact h (edge r (w (by simp)))

/-- Count any subfamily of diamonds completed at the same center.
The first injection uses a joining edge. The second uses a pair
of neighbors in the graph of missing pairs. -/
lemma Core.center_estimates (a : Core E) (v : verts E ⊆ V)
    {T : Finset (Finset (Finset X))} (u : ∀ A ∈ T, Centered E x A) :
    2 * T.card ≤ 3 * V.card ∧ T.card ≤ (misses E V x).card.choose 2 := by
  constructor
  · have b : T.card ≤ (starAt E x).card := by
      refine private_witness (fun A e => e.erase x ∈ pairs (verts A)) ?_ ?_
      · intro A m
        obtain ⟨e,p,c,h,k⟩ := u A m
        exact ⟨e,in_star.mpr ⟨c.mem,h⟩,by rw [c.off_center a.toFree h k]; exact c.inner⟩
      · intro A m B n e _ i j
        exact a.center_unique (u A m) (u B n) i j
    exact (Nat.mul_le_mul_left 2 b).trans (a.deg v x)
  · rw [← pairs_size]
    refine private_witness (fun A p => p ∈ pairs (verts A)) ?_ ?_
    · intro A m
      obtain ⟨e,p,c,h,k⟩ := u A m
      exact ⟨_,c.missing_pair a v h k⟩
    · intro A m B n p _ i j
      exact a.center_unique (u A m) (u B n) i j

lemma Core.center_bound (a : Core E) (v : verts E ⊆ V)
    {T : Finset (Finset (Finset X))} (u : ∀ A ∈ T, Centered E x A)
    (r : 3 * V.card ≤ k * k) :
    2 * T.card ≤ k * (misses E V x).card := by
  obtain ⟨b,c⟩ := a.center_estimates v u
  let d := (misses E V x).card
  by_cases z : k ≤ d
  · exact b.trans (r.trans (Nat.mul_le_mul_left k z))
  rw [Nat.choose_two_right] at c
  have t := Nat.mul_le_mul_left d (show d - 1 ≤ k by omega)
  rw [Nat.mul_comm d k] at t
  change 2 * T.card ≤ k * d
  change T.card ≤ d * (d - 1) / 2 at c
  omega

/-- Each diamond has a private tip pair. A covered tip yields a
center in the ambient vertex set. -/
lemma Core.tip_or_center (a : Core E) (v : verts E ⊆ V)
    (m : A ∈ diamonds E) :
    (∃ p ∈ holes E V, p ∈ pairs (verts A) ∧ p ∉ shadow A) ∨
    ∃ x ∈ V, Centered E x A := by
  obtain ⟨s,d⟩ := a.toFree.diamond_of m
  have h := card_sdiff_add_card_eq_card (shadow_sub : shadow A ⊆ pairs (verts A))
  rw [d.cost,d.shadow_size (a.toFree.sub s)] at h
  obtain ⟨p,u⟩ := card_pos.mp (show 0 < (pairs (verts A) \ shadow A).card by omega)
  obtain ⟨t,i⟩ := mem_sdiff.mp u
  obtain ⟨w,n⟩ := in_pairs.mp t
  by_cases b : p ∈ shadow E
  swap
  · exact Or.inl ⟨p,mem_sdiff.mpr ⟨in_pairs.mpr
      ⟨w.trans ((verts_sub s).trans v),n⟩,b⟩,t,i⟩
  obtain ⟨⟨e,y,j⟩,_⟩ := in_shadow.mp b
  have l : e ∉ A := fun g => i (in_shadow.mpr ⟨⟨e,g,j⟩,n⟩)
  have c : Arm E A e p := ⟨d,s,mem_sdiff.mpr ⟨y,l⟩,in_pairs.mpr ⟨j,n⟩,w⟩
  have num := (c.triple a.toSparse).v
  rw [← singleton_union,verts_union,verts_one,union_comm,outside,d.v] at num
  obtain ⟨x,q⟩ := card_pos.mp (show 0 < (e \ verts A).card by omega)
  obtain ⟨g,o⟩ := mem_sdiff.mp q
  exact Or.inr ⟨x,v (edge y g),e,p,c,g,o⟩

/-- If k² ≥ 3n, every core has at most k excess incidences per hole,
beyond the allowance of one incidence per pair. -/
theorem Core.holes_bound (a : Core E) (v : verts E ⊆ V) (r : 3 * V.card ≤ k * k) :
    3 * E.card ≤ (pairs V).card + k * (holes E V).card := by
  classical
  let T := (diamonds E).filter fun A => ∃ p ∈ holes E V, p ∈ pairs (verts A) ∧ p ∉ shadow A
  let G := fun x => (diamonds E).filter fun A => Centered E x A
  have few : T.card ≤ (holes E V).card := by
    refine private_witness (fun A p => p ∈ pairs (verts A) ∧ p ∉ shadow A)
      (fun _ m => (mem_filter.mp m).2) ?_
    intro A m B n p _ b c
    exact a.tip_unique (mem_filter.mp m).1 (mem_filter.mp n).1 b.1 c.1 b.2
  have sub : diamonds E ⊆ T ∪ V.biUnion G := by
    intro A m
    rcases a.tip_or_center v m with h|⟨x,b,l⟩
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨m,h⟩))
    · exact mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨x,b,mem_filter.mpr ⟨m,l⟩⟩))
  have lg (x) (_ : x ∈ V) : 2 * (G x).card ≤ k * (misses E V x).card :=
    a.center_bound v (fun _ m => (mem_filter.mp m).2) r
  have y := sum_le_sum lg
  rw [← mul_sum,← mul_sum] at y
  have l := y.trans (Nat.mul_le_mul_left k (miss_count E V))
  rw [← Nat.mul_assoc,Nat.mul_comm k 2, Nat.mul_assoc] at l
  have b : (V.biUnion G).card ≤ ∑ x ∈ V, (G x).card := card_biUnion_le
  have right := (card_le_card sub).trans (card_union_le _ _)
  have ss : shadow E ⊆ pairs V :=
    fun p m => in_pairs.mpr ⟨(in_pairs.mp (shadow_sub m)).1.trans v,only_shadow _ p m⟩
  have c : (holes E V).card + (shadow E).card = (pairs V).card :=
    card_sdiff_add_card_eq_card ss
  have z := a.diamond_count
  omega

/-- The auxiliary weight clips each pair at nine. In a core it
charges every missing pair exactly as much as the original weight. -/
noncomputable def capped (E : Finset (Finset X)) (p : Finset X) := min 9 (weight E p)

noncomputable def clipped [Fintype X] (E : Finset (Finset X)) :=
  ∑ p ∈ pairs (univ : Finset X), capped E p

lemma clipped_bound [Fintype X] (v : verts E ⊆ V) : clipped E ≤ 9 * (pairs V).card := by
  have ss : pairs V ⊆ pairs (univ : Finset X) :=
    fun p s => in_pairs.mpr ⟨subset_univ _,(in_pairs.mp s).2⟩
  have m := tally (pairs V) (capped E) 9 (fun _ _ => min_le_left _ _)
  rw [Nat.mul_comm 9]
  suffices eq : (∑ p ∈ pairs V, capped E p) = clipped E by rwa [← eq]
  exact sum_subset ss (fun p t h => by simp [capped,weight_outside v (in_pairs.mp t).2 h])

lemma Core.clipped_lower [Fintype X] (a : Core E) :
    32 * E.card ≤ clipped E + 3 * (shadow E).card := by
  let P := pairs (univ : Finset X)
  have s : shadow E ⊆ P :=
    fun p m => in_pairs.mpr ⟨subset_univ _,only_shadow _ p m⟩
  have e (p) (m : p ∈ P \ shadow E) : weight E p = capped E p := by
    have h : ¬(Strong E p ∨ p ∈ shadow E) := not_or.mpr ⟨a.ordinary p,(mem_sdiff.mp m).2⟩
    unfold capped weight
    rw [ite_eq_right h]
    split_ifs <;> omega
  have l (p) (_ : p ∈ shadow E) : weight E p ≤ capped E p + 3 := by
    have := weight_le E p
    unfold capped
    omega
  have b := pay_core a
  unfold Paid total at b
  have g := sum_le_sum l
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul] at g
  change 32 * E.card ≤ ∑ p ∈ P, weight E p at b
  change 32 * E.card ≤ (∑ p ∈ P, capped E p) + 3 * (shadow E).card
  rw [← sum_sdiff s] at b ⊢
  rw [sum_congr rfl e] at b
  change 32 * E.card ≤ (∑ p ∈ P \ shadow E, capped E p) + ∑ p ∈ shadow E, weight E p at b
  omega

/-- Restoring a four-edge block raises the full potential by at
least 129, and the potential clipped at 9 by at least 84. -/
lemma Four.gains [Fintype X] (h : Four E Q) (a : Sparse E) :
    total (E \ Q) + 129 ≤ total E ∧ clipped (E \ Q) + 84 ≤ clipped E := by
  let U := pairs (verts Q)
  let P := pairs (univ : Finset X)
  have s : U ⊆ P :=
    fun p m => in_pairs.mpr ⟨subset_univ _,(in_pairs.mp m).2⟩
  have old : (∑ p ∈ U, weight (E \ Q) p) ≤ 51 := h.old a
  have w (p) (m : p ∈ U) : weight E p = 12 :=
    weight_full (Or.inl (Or.inl ⟨Q,h.sub,h.n,h.v.le,(in_pairs.mp m).1⟩))
  have c (p) (m : p ∈ U) : capped E p = 9 := by simp [capped,w p m]
  have su : U.card = 15 := by unfold U; rw [pairs_size,h.v]; decide
  have f (p) (_ : p ∈ P \ U) : weight (E \ Q) p ≤ weight E p := weight_mono sdiff_subset p
  have g (p) (m : p ∈ P \ U) : capped (E \ Q) p ≤ capped E p := min_le_min le_rfl (f p m)
  constructor
  · have b := sum_le_sum f
    change (∑ p ∈ P, weight (E \ Q) p) + 129 ≤ ∑ p ∈ P, weight E p
    rw [← sum_sdiff s,← sum_sdiff s,sum_congr rfl w,sum_const,Nat.nsmul_eq_mul,su]
    omega
  · have b := sum_le_sum g
    have r : (∑ p ∈ U, capped (E \ Q) p) ≤ 51 :=
      le_trans (sum_le_sum fun _ _ => min_le_right _ _) old
    change (∑ p ∈ P, capped (E \ Q) p) + 84 ≤ ∑ p ∈ P, capped E p
    rw [← sum_sdiff s,← sum_sdiff s,sum_congr rfl c,sum_const,Nat.nsmul_eq_mul,su]
    omega

theorem Sparse.extract_core [Fintype X] (a : Sparse E) :
    ∃ F ⊆ E, ∃ r : ℕ, Core F ∧ E.card = F.card + 4 * r ∧
      total F + 129 * r ≤ total E ∧ clipped F + 84 * r ≤ clipped E := by
  classical
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    by_cases yes : ∀ Q ⊆ E, Q.card = 4 → 7 ≤ (verts Q).card
    · exact ⟨E,Subset.refl _,0,⟨a,yes⟩,by simp⟩
    push Not at yes
    obtain ⟨Q,s,n,b⟩ := yes
    have t := a.bound s (by omega) (by omega)
    have h : Four E Q := ⟨s,n,by omega⟩
    have ha := card_sdiff_add_card_eq_card s
    obtain ⟨F,f,r,c,w,i,j⟩ := ih (E \ Q) ⟨sdiff_subset,fun z => by have := card_le_card z; omega⟩
      (a.sub sdiff_subset)
    obtain ⟨l,m⟩ := h.gains a
    exact ⟨F,off f,r+1,c,by omega,by omega,by omega⟩

lemma capacity [Fintype X] (v : verts E ⊆ V) : total E ≤ 12 * (pairs V).card := by
  rw [supported v,Nat.mul_comm 12]
  exact tally _ _ 12 (fun p _ => weight_le _ p)

/-- r is the number of removed blocks. Each one consumes four edges
and leaves at least one unit of slack in the full count. The clipped
count bounds the number of holes in the residual core. -/
lemma Sparse.residual [Fintype X] (a : Sparse E) (v : verts E ⊆ V) :
    ∃ F ⊆ E, ∃ r : ℕ, Core F ∧ E.card = F.card + 4 * r ∧
      32 * E.card + r ≤ 12 * (pairs V).card ∧
      32 * E.card + 3 * (holes F V).card ≤ 12 * (pairs V).card + 44 * r := by
  obtain ⟨F,f,r,c,n,p,q⟩ := a.extract_core
  have t := capacity v
  have h := clipped_bound v
  have j := pay_core c
  unfold Paid at j
  have u := c.clipped_lower
  have ss : shadow F ⊆ pairs V := fun p m => in_pairs.mpr
    ⟨(in_pairs.mp (shadow_sub m)).1.trans ((verts_sub f).trans v),only_shadow _ _ m⟩
  have b : (holes F V).card + (shadow F).card = (pairs V).card :=
    card_sdiff_add_card_eq_card ss
  exact ⟨F,f,r,c,n,by omega,by omega⟩

lemma sparse_account {b C r H k : ℕ} (z : 3 * b ≤ C + k * H + 12 * r)
    (c : 32 * b + r ≤ 12 * C) (u : 32 * b + 3 * H ≤ 12 * C + 44 * r) :
    9 * b ≤ 3 * C + (45 * k + 36) * (12 * C - 32 * b) := by
  have h : 3 * H ≤ 45 * (12 * C - 32 * b) := by omega
  calc
    9 * b ≤ 3 * (C + k * H + 12 * r) := by omega
    _ = 3 * C + (k * (3 * H) + 36 * r) := by ring
    _ ≤ 3 * C + (k * (45 * (12 * C - 32 * b)) + 36 * (12 * C - 32 * b)) :=
      Nat.add_le_add le_rfl (Nat.add_le_add (Nat.mul_le_mul_left k h) (by omega))
    _ = _ := by ring

lemma sparse_numeric {b C n k : ℕ} (p : 2 * C ≤ n) (s : 32 * b ≤ 12 * C)
    (w : 9 * b ≤ 3 * C + (45 * k + 36) * (12 * C - 32 * b)) :
    16 * b * (1440 * k + 1161) ≤ 3 * n * (1440 * k + 1160) := by
  let L := 45 * k + 36
  let D := 12 * C - 32 * b
  have lim : 32 * b + D ≤ 6 * n := by unfold D; omega
  calc
    16 * b * (1440 * k + 1161) = 16 * L * (32 * b) + 16 * (9 * b) := by unfold L; ring
    _ ≤ 16 * L * (32 * b) + 16 * (3 * C + L * D) :=
      Nat.add_le_add le_rfl (Nat.mul_le_mul_left 16 w)
    _ = 16 * L * (32 * b + D) + 48 * C := by ring
    _ ≤ 16 * L * (6 * n) + 24 * n :=
      Nat.add_le_add (Nat.mul_le_mul_left _ lim) (by omega)
    _ = 3 * n * (1440 * k + 1160) := by unfold L; ring

theorem sparse_second_order [Fintype X] (a : Sparse E) (v : verts E ⊆ V)
    (sq : 3 * V.card ≤ k * k) :
    16 * E.card * (1440 * k + 1161) ≤ 3 * (V.card * (V.card - 1)) * (1440 * k + 1160) := by
  obtain ⟨F,f,r,c,n,h,t⟩ := a.residual v
  have u := c.holes_bound ((verts_sub f).trans v) sq
  have z : 3 * E.card ≤ (pairs V).card + k * (holes F V).card + 12 * r := by omega
  refine sparse_numeric (C:=(pairs V).card) ?_ (by omega) (sparse_account z h t)
  rw [pairs_size,Nat.choose_two_right]
  omega

/-- For n ≥ 11, deleting at most n-1 edges together with at least
four vertices preserves any of the indicated bounds. -/
lemma second_cut {n m a b L : ℕ} (large : 11 ≤ n) (gap : m + 4 ≤ n)
    (cost : a + 1 ≤ b + n) (size : 8 ≤ L)
    (prior : b ≤ 7 ∨ 16 * b * (L+1) ≤ 3 * (m * (m-1)) * L) :
    16 * a * (L+1) ≤ 3 * (n * (n-1)) * L := by
  rcases prior with few|many
  · have w := Nat.mul_le_mul_left n (show 10 ≤ n - 1 by omega)
    have e : 9 * (16*a) ≤ 8 * (3 * (n * (n-1))) := by omega
    have lim : 8 * (L+1) ≤ 9 * L := by omega
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 8 by decide)
    calc
      8 * (16*a*(L+1)) = 16*a * (8 * (L+1)) := by ring
      _ ≤ 16*a * (9 * L) := Nat.mul_le_mul_left _ lim
      _ = 9 * (16*a) * L := by ring
      _ ≤ 8 * (3 * (n * (n-1))) * L := Nat.mul_le_mul_right L e
      _ = _ := by ring
  have h : 3 * (m * (m-1)) + 18 * (n-1) ≤ 3 * (n * (n-1)) := by
    have c := Nat.mul_le_mul (show m ≤ n - 4 by omega) (show m - 1 ≤ n - 5 by omega)
    have z : n * (n-1) = (n-4) * (n-5) + 8 * (n-5) + 20 := by
      have u : n - 1 = (n-5) + 4 := by omega
      have v : n - 4 = (n-5) + 1 := by omega
      rw [u,v]
      conv => lhs; lhs; rw [show n = (n-5) + 5 by omega]
      ring
    omega
  have lim : 16 * (L+1) ≤ 18 * L := by omega
  calc
    16 * a * (L+1) ≤ 16 * (b + (n-1)) * (L+1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    _ = 16 * b * (L+1) + (n-1) * (16 * (L+1)) := by ring
    _ ≤ 3 * (m * (m-1)) * L + (n-1) * (18 * L) :=
      Nat.add_le_add many (Nat.mul_le_mul_left _ lim)
    _ = (3 * (m * (m-1)) + 18 * (n-1)) * L := by ring
    _ ≤ _ := Nat.mul_le_mul_right L h

/-- The parameter is integral. No real rounding assumptions enter
the extremal argument. -/
theorem Free.finite_ratio [Fintype X] (a : Free E) (v : verts E ⊆ V)
    (sq : 3 * V.card ≤ k * k) :
    E.card ≤ 7 ∨
    16 * E.card * (1440 * k + 1161) ≤ 3 * (V.card * (V.card - 1)) * (1440 * k + 1160) := by
  induction V using Finset.strongInductionOn generalizing E with
  | _ V ih =>
    by_cases few : E.card ≤ 7
    · exact Or.inl few
    obtain ⟨Q,s,h⟩ := pick (show 8 ≤ E.card by omega)
    have b := a.eight _ s h
    have w := card_le_card ((verts_sub s).trans v)
    have n : 11 ≤ V.card := by omega
    right
    rcases a.cut v (by omega) with c|⟨F,f,W,t,u,g,m⟩
    · exact sparse_second_order c v sq
    have smaller : W ⊂ V := ⟨t,fun l => by have := card_le_card l; omega⟩
    exact second_cut (L:=1440 * k + 1160) n g m (by omega)
      (ih W smaller (a.sub f) u (by omega))

lemma finite_strict (n b : ℕ) (size : 7 ≤ n)
    (h : b ≤ 7 ∨ 16 * b * (1440 * k + 1161) ≤ 3 * (n * (n - 1)) * (1440 * k + 1160)) :
    16 * b < 3 * (n * (n-1)) := by
  have z := Nat.mul_le_mul size (show 6 ≤ n - 1 by omega)
  rcases h with few|many
  · omega
  by_contra! bad
  have w := Nat.mul_le_mul_right (1440 * k + 1161) bad
  have e := w.trans many
  rw [show 1440 * k + 1161 = (1440 * k + 1160) + 1 from rfl,
    Nat.mul_add _ _ 1,Nat.mul_one] at e
  omega

theorem Free.strict_on [Fintype X] (a : Free E) (v : verts E ⊆ V) (size : 7 ≤ V.card) :
    16 * E.card < 3 * (V.card * (V.card-1)) := by
  have z := Nat.mul_le_mul_right V.card (show 3 ≤ V.card by omega)
  exact finite_strict _ _ size (a.finite_ratio v z)

/-- Square-root parameter chosen from the vertex count. -/
lemma sqrt_window (n : ℕ) (h : 100 ≤ n) :
    ∃ k : ℕ, 3 * n ≤ k * k ∧ k * k ≤ 4 * n ∧ 20 ≤ k := by
  let k := Nat.sqrt (4*n)
  have l : 20 ≤ k := Nat.le_sqrt.mpr (by omega)
  have r : k * k ≤ 4 * n := Nat.sqrt_le _
  have g : 4 * n ≤ k * k + k + k := Nat.sqrt_le_add _
  have t := Nat.mul_le_mul_right k l
  exact ⟨k,by omega,r,l⟩

lemma square_defect {n d k : ℕ} (h : 100 ≤ n) (lower : 20 ≤ k)
    (upper : k * k ≤ 4 * n)
    (loss : 3 * (n * (n-1)) ≤ d * (1440 * k + 1161)) :
    n ^ 3 ≤ (1024 * d) ^ 2 := by
  have rn : 3000 * n ≤ 3072 * (n-1) := by omega
  have rk : 1440 * k + 1161 ≤ 1500 * k := by omega
  have w : 1500 * (2 * n * n) ≤ 1500 * (1024 * d * k) := by
    calc
      _ = n * (3000 * n) := by ring
      _ ≤ n * (3072 * (n-1)) := Nat.mul_le_mul_left _ rn
      _ = 1024 * (3 * (n * (n-1))) := by ring
      _ ≤ 1024 * (d * (1500 * k)) :=
        Nat.mul_le_mul_left _ (loss.trans (Nat.mul_le_mul_left _ rk))
      _ = _ := by ring
  have t := Nat.le_of_mul_le_mul_left w (show 0 < (1500 : ℕ) by decide)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*n by omega)
  calc
    _ = (2 * n * n) * (2 * n * n) := by ring
    _ ≤ (1024*d*k) * (1024*d*k) := Nat.mul_le_mul t t
    _ = k * k * (1024*d)^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ upper

/-- Uniform quantitative deficit. Squaring keeps the conclusion
entirely in the natural numbers. -/
theorem Free.second_order_on [Fintype X] (a : Free E) (v : verts E ⊆ V) (h : 7 ≤ V.card) :
    V.card ^ 3 ≤ (1024 * (3 * (V.card * (V.card - 1)) - 16 * E.card)) ^ 2 := by
  let n := V.card
  let d := 3 * (n * (n-1)) - 16 * E.card
  have z := a.strict_on v h
  have pos : 1 ≤ d := by unfold d n; omega
  change n ^ 3 ≤ (1024 * d)^2
  by_cases big : 100 ≤ n
  swap
  · have p : n ≤ 99 := by omega
    have b := Nat.pow_le_pow_left p 3
    have c := Nat.pow_le_pow_left (Nat.mul_le_mul_left 1024 pos) 2
    omega
  obtain ⟨k,sq,upper,lower⟩ := sqrt_window n big
  refine square_defect big lower upper ?_
  have eq : d + 16 * E.card = 3 * (n * (n-1)) := by unfold d n; omega
  rcases a.finite_ratio v sq with few|many
  · have u := Nat.mul_le_mul_left n (show 99 ≤ n - 1 by omega)
    have c := Nat.mul_le_mul_left d (show 2 ≤ 1440 * k + 1161 by omega)
    omega
  · change 16 * E.card * (1440 * k + 1161) ≤ 3 * (n * (n-1)) * (1440 * k + 1160) at many
    have e := congrArg (fun z => z * (1440 * k + 1161)) eq
    change (d + 16 * E.card) * (1440 * k + 1161) =
      3 * (n * (n-1)) * (1440 * k + 1161) at e
    rw [Nat.add_mul] at e
    have ident : 3 * (n * (n-1)) * (1440 * k + 1161) =
        3 * (n * (n-1)) * (1440 * k + 1160) + 3 * (n * (n-1)) := by ring
    omega

/-- On n ≥ 7 vertices we have
16|E| + n^(3/2)/1024 ≤ 3n(n−1). -/
theorem second_order [Fintype X] (a : Free E) (n : 7 ≤ Fintype.card X) :
    Fintype.card X ^ 3 ≤
      (1024 * (3 * (Fintype.card X * (Fintype.card X - 1)) - 16 * E.card)) ^ 2 := by
  have u : 7 ≤ (univ : Finset X).card := by rwa [card_univ]
  simpa only [card_univ] using a.second_order_on (subset_univ _) u

lemma deficit_real {n b : ℕ} (hn : 7 ≤ n)
    (h : n ^ 3 ≤ (1024 * (3 * (n * (n - 1)) - 16 * b)) ^ 2) :
    (b : ℝ) + (n : ℝ) * Real.sqrt n / 16384 ≤ 3 * (n : ℝ) * (n - 1) / 16 := by
  have top : 16 * b ≤ 3 * (n * (n - 1)) := by
    by_contra! bad
    rw [Nat.sub_eq_zero_of_le bad.le,Nat.mul_zero] at h
    have v := Nat.pow_le_pow_left hn 3
    omega
  have h' : (n : ℝ) ^ 3 ≤ ((1024 : ℝ) * ↑(3 * (n * (n - 1)) - 16 * b)) ^ 2 := by
    exact_mod_cast h
  rw [Nat.cast_sub top, Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,
    Nat.cast_sub (show 1 ≤ n by omega),Nat.cast_one] at h'
  have z : (0 : ℝ) ≤ ↑(3 * (n * (n - 1)) - 16 * b) := by positivity
  rw [Nat.cast_sub top, Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,
    Nat.cast_sub (show 1 ≤ n by omega),Nat.cast_one] at z
  have q := (Real.sqrt_le_left (mul_nonneg (show (0 : ℝ) ≤ 1024 by positivity) z)).mpr h'
  have id : Real.sqrt ((n : ℝ) ^ 3) = n * Real.sqrt n := by
    rw [show (n : ℝ) ^ 3 = (n : ℝ) ^ 2 * n by ring,
       Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)]
  rw [id] at q
  push_cast at q
  linarith only [q]

theorem second_order_real [Fintype X] (a : Free E) (h : 7 ≤ Fintype.card X) :
    (E.card : ℝ) + (Fintype.card X : ℝ) * Real.sqrt (Fintype.card X) / 16384 ≤
      3 * (Fintype.card X : ℝ) * (Fintype.card X - 1) / 16 :=
  deficit_real h (second_order a h)

end EightTriples
