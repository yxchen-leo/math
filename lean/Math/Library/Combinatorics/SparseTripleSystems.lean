module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.SDiff
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.Push

/-!
# A finite upper bound for (10,8)-free triple systems

We prove 16 |E| ≤ 3 n (n - 1) + 352 n for every n. In particular the
leading coefficient in the upper bound is 3/16.

The method of weighting pairs and the 3+5 witness exclusion come from
Qiankun Liu and Chunxiang Wang, arXiv:2612.20709, Section 2, following
Pikhurko and Sun. We thank perturbedmuffin for pointing to that paper
on the root board. That proof uses a reduction of Delcourt and Postle
for the passage to general triple systems. Here all the reductions are
finite counting arguments.

* clean_up deletes at most 22 n edges. A dense set of six edges may
  survive. In pay_six such a set spans seven vertices and we show that
  on deleting it all 21 pairs become free, even of other six-edge claims.
* pay_four uses the fifteen pairs of a four-edge block on six vertices.
  At most 51 units of old weight can be lost.
* pay_core uses a local induction with weights 12, 6, 3. For diamonds
  attached to a central edge we need restore at most two at a time.
  Four missing pairs gain three units each by the 3+5 exclusion.
  The central edge can lose at most six units to another diamond.
  The gain is at least 13 * 12 + 4 * 3 - 6 = 162 for five edges.
* weak_bound and finite_bound account for all pairs, including the
  explicit linear term for the original family.

We use the given set of distinct edges throughout. Pairs themselves
are unordered two-element sets, so no division for orientations is needed.
-/

@[expose] public section

open Finset

namespace EightTriples

variable {X : Type*} [DecidableEq X]
variable {E F G H A B C Q R : Finset (Finset X)} {U V W p q e f g : Finset X}
variable {x y : X} {i j k : ℕ}

/-- The vertices spanned by the chosen edges. -/
def verts (E : Finset (Finset X)) : Finset X := E.biUnion id

lemma edge (m : e ∈ E) : e ⊆ verts E := subset_biUnion_of_mem id m

lemma verts_sub (s : F ⊆ E) : verts F ⊆ verts E :=
  biUnion_subset.mpr fun _ m => edge (s m)

lemma verts_union (F G : Finset (Finset X)) : verts (F ∪ G) = verts F ∪ verts G :=
  union_biUnion

lemma verts_one (e : Finset X) : verts {e} = e := by simp [verts]

lemma verts_pair (e f : Finset X) : verts {e,f} = e ∪ f := by simp [verts]

lemma glue_card (h : p ⊆ U) (g : p ⊆ V) :
    (U ∪ V).card + p.card ≤ U.card + V.card := by
  have := card_le_card (subset_inter h g)
  have := card_union_add_card_inter U V
  omega

lemma share (xU : x ∈ U) (xV : x ∈ V) :
    (U ∪ V).card + 1 ≤ U.card + V.card := by
  simpa using glue_card (singleton_subset_iff.mpr xU) (singleton_subset_iff.mpr xV)

lemma outside (U V : Finset X) :
    (U ∪ V).card = U.card + (V \ U).card := by
  have := card_sdiff_add_card_inter V U
  have h := card_union_add_card_inter U V
  rw [inter_comm] at h
  omega

lemma sub_off (sub : F ⊆ E) (d : Disjoint F G) : F ⊆ E \ G :=
  fun _ i => mem_sdiff.mpr ⟨sub i,disjoint_left.mp d i⟩

lemma fresh (h : G ⊆ E \ F) : Disjoint F G :=
  disjoint_left.mpr fun _ m n => (mem_sdiff.mp (h n)).2 m

lemma off (h : G ⊆ E \ F) : G ⊆ E :=
  h.trans sdiff_subset

omit [DecidableEq X] in
lemma pick (h : k ≤ E.card) : ∃ F ⊆ E, F.card = k := exists_subset_card_eq h

/-- The two conditions from the problem. -/
structure Free (E : Finset (Finset X)) : Prop where
  size : ∀ e ∈ E, e.card = 3
  eight : ∀ Q ⊆ E, Q.card = 8 → 10 < (verts Q).card

lemma Free.sub (a : Free E) (s : F ⊆ E) : Free F :=
  ⟨fun _ m => a.size _ (s m),fun _ m => a.eight _ (m.trans s)⟩

lemma Free.pair (a : Free E) (h : F ⊆ E) (n : F.card = 2) :
    4 ≤ (verts F).card := by
  obtain ⟨e,f,ne,rfl⟩ := card_eq_two.mp n
  have l := a.size e (h (by simp))
  have r := a.size f (h (by simp))
  have u := edge (show e ∈ ({e,f} : Finset (Finset X)) from by simp)
  have v := edge (show f ∈ ({e,f} : Finset (Finset X)) from by simp)
  by_contra! small
  exact ne ((eq_of_subset_of_card_le u (by omega)).trans
    (eq_of_subset_of_card_le v (by omega)).symm)

lemma Free.glue (a : Free E) (l : F ⊆ E) (r : G ⊆ E) (d : Disjoint F G)
    (n : F.card + G.card = 8) :
    10 < (verts F ∪ verts G).card := by
  rw [← verts_union]
  exact a.eight _ (union_subset l r) ((card_union_of_disjoint d).trans n)

lemma Free.ext (a : Free E) (l : F ⊆ E) (r : G ⊆ E) (d : Disjoint F G)
    (n : F.card + G.card = 8) :
    10 < (verts F).card + (verts G \ verts F).card := by
  rw [← outside]
  exact a.glue l r d n

/-- If every k-edge subset covers U, each member of U has at most
k-1 nonincidences in the entire family. -/
lemma many_hits (cov : ∀ Q ⊆ E, Q.card = k → U ⊆ verts Q) (u : x ∈ U) :
    E.card + 1 ≤ (E.filter fun e => x ∈ e).card + k := by
  have h : (E.filter fun e => x ∉ e).card < k := by
    by_contra! big
    obtain ⟨Q,q,m⟩ := pick big
    have := cov Q (q.trans (filter_subset _ _)) m u
    obtain ⟨e,he,hx⟩ := mem_biUnion.mp this
    exact (mem_filter.mp (q he)).2 hx
  have v := card_filter_add_card_filter_not (s := E) (fun e => x ∈ e)
  omega

lemma filter_count {α : Type*} (F : Finset α) (P : α → Prop) [DecidablePred P] :
      (F.filter P).card = ∑ i ∈ F, if P i then 1 else 0 := by
    rw [← sum_filter]
    simp

lemma cross_count (U : Finset X) (E : Finset (Finset X)) :
    (∑ x ∈ U, (E.filter fun e => x ∈ e).card) = ∑ e ∈ E, (e ∩ U).card := by
  have h (e : Finset X) : e ∩ U = U.filter fun x => x ∈ e := by
    ext
    simp [and_comm]
  simp_rw [h]
  calc
    _ = ∑ x ∈ U, ∑ e ∈ E, if x ∈ e then 1 else 0 :=
      sum_congr rfl fun x _ => filter_count E (fun e => x ∈ e)
    _ = ∑ e ∈ E, ∑ x ∈ U, if x ∈ e then 1 else 0 := sum_comm
    _ = _ := sum_congr rfl fun e _ => (filter_count U (fun x => x ∈ e)).symm

lemma full_incidence (a : Free E) (m : x ∈ verts E) (no : x ∉ U) :
    (∑ e ∈ E, (e ∩ U).card) < E.card * 3 := by
  rw [← Nat.nsmul_eq_mul, ← sum_const]
  apply sum_lt_sum
  · intro e me
    rw [← a.size _ me]
    exact card_le_card inter_subset_left
  · obtain ⟨e,me,hx⟩ := mem_biUnion.mp m
    refine ⟨e, me, ?_⟩
    rw [← a.size _ me]
    exact card_lt_card ⟨inter_subset_left,fun sub => no (mem_inter.mp (sub hx)).2⟩

/-- A common form of two incidence pigeonhole arguments. The family
cannot use up every incidence in its exterior, since it meets U. -/
lemma Free.omit_vertex (a : Free E) (b : x ∈ verts E) (h : x ∈ U)
    (k j r : ℕ) (le : k ≤ E.card) (bound : (verts E \ U).card ≤ j)
    (freq : j * r ≥ E.card * 3) (need : r + k ≤ E.card + 1) :
    ∃ Q ⊆ E, Q.card = k ∧ (verts Q \ U).card < j := by
  let W := verts E \ U
  by_contra! bad
  have cov (Q) (s : Q ⊆ E) (n : Q.card = k) : W ⊆ verts Q := by
    have u : verts Q \ U ⊆ W := sdiff_subset_sdiff (verts_sub s) (Subset.refl _)
    have p := eq_of_subset_of_card_le u (le_trans bound (bad Q s n))
    exact p ▸ (sdiff_subset : verts Q \ U ⊆ verts Q)
  have n : j ≤ W.card := by
    obtain ⟨Q,s,m⟩ := pick le
    exact (bad Q s m).trans (card_le_card (sdiff_subset_sdiff (verts_sub s) (Subset.refl _)))
  have h1 : W.card * r ≤ ∑ y ∈ W, (E.filter fun e => y ∈ e).card := by
    rw [← Nat.nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro y hy
    have := many_hits cov hy
    omega
  rw [cross_count] at h1
  have h2 := full_incidence a b (show x ∉ W from fun t => (mem_sdiff.mp t).2 h)
  exact h2.not_ge (freq.trans ((Nat.mul_le_mul_right r n).trans h1))

/-- These are the sizes for which a linear number of deletions suffices. -/
def Size (i : ℕ) : Prop := i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 7

def DenseAt (Q : Finset (Finset X)) (i : ℕ) (x : X) : Prop :=
  Q.card = i ∧ (verts Q).card ≤ i + 1 ∧ x ∈ verts Q

lemma Free.repeat (a : Free E) (s : Size i) (l : A ⊆ E) (r : B ⊆ E)
    (d : Disjoint A B) (u : DenseAt A i x) (v : DenseAt B i x) :
    i = 3 := by
  obtain ⟨m,p,xp⟩ := u
  obtain ⟨n,q,xq⟩ := v
  rcases s with rfl|rfl|rfl|rfl
  · rfl
  · have := a.glue l r d (by omega)
    have := share xp xq
    omega
  · have w := share xp xq
    rw [outside] at w
    obtain ⟨J,h,k,b⟩ := (a.sub r).omit_vertex xq xp 3 5 3 (by omega) (by omega)
      (by omega) (by omega)
    have := a.ext l (h.trans r) (d.mono_right h) (by omega)
    omega
  · obtain ⟨e,me,hx⟩ := mem_biUnion.mp xq
    have b : ({e} : Finset (Finset X)) ⊆ B := singleton_subset_iff.mpr me
    have w := a.glue l (b.trans r) (d.mono_right b) (by simp [m])
    rw [verts_one] at w
    have := share xp (show x ∈ e from hx)
    have := a.size e (r me)
    omega

lemma Free.no_three (a : Free E) (s : Size i) (l : A ⊆ E) (r : B ⊆ E) (t : C ⊆ E)
    (d : Disjoint A B) (f : Disjoint (A ∪ B) C)
    (u : DenseAt A i x) (v : DenseAt B i x) (w : DenseAt C i x) : False := by
  obtain rfl := a.repeat s l r d u v
  obtain ⟨e,m,h⟩ := mem_biUnion.mp w.2.2
  obtain ⟨D,ed,ds,cd⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr m)
    (show ({e} : Finset (Finset X)).card ≤ 2 by simp) (show 2 ≤ C.card by rw [w.1]; omega)
  have xd := edge (singleton_subset_iff.mp ed) h
  have b := a.glue (union_subset l r) (ds.trans t) (f.mono_right ds)
    (by rw [card_union_of_disjoint d,u.1,v.1,cd])
  have g := share u.2.2 v.2.2
  have j := share (mem_union_left (verts B) u.2.2) xd
  rw [verts_union] at b
  have h₁ := u.2.1
  have h₂ := v.2.1
  have h₃ := card_le_card (verts_sub ds)
  have h₄ := w.2.1
  omega

/-- Delete at most two offending families through a given vertex.
For sizes other than three the second one is already impossible. -/
lemma Free.at_vertex (a : Free E) (s : Size i) (x : X) :
    ∃ F ⊆ E, E.card ≤ F.card + i + (if i = 3 then 3 else 0) ∧
      ∀ Q ⊆ F, ¬ DenseAt Q i x := by
  classical
  by_cases c : ∃ A ⊆ E, DenseAt A i x
  swap
  · exact ⟨E,Subset.refl _,by omega,fun Q h g => c ⟨Q,h,g⟩⟩
  obtain ⟨A,l,u⟩ := c
  have m := card_sdiff_add_card_eq_card l
  rw [u.1] at m
  by_cases b : ∃ B ⊆ E \ A, DenseAt B i x
  swap
  · exact ⟨E \ A,sdiff_subset,by omega,fun Q h g => b ⟨Q,h,g⟩⟩
  obtain ⟨B,r,v⟩ := b
  obtain rfl := a.repeat s l (off r) (fresh r) u v
  have sub := union_subset l (off r)
  have ce := card_sdiff_add_card_eq_card sub
  rw [card_union_of_disjoint (fresh r),u.1,v.1] at ce
  refine ⟨E \ (A ∪ B),sdiff_subset,by simp; omega,?_⟩
  intro C t w
  exact a.no_three s l (off r) (off t) (fresh r) (fresh t) u v w

lemma Free.clean_vertices (a : Free E) (s : Size i) (U : Finset X) :
    ∃ F ⊆ E, E.card ≤ F.card + U.card * (i + (if i = 3 then 3 else 0)) ∧
      ∀ Q ⊆ F, ∀ x ∈ U, ¬ DenseAt Q i x := by
  induction U using Finset.induction_on generalizing E with
  | empty => exact ⟨E,Subset.refl _,by simp,by simp⟩
  | @insert x U hx ih =>
    obtain ⟨B,b,m,t⟩ := a.at_vertex s x
    obtain ⟨F,f,n,v⟩ := ih (a.sub b)
    refine ⟨F,f.trans b,?_,?_⟩
    · rw [card_insert_of_notMem hx, Nat.add_mul, one_mul]
      omega
    · intro Q q y h
      rcases mem_insert.mp h with rfl|hy
      · exact t _ (q.trans f)
      · exact v _ q _ hy

lemma Free.clean [Fintype X] (a : Free E) (s : Size i) :
    ∃ F ⊆ E, E.card ≤ F.card + Fintype.card X * (i + (if i = 3 then 3 else 0)) ∧
      ∀ Q ⊆ F, Q.card = i → i + 2 ≤ (verts Q).card := by
  obtain ⟨F,f,m,t⟩ := a.clean_vertices s univ
  refine ⟨F,f,by simpa using m,?_⟩
  intro Q q n
  by_contra! small
  obtain ⟨e,h⟩ := card_pos.mp (show 0 < Q.card from by rcases s with v|v|v|v <;> omega)
  have ce := a.size e (f (q h))
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < e.card from by omega)
  exact t _ q _ (mem_univ x) ⟨n,by omega,edge h hx⟩

/-- After cleaning, only a six-edge set can still violate the
lower bound of two more vertices than edges. -/
structure Weak (E : Finset (Finset X)) : Prop extends Free E where
  low : ∀ Q ⊆ E, 1 ≤ Q.card → Q.card ≤ 7 → Q.card ≠ 6 → Q.card + 2 ≤ (verts Q).card

structure Sparse (E : Finset (Finset X)) : Prop extends Weak E where
  six : ∀ Q ⊆ E, Q.card = 6 → 8 ≤ (verts Q).card

structure Core (E : Finset (Finset X)) : Prop extends Sparse E where
  four : ∀ Q ⊆ E, Q.card = 4 → 7 ≤ (verts Q).card

lemma Weak.sub (a : Weak E) (s : F ⊆ E) : Weak F :=
  ⟨a.toFree.sub s,fun _ q => a.low _ (q.trans s)⟩

lemma Sparse.sub (a : Sparse E) (s : F ⊆ E) : Sparse F :=
  ⟨a.toWeak.sub s,fun _ q => a.six _ (q.trans s)⟩

lemma Core.sub (a : Core E) (s : F ⊆ E) : Core F :=
  ⟨a.toSparse.sub s,fun _ q => a.four _ (q.trans s)⟩

lemma Weak.six_bound (a : Weak E) (s : Q ⊆ E) (m : Q.card = 6) :
    7 ≤ (verts Q).card := by
  obtain ⟨F,f,n⟩ := pick (show 5 ≤ Q.card from by omega)
  have := a.low F (f.trans s) (by omega) (by omega) (by omega)
  have := card_le_card (verts_sub f)
  omega

lemma Sparse.bound (a : Sparse E) (s : Q ⊆ E) (lo : 1 ≤ Q.card) (hi : Q.card ≤ 7) :
    Q.card + 2 ≤ (verts Q).card := by
  by_cases h : Q.card = 6
  · have := a.six _ s h
    omega
  exact a.low _ s lo hi h

theorem clean_up [Fintype X] (a : Free E) :
    ∃ H ⊆ E, E.card ≤ H.card + 22 * Fintype.card X ∧ Weak H := by
  obtain ⟨A,u₁,b₁,m₁⟩ := a.clean (i := 3) (by simp [Size])
  obtain ⟨B,u₂,b₂,m₂⟩ := (a.sub u₁).clean (i := 4) (by simp [Size])
  obtain ⟨C,u₃,b₃,m₃⟩ := (a.sub (u₂.trans u₁)).clean (i := 5) (by simp [Size])
  obtain ⟨H,u₄,b₄,m₄⟩ := (a.sub ((u₃.trans u₂).trans u₁)).clean (i := 7) (by simp [Size])
  have sub := ((u₄.trans u₃).trans u₂).trans u₁
  refine ⟨H,sub,?_,a.sub sub,?_⟩
  · simp at b₁ b₂ b₃ b₄
    omega
  intro Q q l r t
  have h : Q.card = 1 ∨ Q.card = 2 ∨ Q.card = 3 ∨ Q.card = 4 ∨ Q.card = 5 ∨ Q.card = 7 :=
    by omega
  rcases h with n|n|n|n|n|n
  · obtain ⟨e,rfl⟩ := card_eq_one.mp n
    rw [verts_one]
    have := a.size _ (sub (q (mem_singleton_self e)))
    omega
  · rw [n]
    exact a.pair (q.trans sub) n
  · rw [n]
    exact m₁ _ (((q.trans u₄).trans u₃).trans u₂) n
  · rw [n]
    exact m₂ _ ((q.trans u₄).trans u₃) n
  · rw [n]
    exact m₃ _ (q.trans u₄) n
  · rw [n]
    exact m₄ _ q n

/-- Pairs of points and the shadow of an edge set. -/
def pairs (U : Finset X) := U.powersetCard 2

omit [DecidableEq X] in
lemma in_pairs : p ∈ pairs U ↔ p ⊆ U ∧ p.card = 2 := mem_powersetCard

omit [DecidableEq X] in
lemma pairs_size (U : Finset X) : (pairs U).card = U.card.choose 2 :=
  card_powersetCard _ _

def shadow (E : Finset (Finset X)) : Finset (Finset X) := E.biUnion pairs

lemma in_shadow : p ∈ shadow E ↔ (∃ e ∈ E, p ⊆ e) ∧ p.card = 2 := by
  constructor
  · intro h
    obtain ⟨e,m,t⟩ := mem_biUnion.mp h
    exact ⟨⟨e,m,(in_pairs.mp t).1⟩,(in_pairs.mp t).2⟩
  · rintro ⟨⟨e,m,t⟩,n⟩
    exact mem_biUnion.mpr ⟨e,m,in_pairs.mpr ⟨t,n⟩⟩

lemma shadow_mono (s : F ⊆ E) : shadow F ⊆ shadow E := by
  intro p m
  obtain ⟨⟨e,h,u⟩,v⟩ := in_shadow.mp m
  exact in_shadow.mpr ⟨⟨e,s h,u⟩,v⟩

lemma shadow_sub : shadow E ⊆ pairs (verts E) := by
  intro p m
  obtain ⟨⟨e,h,u⟩,v⟩ := in_shadow.mp m
  exact in_pairs.mpr ⟨u.trans (edge h),v⟩

lemma shadow_union (F G : Finset (Finset X)) : shadow (F ∪ G) = shadow F ∪ shadow G :=
  union_biUnion

lemma shadow_one (e : Finset X) : shadow {e} = pairs e := by simp [shadow]

/-- A short witness for a pair, with an explicit bound on support size. -/
def Seen (E : Finset (Finset X)) (k r : ℕ) (p : Finset X) : Prop :=
  ∃ J ⊆ E, J.card = k ∧ (verts J).card ≤ r ∧ p ⊆ verts J

lemma Seen.up (h : Seen F i j p) (s : F ⊆ E) : Seen E i j p := by
  obtain ⟨J,t,b⟩ := h
  exact ⟨J,t.trans s,b⟩

lemma Free.seen_one (a : Free E) (h : p ∈ shadow E) : Seen E 1 3 p := by
  obtain ⟨⟨e,m,u⟩,_⟩ := in_shadow.mp h
  exact ⟨{e},singleton_subset_iff.mpr m,by simp,by rw [verts_one,a.size _ m],by rwa [verts_one]⟩

def Strong (E : Finset (Finset X)) (p : Finset X) : Prop :=
  Seen E 4 6 p ∨ Seen E 6 7 p

lemma Strong.up (w : Strong F p) (s : F ⊆ E) : Strong E p :=
  w.imp (fun h => h.up s) (fun h => h.up s)

lemma Core.ordinary (a : Core E) (p : Finset X) : ¬ Strong E p := by
  rintro (⟨J,t,n,h,_⟩|⟨J,t,n,h,_⟩)
  · have := a.four _ t n
    omega
  · have := a.six _ t n
    omega

/-- Twelve for a covered or reserved pair, six for a two-edge witness
and three for a three-edge witness on an uncovered, unreserved pair.
The last two contributions can occur together. -/
noncomputable def weight (E : Finset (Finset X)) (p : Finset X) : ℕ := by
  classical
  exact if Strong E p ∨ p ∈ shadow E then 12 else
    (if Seen E 2 4 p then 6 else 0) + (if Seen E 3 5 p then 3 else 0)

lemma weight_full (h : Strong E p ∨ p ∈ shadow E) : weight E p = 12 := by
  simp [weight,h]

lemma weight_le (E : Finset (Finset X)) (p : Finset X) : weight E p ≤ 12 := by
  unfold weight
  split_ifs <;> omega

lemma bit_mono {P R : Prop} [Decidable P] [Decidable R] (h : P → R) (m : ℕ) :
    (if P then m else 0) ≤ (if R then m else 0) := by
  by_cases b : P
  · simp [b,h b]
  simp [b]

lemma weight_mono (s : F ⊆ E) (p : Finset X) : weight F p ≤ weight E p := by
  classical
  have f : Strong F p ∨ p ∈ shadow F → Strong E p ∨ p ∈ shadow E :=
    fun h => h.imp (fun w => w.up s) (fun u => shadow_mono s u)
  have t : Seen F 2 4 p → Seen E 2 4 p := fun w => w.up s
  have u : Seen F 3 5 p → Seen E 3 5 p := fun w => w.up s
  by_cases b : Strong E p ∨ p ∈ shadow E
  · rw [weight_full b]
    exact weight_le _ _
  have c := mt f b
  simp only [weight,ite_eq_right b,ite_eq_right c]
  exact Nat.add_le_add (bit_mono t _) (bit_mono u _)

lemma weight_zero (h : ¬ Strong E p) (m : p ∉ shadow E)
    (t : ¬ Seen E 2 4 p) (u : ¬ Seen E 3 5 p) : weight E p = 0 := by
  simp [weight,h,m,t,u]

lemma weight_two (h : Seen E 2 4 p) : 6 ≤ weight E p := by
  unfold weight
  split_ifs <;> omega

lemma weight_fresh_three (s : F ⊆ E)
    (h : ¬ Strong F p) (m : p ∉ shadow F)
    (old : ¬ Seen F 3 5 p) (w : Seen E 3 5 p) : weight F p + 3 ≤ weight E p := by
  have t : Seen F 2 4 p → Seen E 2 4 p := fun u => u.up s
  by_cases b : Strong E p ∨ p ∈ shadow E
  · rw [weight_full b]
    simp [weight,h,m,old]
    split_ifs <;> omega
  have c : ¬(Strong F p ∨ p ∈ shadow F) := not_or.mpr ⟨h,m⟩
  simp only [weight,ite_eq_right b,ite_eq_right c, ite_eq_right old,ite_eq_left w]
  by_cases d : Seen F 2 4 p
  · simp [d,t d]
  simp [d]

/-- The total charge on all vertex pairs. -/
noncomputable def total [Fintype X] (E : Finset (Finset X)) : ℕ :=
  ∑ p ∈ pairs (univ : Finset X), weight E p

def Paid [Fintype X] (E : Finset (Finset X)) : Prop := 32 * E.card ≤ total E

def PairsOnly (P : Finset (Finset X)) : Prop := ∀ p ∈ P, p.card = 2

omit [DecidableEq X] in
lemma only_pairs (U : Finset X) : PairsOnly (pairs U) := fun _ m => (in_pairs.mp m).2

lemma only_shadow (E : Finset (Finset X)) : PairsOnly (shadow E) :=
  fun _ m => (in_shadow.mp m).2

omit [DecidableEq X] in
lemma PairsOnly.sub (p : PairsOnly F) (s : G ⊆ F) : PairsOnly G := fun _ g => p _ (s g)

lemma PairsOnly.merge (p : PairsOnly F) (q : PairsOnly G) : PairsOnly (F ∪ G) :=
  fun _ m => (mem_union.mp m).elim (p _) (q _)

lemma tally {α : Type*} (S : Finset α) (w : α → ℕ) (k : ℕ) (h : ∀ p ∈ S, w p ≤ k) :
    (∑ p ∈ S, w p) ≤ S.card * k := by
  rw [← Nat.nsmul_eq_mul, ← sum_const]
  exact sum_le_sum h

lemma recover [Fintype X] (s : Q ⊆ E) (b : Paid (E \ Q)) (p : PairsOnly F)
    (profit : (∑ t ∈ F, weight (E \ Q) t) + 32 * Q.card ≤ ∑ t ∈ F, weight E t) :
    Paid E := by
  have sub : F ⊆ pairs (univ : Finset X) :=
    fun t m => in_pairs.mpr ⟨subset_univ _,p _ m⟩
  have a := sum_le_sum (s := pairs (univ : Finset X) \ F)
    (fun t _ => weight_mono (show E \ Q ⊆ E from sdiff_subset) t)
  have n := card_sdiff_add_card_eq_card s
  unfold Paid total at b ⊢
  rw [← sum_sdiff sub] at b ⊢
  omega

lemma recover_marks [Fintype X] (s : Q ⊆ E) (b : Paid (E \ Q))
    (p : PairsOnly F) (q : PairsOnly G) (d : Disjoint F G)
    (full : ∀ t ∈ F, weight E t = 12)
    (old : (∑ t ∈ F, weight (E \ Q) t) ≤ i)
    (more : ∀ t ∈ G, weight (E \ Q) t + j ≤ weight E t)
    (profit : i + 32 * Q.card ≤ F.card * 12 + G.card * j) : Paid E := by
  apply recover s b (p.merge q)
  rw [sum_union d,sum_union d]
  have eq : (∑ t ∈ F, weight E t) = F.card * 12 := by
    rw [sum_congr rfl full,sum_const, Nat.nsmul_eq_mul]
  have g := sum_le_sum more
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul] at g
  omega

lemma recover_full [Fintype X] (s : Q ⊆ E) (b : Paid (E \ Q))
    (p : PairsOnly F) (full : ∀ t ∈ F, weight E t = 12)
    (old : (∑ t ∈ F, weight (E \ Q) t) ≤ i)
    (profit : i + 32 * Q.card ≤ F.card * 12) : Paid E := by
  apply recover s b p
  rw [sum_congr rfl full,sum_const,Nat.nsmul_eq_mul]
  omega

/-- A block of six edges on seven vertices forces every two other
edges to contribute at least four exterior vertices. -/
lemma Weak.two_out (a : Weak E) (s : Q ⊆ E) (n : Q.card = 6)
    (v : (verts Q).card ≤ 7) (m : R ⊆ E \ Q) (r : R.card = 2) :
    4 ≤ (verts R \ verts Q).card := by
  have := a.ext s (off m) (fresh m) (by omega)
  omega

lemma overlap (hp : p.card = 2) (u : p ⊆ U) (w : p ⊆ W) (m : W.card ≤ k + 2) :
    (W \ U).card ≤ k := by
  have := glue_card u w
  rw [outside] at this
  omega

lemma Weak.no_short (a : Weak E) (s : Q ⊆ E) (n : Q.card = 6)
    (v : (verts Q).card ≤ 7) (u : p ∈ pairs (verts Q))
    (l : 1 ≤ i) (r : i ≤ 4) : ¬ Seen (E \ Q) i (i+2) p := by
  rintro ⟨R,m,k,t,w⟩
  obtain ⟨f,b⟩ := in_pairs.mp u
  have z := overlap b f w t
  by_cases c : i = 1
  · have cut := a.low _ (union_subset s (off m))
      (by rw [card_union_of_disjoint (fresh m)]; omega)
      (by rw [card_union_of_disjoint (fresh m)]; omega)
      (by rw [card_union_of_disjoint (fresh m)]; omega)
    rw [card_union_of_disjoint (fresh m),verts_union,outside] at cut
    omega
  obtain ⟨J,d,g⟩ := pick (show 2 ≤ R.card from by omega)
  have ex := a.two_out s n v (d.trans m) g
  have sub : verts J \ verts Q ⊆ verts R \ verts Q :=
    sdiff_subset_sdiff (verts_sub d) (Subset.refl _)
  have u₁ := card_le_card sub
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < p.card by omega)
  obtain ⟨T,k₁,k₂,w₁⟩ := (a.toFree.sub (off m)).omit_vertex (w hx) (f hx) 2 4 3
    (by omega) (by omega) (by omega) (by omega)
  exact w₁.not_ge (a.two_out s n v (k₁.trans m) k₂)

/-- Three sets, each of size at most two, cannot have their pairwise
unions of size at least four inside a set of size five. -/
lemma three_small (c : U.card ≤ 2) (d : V.card ≤ 2) (e' : W.card ≤ 2)
    (i : 4 ≤ (U ∪ V).card) (j : 4 ≤ (U ∪ W).card) (k : 4 ≤ (V ∪ W).card) :
    6 ≤ (U ∪ V ∪ W).card := by
  have := card_union_add_card_inter U W
  have := card_union_add_card_inter V W
  have := card_union_add_card_inter (U ∪ V) W
  have sub : (U ∪ V) ∩ W ⊆ (U ∩ W) ∪ (V ∩ W) := by
    intro t ht
    obtain ⟨h,g⟩ := mem_inter.mp ht
    rcases mem_union.mp h with h|h
    · exact mem_union_left _ (mem_inter.mpr ⟨h,g⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨h,g⟩)
  have := (card_le_card sub).trans (card_union_le _ _)
  omega

lemma Weak.no_six (a : Weak E) (s : Q ⊆ E) (n : Q.card = 6)
    (v : (verts Q).card ≤ 7) (u : p ∈ pairs (verts Q)) : ¬ Seen (E \ Q) 6 7 p := by
  rintro ⟨R,m,k,t,w⟩
  have z := overlap (in_pairs.mp u).2 (in_pairs.mp u).1 w (k:=5) t
  let A := R.filter fun e => (e \ verts Q).card ≤ 2
  have right (e) (h : e ∈ A) := (mem_filter.mp h).2
  have sub : A ⊆ R := filter_subset _ _
  have big (e) (he : e ∈ A) (f) (hf : f ∈ A) (ne : e ≠ f) :
      4 ≤ ((e \ verts Q) ∪ (f \ verts Q)).card := by
    have jm : ({e,f} : Finset (Finset X)) ⊆ R :=
      insert_subset (sub he) (singleton_subset_iff.mpr (sub hf))
    have h := a.two_out s n v (jm.trans m) (by simp [ne])
    rw [verts_pair,union_sdiff_distrib] at h
    exact h
  have small : A.card ≤ 2 := by
    by_contra! c
    obtain ⟨J,j,d⟩ := pick (show 3 ≤ A.card by omega)
    obtain ⟨e,f,g,h₁,h₂,h₃,rfl⟩ := card_eq_three.mp d
    have he := j (show e ∈ ({e,f,g} : Finset (Finset X)) by simp)
    have hf := j (show f ∈ ({e,f,g} : Finset (Finset X)) by simp)
    have hg := j (show g ∈ ({e,f,g} : Finset (Finset X)) by simp)
    have tri := three_small (right _ he) (right _ hf) (right _ hg) (big _ he _ hf h₁)
      (big _ he _ hg h₂) (big _ hf _ hg h₃)
    have one (e) (h : e ∈ A) : e \ verts Q ⊆ verts R \ verts Q :=
      sdiff_subset_sdiff (edge (sub h)) (Subset.refl _)
    have := card_le_card (union_subset (union_subset (one _ he) (one _ hf)) (one _ hg))
    omega
  have size := card_sdiff_add_card_eq_card sub
  obtain ⟨B,b,c⟩ := pick (show 4 ≤ (R \ A).card from by omega)
  have h : verts B ⊆ verts R \ verts Q := by
    apply biUnion_subset.mpr
    intro e he
    obtain ⟨er,ea⟩ := mem_sdiff.mp (b he)
    have g : ¬ (e \ verts Q).card ≤ 2 := fun x => ea (mem_filter.mpr ⟨er,x⟩)
    have ec := a.size _ (off m er)
    have eu := eq_of_subset_of_card_le (sdiff_subset : e \ verts Q ⊆ e) (by omega)
    change e ⊆ _
    exact eu ▸ sdiff_subset_sdiff (edge er) (Subset.refl (verts Q))
  have := card_le_card h
  have := a.low B ((off b).trans (off m)) (by omega) (by omega) (by omega)
  omega

lemma Weak.free_pairs (a : Weak E) (s : Q ⊆ E) (n : Q.card = 6)
    (v : (verts Q).card ≤ 7) (u : p ∈ pairs (verts Q)) : weight (E \ Q) p = 0 := by
  have g {i} := a.no_short s n v u (i:=i)
  apply weight_zero
  · exact not_or.mpr ⟨g (i:=4) (by decide) (by decide),a.no_six s n v u⟩
  · exact fun h => g (i:=1) (by decide) (by decide) ((a.toFree.sub sdiff_subset).seen_one h)
  · exact g (i:=2) (by decide) (by decide)
  · exact g (i:=3) (by decide) (by decide)

/-- Recover any deleted six-edge blocks using disjoint pairs. -/
theorem pay_six [Fintype X] (base : ∀ F : Finset (Finset X), Sparse F → Paid F)
    (a : Weak E) : Paid E := by
  classical
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    by_cases yes : ∀ Q ⊆ E, Q.card = 6 → 8 ≤ (verts Q).card
    · exact base E ⟨a,yes⟩
    push Not at yes
    obtain ⟨Q,s,n,b⟩ := yes
    have v : (verts Q).card ≤ 7 := by omega
    have u : (verts Q).card = 7 := le_antisymm v (a.six_bound s n)
    have ha := card_sdiff_add_card_eq_card s
    have g := ih (E \ Q) (show E \ Q ⊂ E from ⟨sdiff_subset,fun h => by have := card_le_card h; omega⟩)
      (a.sub sdiff_subset)
    refine recover_full (i:=0) s g (only_pairs (verts Q)) ?_ ?_ ?_
    · intro p m
      exact weight_full (Or.inl (Or.inr ⟨Q,s,n,v,(in_pairs.mp m).1⟩))
    · rw [sum_eq_zero (fun _ m => a.free_pairs s n v m)]
    · rw [pairs_size,u,n]
      decide

/-- In the presence of four edges on six vertices, adding r edges
requires r new vertices, and five when r is four. -/
structure Four (E Q : Finset (Finset X)) : Prop where
  sub : Q ⊆ E
  n : Q.card = 4
  v : (verts Q).card = 6

lemma Four.around (h : Four E Q) (a : Sparse E)
    (t : R ⊆ E \ Q) (b : R.card ≤ 3) :
    R.card ≤ (verts R \ verts Q).card := by
  have c := card_union_of_disjoint (fresh t)
  rw [h.n] at c
  have d := a.bound (union_subset h.sub (off t)) (by omega) (by omega)
  rw [verts_union,outside (verts Q),h.v] at d
  omega

lemma Four.ban (h : Four E Q) (a : Sparse E)
    (t : R ⊆ E \ Q) (b : R.card = 4) :
    4 < (verts R \ verts Q).card := by
  have d := a.ext h.sub (off t) (fresh t) (by rw [h.n,b])
  rw [h.v] at d
  omega

lemma Four.only (h : Four E Q) (a : Sparse E) (u : p ∈ pairs (verts Q))
    (t : R ⊆ E \ Q) (v : (verts R).card ≤ R.card + 2)
    (w : p ⊆ verts R) (b : R.card ≤ 3) :
    verts R ∩ verts Q = p ∧ (verts R \ verts Q).card = R.card := by
  obtain ⟨f,c⟩ := in_pairs.mp u
  have lo := h.around a t b
  have hi := overlap c f w v
  have := card_sdiff_add_card_inter (verts R) (verts Q)
  refine ⟨(eq_of_subset_of_card_le (subset_inter w f) (by omega)).symm,by omega⟩

lemma Four.no_prior (h : Four E Q) (a : Sparse E) (u : p ∈ pairs (verts Q)) :
    ¬ Strong (E \ Q) p := by
  rintro (⟨R,t,b,c,w⟩|⟨R,t,b,c,_⟩)
  · have := overlap (in_pairs.mp u).2 (in_pairs.mp u).1 w (k:=4) c
    have := h.ban a t b
    omega
  · have := a.six R (off t) b
    omega

lemma Four.covered_card (h : Four E Q) (a : Sparse E) :
    ((pairs (verts Q)) ∩ shadow (E \ Q)).card ≤ 3 := by
  let L := (E \ Q).filter fun e => (e \ verts Q).card ≤ 1
  have few : L.card ≤ 3 := by
    by_contra! bad
    obtain ⟨J,j,d⟩ := pick (show 4 ≤ L.card by omega)
    have large := h.ban a (j.trans (filter_subset _ _)) d
    have sub : verts J \ verts Q ⊆ J.biUnion (fun e => e \ verts Q) := by
      intro x hx
      obtain ⟨m,no⟩ := mem_sdiff.mp hx
      obtain ⟨e,me,xe⟩ := mem_biUnion.mp m
      exact mem_biUnion.mpr ⟨e,me,mem_sdiff.mpr ⟨xe,no⟩⟩
    have le := (card_le_card sub).trans card_biUnion_le
    have cap := tally J (fun e => (e \ verts Q).card) 1
      (fun _ m => (mem_filter.mp (j m)).2)
    omega
  have sub : (pairs (verts Q)) ∩ shadow (E \ Q) ⊆ L.image (fun e => e ∩ verts Q) := by
    intro p hp
    obtain ⟨pq,pc⟩ := mem_inter.mp hp
    obtain ⟨⟨e,m,w⟩,_⟩ := in_shadow.mp pc
    have u := h.only a pq (singleton_subset_iff.mpr m)
      (by rw [verts_one,a.size _ (mem_sdiff.mp m).1,card_singleton])
      (by rwa [verts_one]) (by simp)
    rw [verts_one,card_singleton] at u
    exact mem_image.mpr ⟨e,mem_filter.mpr ⟨m,u.2.le⟩,u.1⟩
  exact ((card_le_card sub).trans card_image_le).trans few

lemma Four.narrow (h : Four E Q) (a : Sparse E)
    (u : p ∈ pairs (verts Q)) (m : p ∉ shadow (E \ Q))
    (t : R ⊆ E \ Q) (b : R.card = 2) (v : (verts R).card ≤ 4) (w : p ⊆ verts R)
    (eR : e ∈ R) : e \ verts Q = verts R \ verts Q := by
  have d := h.only a u t (by omega) w (by omega)
  have r := edge eR
  have e3 := a.size _ (off t eR)
  have z := card_sdiff_add_card_inter e (verts Q)
  have sub : e ∩ verts Q ⊆ p := d.1 ▸ inter_subset_inter r (Subset.refl (verts Q))
  have small : (e ∩ verts Q).card < 2 := by
    by_contra! big
    have eq := eq_of_subset_of_card_le sub (by rw [(in_pairs.mp u).2]; exact big)
    have ep : p ⊆ e := by rw [← eq]; exact inter_subset_left
    exact m (in_shadow.mpr ⟨⟨e,t eR,ep⟩,(in_pairs.mp u).2⟩)
  exact eq_of_subset_of_card_le (sdiff_subset_sdiff r (Subset.refl _)) (by omega)

lemma Four.unique (h : Four E Q) (a : Sparse E)
    (u : p ∈ pairs (verts Q)) (m : p ∉ shadow (E \ Q)) (t : Seen (E \ Q) 2 4 p)
    (u' : q ∈ pairs (verts Q)) (m' : q ∉ shadow (E \ Q)) (t' : Seen (E \ Q) 2 4 q) :
    p = q := by
  obtain ⟨R,r,b,v,w⟩ := t
  obtain ⟨F,f,c,g,y⟩ := t'
  have e₁ := h.only a u r (by omega) w (by omega)
  have e₂ := h.only a u' f (by omega) y (by omega)
  have sub := union_subset r f
  have cap : (R ∪ F).card ≤ 3 := by
    by_contra! big
    have := card_union_le R F
    have bad := h.ban a sub (by omega)
    rw [verts_union,union_sdiff_distrib] at bad
    have := card_union_le (verts R \ verts Q) (verts F \ verts Q)
    omega
  have z := card_union_add_card_inter R F
  obtain ⟨e,me⟩ := card_pos.mp (show 0 < (R ∩ F).card by omega)
  have t₁ := h.narrow a u m r b v w (mem_inter.mp me).1
  have t₂ := h.narrow a u' m' f c g y (mem_inter.mp me).2
  have lim := h.around a sub cap
  rw [verts_union,union_sdiff_distrib,← t₁,← t₂,union_idempotent,t₁] at lim
  have q₁ := eq_of_subset_of_card_le (subset_union_left : R ⊆ R ∪ F) (by omega)
  have q₂ := eq_of_subset_of_card_le (subset_union_right : F ⊆ R ∪ F) (by omega)
  rw [← e₁.1,← e₂.1,q₁.trans q₂.symm]

lemma Four.no_bonus (h : Four E Q) (a : Sparse E)
    (v : ((pairs (verts Q)) ∩ shadow (E \ Q)).Nonempty)
    (u : p ∈ pairs (verts Q)) (m : p ∉ shadow (E \ Q)) :
    ¬ Seen (E \ Q) 3 5 p := by
  obtain ⟨q,mq⟩ := v
  obtain ⟨f,d⟩ := in_pairs.mp (mem_inter.mp mq).1
  obtain ⟨⟨e,me,b⟩,_⟩ := in_shadow.mp (mem_inter.mp mq).2
  have cap := overlap d f b (k:=1) (a.size e (mem_sdiff.mp me).1).le
  rintro ⟨R,r,c,i,k⟩
  have hit := h.only a u r (by omega) k (by omega)
  have away : e ∉ R := by
    intro z
    have qp : q ⊆ p := hit.1 ▸ subset_inter (b.trans (edge z)) f
    have eq := eq_of_subset_of_card_le qp (by rw [d,(in_pairs.mp u).2])
    exact m (eq ▸ (mem_inter.mp mq).2)
  have j := h.ban a (union_subset (singleton_subset_iff.mpr me) r)
    (by rw [singleton_union,card_insert_of_notMem away,c])
  rw [verts_union,verts_one,union_sdiff_distrib] at j
  have := card_union_le (e \ verts Q) (verts R \ verts Q)
  omega

lemma sum_flag {α : Type*} (T : Finset α) (f : α → Prop) [DecidablePred f] (m : ℕ) :
    (∑ p ∈ T, if f p then m else 0) = (T.filter f).card * m := by
  rw [← sum_filter,sum_const,Nat.nsmul_eq_mul]

/-- The old charge on the fifteen pairs is at most 51. We need only
52, since assigning twelve on each pair brings in 180. -/
lemma Four.old (h : Four E Q) (a : Sparse E) :
    (∑ p ∈ pairs (verts Q), weight (E \ Q) p) ≤ 51 := by
  classical
  let U := pairs (verts Q)
  let L := U ∩ shadow (E \ Q)
  let B := fun p => p ∉ shadow (E \ Q) ∧ Seen (E \ Q) 2 4 p
  let b : ℕ := if L.Nonempty then 0 else 3
  have t : (U.filter B).card ≤ 1 := by
    apply card_le_one.mpr
    intro p m q n
    obtain ⟨u,i,j⟩ := mem_filter.mp m
    obtain ⟨v,k,l⟩ := mem_filter.mp n
    exact h.unique a u i j v k l
  have bound (p) (u : p ∈ U) :
      weight (E \ Q) p ≤ (if p ∈ shadow (E \ Q) then 12 else 0) +
        (if B p then 6 else 0) + b := by
    by_cases m : p ∈ shadow (E \ Q)
    · rw [weight_full (Or.inr m),ite_eq_left m]
      omega
    have ns := h.no_prior a u
    have j : (if Seen (E \ Q) 3 5 p then 3 else 0) ≤ b := by
      by_cases ok : L.Nonempty
      · simp [b,ok,h.no_bonus a ok u m]
      simp [b,ok]
      split_ifs <;> omega
    simpa [weight,ns,m,B] using Nat.add_le_add_left j (if Seen (E \ Q) 2 4 p then 6 else 0)
  have est := sum_le_sum bound
  have l : U.filter (fun p => p ∈ shadow (E \ Q)) = L := by
    ext
    simp [L]
  have c : U.card = 15 := by
    unfold U
    rw [pairs_size,h.v]
    decide
  rw [sum_add_distrib,sum_add_distrib,sum_flag,sum_flag,l,sum_const,Nat.nsmul_eq_mul,c] at est
  change (∑ p ∈ U, weight (E \ Q) p) ≤ 51
  by_cases ok : L.Nonempty
  · have g : L.card ≤ 3 := h.covered_card a
    simp only [b,ite_eq_left ok] at est
    omega
  · have ce := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp ok)
    simp only [b,ite_eq_right ok] at est
    omega

theorem pay_four [Fintype X] (base : ∀ F : Finset (Finset X), Core F → Paid F)
    (a : Sparse E) : Paid E := by
  classical
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    by_cases yes : ∀ Q ⊆ E, Q.card = 4 → 7 ≤ (verts Q).card
    · exact base E ⟨a,yes⟩
    push Not at yes
    obtain ⟨Q,s,n,b⟩ := yes
    have t := a.bound s (by omega) (by omega)
    have h : Four E Q := ⟨s,n,by omega⟩
    have ha := card_sdiff_add_card_eq_card s
    have g := ih (E \ Q) ⟨sdiff_subset,fun z => by have := card_le_card z; omega⟩
      (a.sub sdiff_subset)
    refine recover_full s g (only_pairs (verts Q)) ?_ (h.old a) ?_
    · intro p m
      exact weight_full (Or.inl (Or.inl ⟨Q,s,n,h.v.le,(in_pairs.mp m).1⟩))
    · rw [pairs_size,h.v,n]
      decide

/-- Two triples using four vertices. -/
structure Diamond (A : Finset (Finset X)) : Prop where
  n : A.card = 2
  v : (verts A).card = 4

/-- Three triples using five vertices. -/
structure Triple (A : Finset (Finset X)) : Prop where
  n : A.card = 3
  v : (verts A).card = 5

lemma Diamond.seen (d : Diamond A) (m : p ∈ pairs (verts A)) : Seen A 2 4 p :=
  ⟨A,Subset.refl _,d.n,d.v.le,(in_pairs.mp m).1⟩

lemma Triple.seen (d : Triple A) (m : p ∈ pairs (verts A)) : Seen A 3 5 p :=
  ⟨A,Subset.refl _,d.n,d.v.le,(in_pairs.mp m).1⟩

lemma Core.no_four (a : Core E) (s : Q ⊆ E) (h : p.card = 2)
    (l : Seen Q i (i+2) p) (r : Seen (E \ Q) j (j+2) p) (k : i+j = 4) : False := by
  obtain ⟨A,g,n,f,u⟩ := l
  obtain ⟨B,t,m,y,w⟩ := r
  have d : Disjoint A B := (fresh t).mono_left g
  have c := a.four (A ∪ B) (union_subset (g.trans s) (off t))
    (by rw [card_union_of_disjoint d,n,m,k])
  rw [verts_union] at c
  have := glue_card u w
  omega

lemma Core.no_one (a : Core E) (s : Q ⊆ E) (t : p.card = 2)
    (w : Seen Q 3 5 p) : p ∉ shadow (E \ Q) :=
  fun m => a.no_four s t w ((a.toFree.sub sdiff_subset).seen_one m) (by decide)

lemma Core.no_two (a : Core E) (s : Q ⊆ E) (t : p.card = 2)
    (w : Seen Q 2 4 p) : ¬ Seen (E \ Q) 2 4 p :=
  fun m => a.no_four s t w m (by decide)

lemma Core.no_triple (a : Core E) (s : Q ⊆ E) (w : p ∈ shadow Q) :
    ¬ Seen (E \ Q) 3 5 p :=
  fun m => a.no_four s (only_shadow _ _ w) ((a.toFree.sub s).seen_one w) m (by decide)

lemma Core.no_five (a : Core E) (s : Q ⊆ E) (t : p.card = 2)
    (w : Seen Q 5 7 p) : ¬ Seen (E \ Q) 3 5 p := by
  rintro ⟨B,b,m,y,v⟩
  obtain ⟨A,g,n,f,u⟩ := w
  have := a.glue (g.trans s) (off b) ((fresh b).mono_left g) (by omega)
  have := glue_card u v
  omega

lemma Core.no_old (a : Core E) (s : Q ⊆ E) (m : p ∈ shadow Q)
    (l : p ∉ shadow (E \ Q)) (k : ¬ Seen (E \ Q) 2 4 p) :
    weight (E \ Q) p = 0 :=
  weight_zero ((a.sub sdiff_subset).ordinary p) l k (a.no_triple s m)

lemma pairs_inter (U V : Finset X) :
    pairs U ∩ pairs V = pairs (U ∩ V) := by
  ext t
  simp only [mem_inter,in_pairs,subset_inter_iff]
  tauto

lemma Diamond.cost (d : Diamond A) : (pairs (verts A)).card = 6 := by
  rw [pairs_size,d.v]
  decide

lemma Diamond.shadow_size (d : Diamond A) (a : Free A) : (shadow A).card = 5 := by
  obtain ⟨e,f,ne,rfl⟩ := card_eq_two.mp d.n
  have u := a.size _ (show e ∈ ({e,f} : Finset (Finset X)) by simp)
  have v := a.size _ (show f ∈ ({e,f} : Finset (Finset X)) by simp)
  have h := d.v
  rw [verts_pair] at h
  have := card_union_add_card_inter e f
  have j : (e ∩ f).card = 2 := by omega
  rw [show ({e,f} : Finset (Finset X)) = {e} ∪ {f} by simp,shadow_union,shadow_one,shadow_one]
  have b := card_union_add_card_inter (pairs e) (pairs f)
  rw [pairs_inter,pairs_size,pairs_size,pairs_size,j,u,v] at b
  change (pairs e ∪ pairs f).card + 1 = 3 + 3 at b
  omega

lemma Diamond.avoid (a : Core E) (s : A ⊆ E) (d : Diamond A) (t : B ⊆ E)
    (g : Diamond B) (u : Disjoint A B) : Disjoint (pairs (verts A)) (pairs (verts B)) := by
  apply disjoint_left.mpr
  intro p m n
  exact a.no_two s (in_pairs.mp m).2 (d.seen m) ((g.seen n).up (sub_off t u.symm))

lemma shadow_inside (s : A ⊆ Q) (u : p ∈ pairs (verts A)) : p ∈ pairs (verts Q) :=
  in_pairs.mpr ⟨(in_pairs.mp u).1.trans (verts_sub s),(in_pairs.mp u).2⟩

lemma raise_two (a : Core E) (s : Q ⊆ E) (t : p.card = 2)
    (l : p ∉ shadow (E \ Q)) (k : Seen Q 2 4 p) :
    weight (E \ Q) p + 6 ≤ weight E p := by
  have n := (a.sub (show E \ Q ⊆ E from sdiff_subset)).ordinary p
  have g := a.no_two s t k
  have b := k.up s
  have d : Seen (E \ Q) 3 5 p → Seen E 3 5 p := fun m => m.up sdiff_subset
  simp only [weight, ite_eq_right (not_or.mpr ⟨n,l⟩), ite_eq_right g, ite_eq_left b]
  by_cases m : Seen (E \ Q) 3 5 p
  · simp only [ite_eq_left m,ite_eq_left (d m)]
    split_ifs <;> omega
  · simp only [ite_eq_right m]
    split_ifs <;> omega

/-- Use every covered pair and, in addition, the missing pairs
seen by two-edge witnesses. -/
lemma Core.double_gain [Fintype X] (a : Core E) (s : Q ⊆ E) (b : Paid (E \ Q))
    (u : shadow Q ⊆ F) (l : PairsOnly F)
    (w : ∀ p ∈ F, Seen Q 2 4 p) (away : Disjoint F (shadow (E \ Q)))
    (profit : 32 * Q.card ≤ (F.card + (shadow Q).card) * 6) : Paid E := by
  refine recover_marks (G:=F \ shadow Q) (i:=0) (j:=6) s b (only_shadow Q) (l.sub sdiff_subset)
    sdiff_disjoint.symm ?_ ?_ ?_ ?_
  · exact fun p m => weight_full (Or.inr (shadow_mono s m))
  · rw [sum_eq_zero]
    intro p m
    exact a.no_old s m (disjoint_left.mp away (u m))
      (a.no_two s (only_shadow _ _ m) (w _ (u m)))
  · intro p m
    have y := (mem_sdiff.mp m).1
    exact raise_two a s (l _ y) (disjoint_left.mp away y) (w _ y)
  · have := card_sdiff_add_card_eq_card u
    omega

lemma Core.peel_diamond [Fintype X] (a : Core E) (s : Q ⊆ E) (b : Paid (E \ Q))
    (d : Diamond Q) (away : Disjoint (pairs (verts Q)) (shadow (E \ Q))) : Paid E := by
  apply a.double_gain s b shadow_sub (only_pairs _) (fun _ m => d.seen m) away
  rw [d.n,d.cost,d.shadow_size (a.toFree.sub s)]
  decide

lemma united (a : Sparse E) (d : Diamond A) (g : Diamond B)
    (s : A ∪ B ⊆ E) (eq : (A ∪ B).card = 3) : Triple (A ∪ B) ∧
    (verts A ∩ verts B).card = 3 := by
  have m := a.bound s (by omega) (by omega)
  have r := card_union_add_card_inter A B
  rw [d.n,g.n] at r
  obtain ⟨e,me⟩ := card_pos.mp (show 0 < (A ∩ B).card by omega)
  have em := mem_inter.mp me
  have ne := a.size e (s (mem_union_left _ em.1))
  have sub := card_le_card (subset_inter (edge em.1) (edge em.2))
  have c := card_union_add_card_inter (verts A) (verts B)
  rw [d.v,g.v] at c
  rw [verts_union] at m
  exact ⟨⟨eq,by rw [verts_union]; omega⟩,by omega⟩

lemma Core.connected [Fintype X] (a : Core E) (d : Diamond A) (g : Diamond B)
    (s : A ∪ B ⊆ E) (eq : (A ∪ B).card = 3) (b : Paid (E \ (A ∪ B))) :
    Paid E := by
  obtain ⟨t,v⟩ := united a.toSparse d g s eq
  let L := pairs (verts A) ∪ pairs (verts B)
  have u : shadow (A ∪ B) ⊆ L := by
    rw [shadow_union]
    exact union_subset_union shadow_sub shadow_sub
  have w (p) (m : p ∈ L) : Seen (A ∪ B) 2 4 p := by
    rcases mem_union.mp m with h|h
    · exact (d.seen h).up subset_union_left
    · exact (g.seen h).up subset_union_right
  have l : PairsOnly L := (only_pairs _).merge (only_pairs _)
  apply a.double_gain s b u l w
  · apply disjoint_left.mpr
    intro p m
    apply a.no_one s (l _ m)
    apply t.seen
    rcases mem_union.mp m with h|h
    · exact shadow_inside subset_union_left h
    · exact shadow_inside subset_union_right h
  · have c := card_union_add_card_inter (pairs (verts A)) (pairs (verts B))
    have ix : (pairs (verts A) ∩ pairs (verts B)).card = 3 := by
      rw [pairs_inter,pairs_size,v]
      decide
    rw [ix,d.cost,g.cost] at c
    have h := card_union_add_card_inter (shadow A) (shadow B)
    rw [d.shadow_size (a.toFree.sub (subset_union_left.trans s)),
      g.shadow_size (a.toFree.sub (subset_union_right.trans s))] at h
    have e : (shadow A ∩ shadow B).card ≤ 3 :=
      (card_le_card (inter_subset_inter shadow_sub shadow_sub)).trans ix.le
    unfold L
    rw [shadow_union]
    omega

lemma Free.two (a : Free E) (s : e ∈ E) (t : f ∈ E)
    (ne : e ≠ f) (l : p ⊆ e) (r : p ⊆ f) (n : p.card = 2) :
    Diamond {e,f} := by
  have h := glue_card l r
  rw [n,a.size _ s,a.size _ t] at h
  have z : ({e,f} : Finset (Finset X)).card = 2 := by simp [ne]
  have v := a.pair (insert_subset s (singleton_subset_iff.mpr t)) z
  rw [verts_pair] at v
  exact ⟨z,by rw [verts_pair]; omega⟩

/-- No two different diamonds have exactly one common edge. -/
def Separate (E : Finset (Finset X)) : Prop :=
  ∀ A ⊆ E, ∀ B ⊆ E, Diamond A → Diamond B → (A ∪ B).card ≠ 3

lemma Separate.clean (z : Separate E) (a : Free E) (d : Diamond A) (s : A ⊆ E)
    (h : e ∈ E \ A) : Disjoint (shadow A) (pairs e) := by
  apply disjoint_left.mpr
  intro p m n
  obtain ⟨⟨f,j,k⟩,pn⟩ := in_shadow.mp m
  obtain ⟨me,ne⟩ := mem_sdiff.mp h
  have df : e ≠ f := by rintro rfl; contradiction
  have t := a.two me (s j) df (in_pairs.mp n).1 k pn
  apply z A s {e,f} (insert_subset me (singleton_subset_iff.mpr (s j))) d t
  have u : A ∪ {e,f} = insert e A := by
    ext x
    simp only [mem_union,mem_insert,mem_singleton]
    grind
  rw [u,card_insert_of_notMem ne,d.n]

lemma Separate.miss (z : Separate E) (a : Free E) (d : Diamond A) (s : A ⊆ E) :
    Disjoint (shadow A) (shadow (E \ A)) := by
  apply disjoint_left.mpr
  intro p m n
  obtain ⟨e,u,v⟩ := mem_biUnion.mp n
  exact disjoint_left.mp (z.clean a d s u) m v

/-- A central edge through a pair witnessed by a diamond. -/
structure Arm (E A : Finset (Finset X)) (e p : Finset X) : Prop where
  d : Diamond A
  sub : A ⊆ E
  out : e ∈ E \ A
  point : p ∈ pairs e
  touch : p ⊆ verts A

lemma Arm.mem (r : Arm E A e p) : e ∈ E := (mem_sdiff.mp r.out).1

lemma Arm.inner (r : Arm E A e p) : p ∈ pairs (verts A) :=
  in_pairs.mpr ⟨r.touch,(in_pairs.mp r.point).2⟩

lemma Arm.whole (r : Arm E A e p) : insert e A ⊆ E := insert_subset r.mem r.sub

lemma Arm.triple (r : Arm E A e p) (a : Sparse E) : Triple (insert e A) := by
  have n : (insert e A).card = 3 := by rw [card_insert_of_notMem (mem_sdiff.mp r.out).2,r.d.n]
  have m := a.bound r.whole (by omega) (by omega)
  have w := glue_card (in_pairs.mp r.point).1 r.touch
  rw [a.size _ r.mem,r.d.v,(in_pairs.mp r.point).2] at w
  refine ⟨n,le_antisymm ?_ (by omega)⟩
  rw [← singleton_union,verts_union,verts_one]
  omega

lemma Arm.shadow_size (r : Arm E A e p) (a : Free E) (z : Separate E) :
    (shadow (insert e A)).card = 8 := by
  rw [← singleton_union,shadow_union,shadow_one,
    card_union_of_disjoint (z.clean a r.d r.sub r.out).symm,
    pairs_size,a.size _ r.mem,r.d.shadow_size (a.sub r.sub)]
  decide

/-- A three-edge arm already covers eight pairs. It can be removed
unless another diamond reaches the central edge. -/
lemma Arm.single [Fintype X] (r : Arm E A e p) (z : Separate E) (a : Core E)
    (b : Paid (E \ insert e A))
    (alone : ∀ q ∈ pairs e, ¬ Seen (E \ insert e A) 2 4 q) : Paid E := by
  have t := r.triple a.toSparse
  refine recover_full (i:=0) r.whole b (only_shadow (insert e A)) ?_ ?_ ?_
  · exact fun _ m => weight_full (Or.inr (shadow_mono r.whole m))
  · rw [sum_eq_zero]
    intro q m
    have l := only_shadow _ _ m
    apply a.no_old r.whole m (a.no_one r.whole l (t.seen (shadow_sub m)))
    rw [← singleton_union,shadow_union,shadow_one] at m
    rcases mem_union.mp m with u|u
    · exact alone q u
    · exact a.no_two r.whole l ((r.d.seen (shadow_sub u)).up (subset_insert _ _))
  · rw [r.shadow_size a.toFree z,t.n]

lemma Arm.join (r : Arm E A e p) (a : Free E) (m : q ∈ pairs e)
    (t : Seen (E \ insert e A) 2 4 q) :
    ∃ B, Arm E B e q ∧ Disjoint A B := by
  obtain ⟨B,b,n,v,w⟩ := t
  have d : Diamond B := ⟨n,le_antisymm v (a.pair (off b) n)⟩
  have ex : e ∉ B := fun h => (mem_sdiff.mp (b h)).2 (mem_insert_self _ _)
  exact ⟨B,⟨d,off b,mem_sdiff.mpr ⟨r.mem,ex⟩,m,w⟩,
    (fresh b).mono_left (subset_insert _ _)⟩

/-- The pairs on five vertices that the arm does not cover. -/
def gap (e : Finset X) (A : Finset (Finset X)) :=
  pairs (verts (insert e A)) \ shadow (insert e A)

lemma Arm.gap_size (r : Arm E A e p) (z : Separate E) (a : Core E) : (gap e A).card = 2 := by
  have h := card_sdiff_add_card_eq_card
    (shadow_sub : shadow (insert e A) ⊆ pairs (verts (insert e A)))
  rw [r.shadow_size a.toFree z,pairs_size,(r.triple a.toSparse).v] at h
  unfold gap
  change _ + 8 = 10 at h
  omega

lemma Arm.gap_uncovered (r : Arm E A e p) (a : Core E) (m : q ∈ gap e A) :
    q ∉ shadow E := by
  obtain ⟨u,v⟩ := mem_sdiff.mp m
  have no := a.no_one r.whole (in_pairs.mp u).2 ((r.triple a.toSparse).seen u)
  have all := congrArg shadow (sdiff_union_of_subset r.whole)
  rw [shadow_union] at all
  rw [← all]
  exact fun t => (mem_union.mp t).elim no v

lemma Arm.bonus (r : Arm E A e p) (a : Core E) (s : F ⊆ E)
    (h : insert e A ⊆ F) (c : F.card = 5) (v : (verts F).card ≤ 7)
    (m : q ∈ gap e A) : weight (E \ F) q + 3 ≤ weight E q := by
  have u := (mem_sdiff.mp m).1
  have f : Seen F 5 7 q := ⟨F,Subset.refl _,c,v,(in_pairs.mp u).1.trans (verts_sub h)⟩
  apply weight_fresh_three sdiff_subset ((a.sub sdiff_subset).ordinary q)
  · exact fun k => r.gap_uncovered a m (shadow_mono sdiff_subset k)
  · exact a.no_five s (in_pairs.mp u).2 f
  · exact ((r.triple a.toSparse).seen u).up r.whole

lemma Arm.five (r : Arm E A e p) (l : Arm E B e q) (d : Disjoint A B) :
    (insert e (A ∪ B)).card = 5 := by
  have u : e ∉ A ∪ B := fun h => (mem_union.mp h).elim
    (mem_sdiff.mp r.out).2 (mem_sdiff.mp l.out).2
  rw [card_insert_of_notMem u,card_union_of_disjoint d,r.d.n,l.d.n]

lemma Arm.all (r : Arm E A e p) (l : Arm E B e q) : insert e (A ∪ B) ⊆ E :=
  insert_subset r.mem (union_subset r.sub l.sub)

lemma Arm.shape (r : Arm E A e p) (l : Arm E B e q) (a : Sparse E) (d : Disjoint A B) :
    (verts (insert e (A ∪ B))).card ≤ 7 ∧
      verts (insert e A) ∩ verts (insert e B) = e := by
  have k := r.five l d
  have h := a.bound (r.all l) (by omega) (by omega)
  rw [k] at h
  have sub : e ⊆ verts (insert e A) ∩ verts (insert e B) :=
    subset_inter (edge (mem_insert_self _ _)) (edge (mem_insert_self _ _))
  have z := card_le_card sub
  have w := a.size _ r.mem
  have t := card_union_add_card_inter (verts (insert e A)) (verts (insert e B))
  have eq : insert e A ∪ insert e B = insert e (A ∪ B) := by ext; simp
  rw [← verts_union,eq,(r.triple a).v,(l.triple a).v] at t
  exact ⟨by omega,eq_of_subset_of_card_le sub (by omega) |>.symm⟩

lemma Arm.separate_gaps (r : Arm E A e p) (l : Arm E B e q) (a : Core E) (d : Disjoint A B) :
    Disjoint (gap e A) (gap e B) := by
  apply disjoint_left.mpr
  intro t h k
  have x := in_pairs.mp (mem_sdiff.mp h).1
  have y := in_pairs.mp (mem_sdiff.mp k).1
  have u : t ⊆ e := by
    rw [← (r.shape l a.toSparse d).2]
    exact subset_inter x.1 y.1
  exact r.gap_uncovered a h (in_shadow.mpr ⟨⟨e,r.mem,u⟩,x.2⟩)

lemma Arm.five_shadow (r : Arm E A e p) (l : Arm E B e q) (z : Separate E)
    (a : Core E) (d : Disjoint A B) :
    (shadow (insert e (A ∪ B))).card = 13 := by
  have u := z.clean a.toFree r.d r.sub r.out
  have v := z.clean a.toFree l.d l.sub l.out
  have diff := (r.d.avoid a r.sub l.sub l.d d).mono shadow_sub shadow_sub
  have sep : Disjoint (pairs e) (shadow A ∪ shadow B) := by
    apply disjoint_left.mpr
    intro t h k
    exact (mem_union.mp k).elim (fun m => disjoint_left.mp u m h)
      (fun m => disjoint_left.mp v m h)
  rw [← singleton_union,shadow_union,shadow_one,shadow_union,card_union_of_disjoint sep,
    card_union_of_disjoint diff,pairs_size,a.size _ r.mem,
    r.d.shadow_size (a.toFree.sub r.sub),l.d.shadow_size (a.toFree.sub l.sub)]
  decide

lemma Arm.zero (r : Arm E A e p) (a : Core E) (s : F ⊆ E) (sub : insert e A ⊆ F)
    (t : q ∈ pairs (verts A)) (m : q ∈ shadow F) : weight (E \ F) q = 0 := by
  have k := (subset_insert e A).trans sub
  have n := (in_pairs.mp t).2
  have u := (r.triple a.toSparse).seen (shadow_inside (subset_insert e A) t)
  exact a.no_old s m (a.no_one s n (u.up sub)) (a.no_two s n ((r.d.seen t).up k))

lemma Arm.at_most (r : Arm E A e p) (a : Core E) (s : F ⊆ E) (sub : insert e A ⊆ F)
    (t : q ∈ pairs e) : weight (E \ F) q ≤ 6 := by
  have u := in_pairs.mp t
  have k : q ∈ pairs (verts (insert e A)) :=
    in_pairs.mpr ⟨u.1.trans (edge (mem_insert_self _ _)),u.2⟩
  have v := a.no_one s u.2 (((r.triple a.toSparse).seen k).up sub)
  have m := a.no_triple s (show q ∈ shadow F from
    in_shadow.mpr ⟨⟨e,sub (mem_insert_self _ _),u.1⟩,u.2⟩)
  have g := (a.sub (show E \ F ⊆ E from sdiff_subset)).ordinary q
  simp [weight,v,m,g]
  split_ifs <;> omega

/-- At most the third pair of the central edge can carry any old charge. -/
lemma Arm.former (r : Arm E A e p) (l : Arm E B e q) (a : Core E) (d : Disjoint A B) :
    (∑ t ∈ shadow (insert e (A ∪ B)), weight (E \ insert e (A ∪ B)) t) ≤ 6 := by
  let F := insert e (A ∪ B)
  have u : insert e A ⊆ F := insert_subset (mem_insert_self _ _)
    (subset_union_left.trans (subset_insert _ _))
  have v : insert e B ⊆ F := insert_subset (mem_insert_self _ _)
    (subset_union_right.trans (subset_insert _ _))
  have ne : p ≠ q := fun h =>
    disjoint_left.mp (r.d.avoid a r.sub l.sub l.d d) r.inner (h.symm ▸ l.inner)
  let L := pairs e \ {p,q}
  have size : L.card = 1 := by
    have w := card_sdiff_add_card_eq_card (insert_subset r.point (singleton_subset_iff.mpr l.point))
    rw [pairs_size,a.size _ r.mem,card_insert_of_notMem (by simpa using ne),card_singleton] at w
    change L.card + (1 + 1) = 3 at w
    omega
  have sub : L ⊆ shadow F := by
    intro t h
    have k := in_pairs.mp (mem_sdiff.mp h).1
    exact in_shadow.mpr ⟨⟨e,mem_insert_self _ _,k.1⟩,k.2⟩
  have eq : (∑ t ∈ L, weight (E \ F) t) = ∑ t ∈ shadow F, weight (E \ F) t := by
    apply sum_subset sub
    intro t h notL
    have old := h
    unfold F at h
    rw [← singleton_union,shadow_union,shadow_one,shadow_union] at h
    rcases mem_union.mp h with m|m
    · have w : t ∈ ({p,q} : Finset (Finset X)) := by
        by_contra no
        exact notL (mem_sdiff.mpr ⟨m,no⟩)
      simp only [mem_insert,mem_singleton] at w
      rcases w with rfl|rfl
      · exact r.zero a (r.all l) u r.inner old
      · exact l.zero a (r.all l) v l.inner old
    · rcases mem_union.mp m with o|o
      · exact r.zero a (r.all l) u (shadow_sub o) old
      · exact l.zero a (r.all l) v (shadow_sub o) old
  have sum := tally L (weight (E \ F)) 6
    (fun _ m => r.at_most a (r.all l) u (mem_sdiff.mp m).1)
  rw [eq,size] at sum
  exact sum

lemma Arm.double [Fintype X] (r : Arm E A e p) (l : Arm E B e q)
    (z : Separate E) (a : Core E) (d : Disjoint A B)
    (b : Paid (E \ insert e (A ∪ B))) : Paid E := by
  have u : insert e A ⊆ insert e (A ∪ B) := insert_subset (mem_insert_self _ _)
    (subset_union_left.trans (subset_insert _ _))
  have v : insert e B ⊆ insert e (A ∪ B) := insert_subset (mem_insert_self _ _)
    (subset_union_right.trans (subset_insert _ _))
  have gaps (Q : Finset (Finset X)) : PairsOnly (gap e Q) := (only_pairs _).sub sdiff_subset
  have s := r.all l
  have n := r.five l d
  have h := (r.shape l a.toSparse d).1
  refine recover_marks (j:=3) s b (only_shadow _) ((gaps A).merge (gaps B)) ?_ ?_
    (r.former l a d) ?_ ?_
  · apply disjoint_left.mpr
    intro t hit m
    exact (mem_union.mp m).elim
      (fun t => r.gap_uncovered a t (shadow_mono s hit))
      (fun t => l.gap_uncovered a t (shadow_mono s hit))
  · exact fun _ m => weight_full (Or.inr (shadow_mono s m))
  · intro t m
    rcases mem_union.mp m with w|w
    · exact r.bonus a s u n h w
    · exact l.bonus a s v n h w
  · rw [n,r.five_shadow l z a d,card_union_of_disjoint (r.separate_gaps l a d),
      r.gap_size z a,l.gap_size z a]
    decide

lemma Free.read_diamond (a : Free E) (s : F ⊆ E) (w : Seen F 2 4 p) :
    ∃ A ⊆ F, Diamond A ∧ p ⊆ verts A := by
  obtain ⟨A,g,n,v,t⟩ := w
  exact ⟨A,g,⟨n,le_antisymm v (a.pair (g.trans s) n)⟩,t⟩

lemma Core.no_diamond [Fintype X] (a : Core E)
    (none : ∀ A ⊆ E, ¬ Diamond A) (h : e ∈ E) (b : Paid (E \ {e})) : Paid E := by
  have s := singleton_subset_iff.mpr h
  refine recover_full (i:=0) s b (only_shadow {e}) ?_ ?_ ?_
  · exact fun _ m => weight_full (Or.inr (shadow_mono s m))
  · rw [sum_eq_zero]
    intro p m
    apply a.no_old s m
    · rw [shadow_one] at m
      intro u
      obtain ⟨⟨f,t,v⟩,n⟩ := in_shadow.mp u
      obtain ⟨r,j⟩ := mem_sdiff.mp t
      have ne : f ≠ e := fun w => j (mem_singleton.mpr w)
      exact none {f,e} (insert_subset r s) (a.two r h ne v (in_pairs.mp m).1 n)
    · intro w
      obtain ⟨A,k,g,_⟩ := a.read_diamond sdiff_subset w
      exact none A (off k) g
  · rw [shadow_one,pairs_size,a.size _ h,card_singleton]
    decide

/-- Local induction. An overlapping pair of diamonds is removed first.
With separate diamonds we restore either a diamond, a three-edge arm,
or two arms sharing a central edge. -/
theorem pay_core [Fintype X] (a : Core E) : Paid E := by
  classical
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    have down (Q) (s : Q ⊆ E) (pos : 0 < Q.card) : Paid (E \ Q) := by
      have := card_sdiff_add_card_eq_card s
      exact ih (E \ Q) ⟨sdiff_subset,fun t => by have := card_le_card t; omega⟩
        (a.sub sdiff_subset)
    by_cases z : Separate E
    swap
    · unfold Separate at z
      push Not at z
      obtain ⟨A,u,B,v,d,g,n⟩ := z
      have s := union_subset u v
      exact a.connected d g s n (down _ s (by omega))
    by_cases none : ∀ A ⊆ E, ¬ Diamond A
    · rcases E.eq_empty_or_nonempty with rfl|⟨e,m⟩
      · simp [Paid]
      exact a.no_diamond none m (down _ (singleton_subset_iff.mpr m) (by simp))
    push Not at none
    obtain ⟨A,s,d⟩ := none
    by_cases away : Disjoint (pairs (verts A)) (shadow (E \ A))
    · exact a.peel_diamond s (down _ s (by rw [d.n]; decide)) d away
    obtain ⟨p,h,m⟩ := not_disjoint_iff.mp away
    obtain ⟨⟨e,t,u⟩,n⟩ := in_shadow.mp m
    have r : Arm E A e p := ⟨d,s,t,in_pairs.mpr ⟨u,n⟩,(in_pairs.mp h).1⟩
    by_cases l : ∀ q ∈ pairs e, ¬ Seen (E \ insert e A) 2 4 q
    · exact r.single z a (down _ r.whole (by rw [(r.triple a.toSparse).n]; decide)) l
    push Not at l
    obtain ⟨q,pq,y⟩ := l
    obtain ⟨B,k,b⟩ := r.join a.toFree pq y
    exact r.double k z a b (down _ (r.all k) (by rw [r.five k b]; decide))

/-- Each size-j subfamily (apart from j=6) spans at least j+2
vertices up to j=7, and eight edges span at least eleven. -/
theorem weak_bound [Fintype X] (a : Weak E) :
    16 * E.card ≤ 3 * (Fintype.card X * (Fintype.card X - 1)) := by
  have b := pay_six (fun _ t => pay_four (fun _ u => pay_core u) t) a
  have h := tally (pairs (univ : Finset X)) (weight E) 12 (fun p _ => weight_le E p)
  unfold Paid total at b
  rw [pairs_size,card_univ,Nat.choose_two_right] at h
  omega

/-- A finite estimate for every (10,8)-free triple system. -/
theorem finite_bound [Fintype X] (a : Free E) :
    16 * E.card ≤ 3 * (Fintype.card X * (Fintype.card X - 1)) + 352 * Fintype.card X := by
  obtain ⟨F,_,c,h⟩ := clean_up a
  have := weak_bound h
  omega

end EightTriples
