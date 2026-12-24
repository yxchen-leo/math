module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Tactic.Choose
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Push

/-!
# Endpoints of optimal covers by Berge paths

In a family of labelled finite sets a path uses a distinct label to join each
successive pair. Different labels may represent the same set. We minimize
the number of paths covering all points and, at equality, maximize the
number of distinct endpoints.

For sets of size at most three, `Best.sparse` bounds the weights on every
subset of the endpoints. The bound counts each triple with multiplicity,
and counts a given double trace once. The set `pool` consists of points
which can be singleton paths while keeping the optimum and the endpoint set.
Subtracting these points gives the obstruction in `Best.score`.

Motivated by Lavrov and Vandenbussche (arXiv:2310.05248). The exchanges
and counting are inspired by dzako's reduction in lefttosolve2/open-math-agents
PR #338360. Fixing the whole endpoint set allows all interchangeable
singletons to be counted at once.
-/

@[expose] public section

open Finset

namespace BergeEnds

variable {X : Type*} {Y : Type*} [DecidableEq X] [DecidableEq Y] {N : Y → Finset X}

section

/-- A nonempty path with point set V and label set L. Each join consumes
one new label. Neither points nor labels may be repeated. -/
inductive Chain (N : Y → Finset X) : X → X → Finset X → Finset Y → Prop where
  | pt (a : X) : Chain N a a {a} ∅
  | link {a b c d : X} {A B : Finset X} {D E : Finset Y} {y : Y}
      (p : Chain N a b A D) (q : Chain N c d B E)
      (v : Disjoint A B) (w : Disjoint D E) (hd : y ∉ D) (he : y ∉ E)
      (hb : b ∈ N y) (hc : c ∈ N y) :
      Chain N a d (A ∪ B) (insert y (D ∪ E))

namespace Chain

variable {a b : X} {V : Finset X} {L : Finset Y}

lemma ends (p : Chain N a b V L) : a ∈ V ∧ b ∈ V := by
  induction p with
  | pt => simp
  | link _ _ _ _ _ _ _ _ ih jh => exact ⟨mem_union_left _ ih.1, mem_union_right _ jh.2⟩

lemma rev (p : Chain N a b V L) : Chain N b a V L := by
  induction p with
  | pt => exact .pt _
  | @link a b c d A B D E y _ _ v w hd he hb hc ih jh =>
    rw [union_comm A B, union_comm D E]
    exact .link jh ih v.symm w.symm he hd hc hb

lemma size (p : Chain N a b V L) : V.card = L.card + 1 := by
  induction p with
  | pt => simp
  | link _ _ v w hd he _ _ ih jh =>
    rw [card_union_of_disjoint v, card_insert_of_notMem (by simp [hd,he]),
      card_union_of_disjoint w, ih, jh]
    omega

lemma eq_ends (p : Chain N a b V L) (h : a = b) : V = {a} ∧ L = ∅ := by
  cases p with
  | pt => simp
  | link p q v _ _ _ _ _ =>
    exact (disjoint_left.mp v p.ends.1 (h.symm ▸ q.ends.2)).elim

end Chain

end

section

namespace Chain

variable {a b : X} {V : Finset X} {L : Finset Y}

lemma cut (p : Chain N a b V L) {z : Y} (hz : z ∈ L) :
    ∃ (s t : X) (A B : Finset X) (D E : Finset Y),
      Chain N a s A D ∧ Chain N t b B E ∧
      Disjoint A B ∧ Disjoint D E ∧ z ∉ D ∧ z ∉ E ∧
      s ∈ N z ∧ t ∈ N z ∧ V = A ∪ B ∧ L = insert z (D ∪ E) := by
  induction p with
  | pt => simp at hz
  | @link a b c d A B D E y p q v w hd he hb hc ih jh =>
    rcases mem_insert.mp hz with rfl | h
    · exact ⟨b,c,A,B,D,E,p,q,v,w,hd,he,hb,hc,rfl,rfl⟩
    have ne : z ≠ y := by
      intro hzy
      subst z
      simp [hd,he] at h
    rcases mem_union.mp h with l | l
    · have out := disjoint_left.mp w l
      obtain ⟨s,t,A₁,A₂,D₁,D₂,u,u',va,wa,z1,z2,hs,ht,rfl,rfl⟩ := ih l
      obtain ⟨v1,v2⟩ := disjoint_union_left.mp v
      obtain ⟨_,ww⟩ := disjoint_insert_left.mp w
      obtain ⟨w1,w2⟩ := disjoint_union_left.mp ww
      have hn : y ∉ D₁ ∪ D₂ := fun h => hd (mem_insert_of_mem h)
      have hn1 : y ∉ D₁ := fun h => hn (mem_union_left _ h)
      have hn2 : y ∉ D₂ := fun h => hn (mem_union_right _ h)
      refine ⟨s,t,A₁,A₂ ∪ B,D₁,insert y (D₂ ∪ E),u,
        .link u' q v2 w2 hn2 he hb hc,disjoint_union_right.mpr ⟨va,v1⟩,
        disjoint_insert_right.mpr ⟨hn1,disjoint_union_right.mpr ⟨wa,w1⟩⟩,
        z1,by simp [ne,z2,out],hs,ht,union_assoc ..,?_⟩
      ext
      simp only [mem_insert,mem_union]
      grind
    · have out := disjoint_left.mp w.symm l
      obtain ⟨s,t,B₁,B₂,E₁,E₂,u,u',vb,wb,z1,z2,hs,ht,rfl,rfl⟩ := jh l
      obtain ⟨v1,v2⟩ := disjoint_union_right.mp v
      obtain ⟨_,ww⟩ := disjoint_insert_right.mp w
      obtain ⟨w1,w2⟩ := disjoint_union_right.mp ww
      have hn : y ∉ E₁ ∪ E₂ := fun h => he (mem_insert_of_mem h)
      have hn1 : y ∉ E₁ := fun h => hn (mem_union_left _ h)
      have hn2 : y ∉ E₂ := fun h => hn (mem_union_right _ h)
      refine ⟨s,t,A ∪ B₁,B₂,insert y (D ∪ E₁),E₂,
        .link p u v1 w1 hd hn1 hb hc,u',disjoint_union_left.mpr ⟨v2,vb⟩,
        disjoint_insert_left.mpr ⟨hn2,disjoint_union_left.mpr ⟨w2,wb⟩⟩,
        by simp [ne,z1,out],z2,hs,ht,(union_assoc ..).symm,?_⟩
      ext
      simp only [mem_insert,mem_union]
      grind

end Chain

/-- A tile records two ends and the support on each side. A witness
for its validity supplies the order of traversal. -/
structure Tile (X : Type*) (Y : Type*) where
  a : X
  b : X
  V : Finset X
  L : Finset Y
  deriving DecidableEq

namespace Tile

variable {P Q : Tile X Y} {x : X}

def Good (N : Y → Finset X) (P : Tile X Y) : Prop := Chain N P.a P.b P.V P.L

def T (P : Tile X Y) : Finset X := {P.a,P.b}

def Sep (P Q : Tile X Y) : Prop := Disjoint P.V Q.V ∧ Disjoint P.L Q.L

omit [DecidableEq X] [DecidableEq Y] in
lemma Sep.symm (h : P.Sep Q) : Q.Sep P := ⟨h.1.symm,h.2.symm⟩

omit [DecidableEq Y] in
lemma mem_T : x ∈ P.T ↔ x = P.a ∨ x = P.b := by simp [T]

lemma Good.ends (p : P.Good N) : P.T ⊆ P.V := by
  intro x h
  rcases mem_T.mp h with rfl | rfl
  · exact Chain.ends p |>.1
  · exact Chain.ends p |>.2

lemma Good.first (p : P.Good N) : P.a ∈ P.V := (Chain.ends p).1

lemma Good.last (p : P.Good N) : P.b ∈ P.V := (Chain.ends p).2

lemma Good.turn (p : P.Good N) (h : x ∈ P.T) :
    ∃ a, Chain N a x P.V P.L := by
  rcases mem_T.mp h with rfl | rfl
  · exact ⟨_,Chain.rev p⟩
  · exact ⟨_,p⟩

lemma Good.single (p : P.Good N) (h : P.a = P.b) :
    P.V = {P.a} ∧ P.L = ∅ := Chain.eq_ends p h

lemma Good.ne (p : P.Good N) (h : P.Sep Q) : P ≠ Q := by
  rintro rfl
  exact disjoint_left.mp h.1 p.first p.first

end Tile

variable {F : Finset (Tile X Y)} {P Q : Tile X Y}

structure Pack (N : Y → Finset X) (F : Finset (Tile X Y)) : Prop where
  paths : ∀ P ∈ F, P.Good N
  sep : ∀ P ∈ F, ∀ Q ∈ F, P ≠ Q → P.Sep Q

def tips (F : Finset (Tile X Y)) : Finset X := F.biUnion Tile.T

def points (F : Finset (Tile X Y)) : Finset X := F.biUnion Tile.V

def labels (F : Finset (Tile X Y)) : Finset Y := F.biUnion Tile.L

omit [DecidableEq Y] in
lemma tips_mem {x : X} : x ∈ tips F ↔ ∃ P ∈ F, x ∈ P.T := mem_biUnion

omit [DecidableEq Y] in
lemma points_mem {x : X} : x ∈ points F ↔ ∃ P ∈ F, x ∈ P.V := mem_biUnion

omit [DecidableEq X] in
lemma labels_mem {y : Y} : y ∈ labels F ↔ ∃ P ∈ F, y ∈ P.L := mem_biUnion

lemma tips_insert : tips (insert P F) = P.T ∪ tips F := by
  ext
  simp [tips_mem]

lemma points_insert : points (insert P F) = P.V ∪ points F := by
  ext
  simp [points_mem]

lemma labels_insert : labels (insert P F) = P.L ∪ labels F := by
  ext
  simp [labels_mem]

namespace Pack

lemma unique (g : Pack N F) (hp : P ∈ F) (hq : Q ∈ F)
    {x : X} (hx : x ∈ P.V) (hy : x ∈ Q.V) : P = Q := by
  by_contra hn
  exact disjoint_left.mp (g.sep _ hp _ hq hn).1 hx hy

lemma at_tip (g : Pack N F) (hp : P ∈ F)
    {x : X} (hx : x ∈ P.V) (ht : x ∈ tips F) : x ∈ P.T := by
  obtain ⟨Q,hq,he⟩ := tips_mem.mp ht
  have e := g.unique hp hq hx ((g.paths _ hq).ends he)
  exact e.symm ▸ he

lemma sub (g : Pack N F) {D} (h : D ⊆ F) : Pack N D where
  paths _ hp := g.paths _ (h hp)
  sep _ hp _ hq := g.sep _ (h hp) _ (h hq)

lemma miss (g : Pack N (insert P F)) (hp : P ∉ F) :
    Disjoint P.V (points F) ∧ Disjoint P.L (labels F) := by
  constructor
  · apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨Q,hq,hz⟩ := points_mem.mp hy
    have e := g.unique (mem_insert_self _ _) (mem_insert_of_mem hq) hx hz
    exact hp (e.symm ▸ hq)
  · apply disjoint_left.mpr
    intro y hx hy
    obtain ⟨Q,hq,hz⟩ := labels_mem.mp hy
    have ne : P ≠ Q := by rintro rfl; contradiction
    exact disjoint_left.mp (g.sep _ (mem_insert_self _ _) _ (mem_insert_of_mem hq) ne).2 hx hz

lemma tip_sub (g : Pack N F) : tips F ⊆ points F := by
  intro x hx
  obtain ⟨P,hp,he⟩ := tips_mem.mp hx
  exact points_mem.mpr ⟨P,hp,(g.paths _ hp).ends he⟩

lemma add (g : Pack N F) (p : P.Good N)
    (v : Disjoint P.V (points F)) (w : Disjoint P.L (labels F)) :
    Pack N (insert P F) ∧ P ∉ F := by
  have h (Q) (hq : Q ∈ F) : P.Sep Q := by
    exact ⟨v.mono_right (fun _ hx => points_mem.mpr ⟨_,hq,hx⟩),
       w.mono_right (fun _ hy => labels_mem.mpr ⟨_,hq,hy⟩)⟩
  refine ⟨⟨?_,?_⟩,fun hp => p.ne (h _ hp) rfl⟩
  · intro Q hq
    rcases mem_insert.mp hq with rfl | hq
    · exact p
    · exact g.paths _ hq
  · intro R hr S hs ne
    rcases mem_insert.mp hr with er | hr'
    · subst R
      exact h _ ((mem_insert.mp hs).resolve_left (Ne.symm ne))
    rcases mem_insert.mp hs with es | hs'
    · subst S
      exact (h _ hr').symm
    · exact g.sep _ hr' _ hs' ne

end Pack

end

section

variable {F : Finset (Tile X Y)} {P Q : Tile X Y}

lemma Pack.count (g : Pack N F) : (tips F).card = ∑ P ∈ F, P.T.card := by
  apply card_biUnion
  intro P hp Q hq hn
  exact (g.sep _ hp _ hq hn).1.mono (g.paths _ hp).ends (g.paths _ hq).ends

lemma Pack.del (g : Pack N F) (hp : P ∈ F) (hq : Q ∈ F) (ne : P ≠ Q) :
    ∃ W, F = insert P (insert Q W) ∧ Pack N W ∧ F.card = W.card + 2 ∧
      (tips F).card = P.T.card + Q.T.card + (tips W).card ∧
      Disjoint (P.V ∪ Q.V) (points W) ∧ Disjoint (P.L ∪ Q.L) (labels W) := by
  let W := (F.erase P).erase Q
  have hq' : Q ∈ F.erase P := mem_erase.mpr ⟨ne.symm,hq⟩
  have e : insert Q W = F.erase P := insert_erase hq'
  have e' : insert P (insert Q W) = F := by rw [e,insert_erase hp]
  have gg : Pack N (insert P (insert Q W)) := e'.symm ▸ g
  have g' := gg.sub (subset_insert P _)
  have g'' := g'.sub (subset_insert Q _)
  have p : P ∉ insert Q W := by rw [e]; simp
  have q : Q ∉ W := notMem_erase _ _
  obtain ⟨v,w⟩ := gg.miss p
  rw [points_insert,disjoint_union_right] at v
  rw [labels_insert,disjoint_union_right] at w
  obtain ⟨v',w'⟩ := g'.miss q
  refine ⟨W,e'.symm,g'',?_,?_,disjoint_union_left.mpr ⟨v.2,v'⟩,
      disjoint_union_left.mpr ⟨w.2,w'⟩⟩
  · calc
      F.card = (insert P (insert Q W)).card := congrArg card e'.symm
      _ = W.card + 2 := by rw [card_insert_of_notMem p,card_insert_of_notMem q]
  · rw [g.count, g''.count]
    calc
      ∑ R ∈ F, R.T.card = ∑ R ∈ insert P (insert Q W), R.T.card :=
        congrArg (fun U => ∑ R ∈ U, R.T.card) e'.symm
      _ = _ := by rw [sum_insert p,sum_insert q,add_assoc]

lemma Pack.add_pair {W : Finset (Tile X Y)} (g : Pack N W)
    (p : P.Good N) (q : Q.Good N) (s : P.Sep Q)
    (v : Disjoint (P.V ∪ Q.V) (points W)) (w : Disjoint (P.L ∪ Q.L) (labels W)) :
    Pack N (insert P (insert Q W)) ∧ (insert P (insert Q W)).card = W.card + 2 ∧
    (tips (insert P (insert Q W))).card = P.T.card + Q.T.card + (tips W).card := by
  obtain ⟨v1,v2⟩ := disjoint_union_left.mp v
  obtain ⟨w1,w2⟩ := disjoint_union_left.mp w
  obtain ⟨g',hq⟩ := g.add q v2 w2
  obtain ⟨g'',hp⟩ := g'.add p (by rw [points_insert];exact disjoint_union_right.mpr ⟨s.1,v1⟩)
    (by rw [labels_insert];exact disjoint_union_right.mpr ⟨s.2,w1⟩)
  refine ⟨g'',?_,?_⟩
  · rw [card_insert_of_notMem hp,card_insert_of_notMem hq]
  · rw [g''.count,g.count,sum_insert hp,sum_insert hq,add_assoc]

/-- Minimize the number of paths, then maximize the number of distinct
ends. At fixed path count this minimizes the number of singletons. -/
structure Best (N : Y → Finset X) (F : Finset (Tile X Y)) : Prop extends Pack N F where
  all : ∀ x, x ∈ points F
  few : ∀ U, Pack N U → (∀ x, x ∈ points U) → F.card ≤ U.card
  high : ∀ U, Pack N U → (∀ x, x ∈ points U) → U.card = F.card →
    (tips U).card ≤ (tips F).card

lemma best_exists (N : Y → Finset X) [Fintype X] :
    ∃ F, Best N F := by
  classical
  let atPt : X → Tile X Y := fun x => ⟨x,x,{x},∅⟩
  let G := univ.image atPt
  have g : Pack N G := by
    constructor
    · intro P h
      obtain ⟨x,_,rfl⟩ := mem_image.mp h
      exact Chain.pt _
    · intro P hp Q hq ne
      obtain ⟨x,_,rfl⟩ := mem_image.mp hp
      obtain ⟨y,_,rfl⟩ := mem_image.mp hq
      have neq : x ≠ y := fun e => ne (congrArg atPt e)
      simp [Tile.Sep,atPt,neq]
  have g' (x : X) : x ∈ points G :=
    points_mem.mpr ⟨_,mem_image_of_mem atPt (mem_univ x),mem_singleton_self _⟩
  let H := fun k : ℕ => ∃ U, Pack N U ∧ (∀ x, x ∈ points U) ∧ U.card = k
  have h : ∃ k, H k := ⟨_,G,g,g',rfl⟩
  let k := Nat.find h
  obtain ⟨R,j,b,c⟩ := Nat.find_spec h
  let J := fun n : ℕ => ∃ U, Pack N U ∧ (∀ x, x ∈ points U) ∧ U.card = k ∧
    Fintype.card X - (tips U).card = n
  have hj : ∃ n, J n := ⟨_,R,j,b,c,rfl⟩
  obtain ⟨F,p,a,e,d⟩ := Nat.find_spec hj
  refine ⟨F,p,a,?_,?_⟩
  · intro U q b'
    rw [e]
    exact Nat.find_min' h ⟨U,q,b',rfl⟩
  · intro U q b' f
    have le := Nat.find_min' hj (m := Fintype.card X - (tips U).card)
      ⟨U,q,b',f.trans e,rfl⟩
    have u := card_le_univ (tips U)
    omega

end

section

variable {F : Finset (Tile X Y)} {P Q : Tile X Y}

namespace Best

lemma transfer (h : Best N F) {G} (p : Pack N G) (a : ∀ x, x ∈ points G)
    (e : G.card = F.card) (t : (tips F).card ≤ (tips G).card) : Best N G where
  toPack := p
  all := a
  few U q b := by rw [e]; exact h.few U q b
  high U q b k := le_trans (h.high U q b (k.trans e)) t

/-- Any replacement of two paths by one may use one extra, free label. -/
lemma no_join (h : Best N F) (hp : P ∈ F) (hq : Q ∈ F) (ne : P ≠ Q)
    {z : Y} (hz : z ∉ labels F) {a b : X} {D : Finset Y}
    (p : Chain N a b (P.V ∪ Q.V) D) (sub : D ⊆ insert z (P.L ∪ Q.L)) : False := by
  obtain ⟨W,e,g,k,_,v,w⟩ := h.toPack.del hp hq ne
  have hw : z ∉ labels W := by
    rw [e,labels_insert,labels_insert] at hz
    exact fun l => hz (mem_union_right _ (mem_union_right _ l))
  let A : Tile X Y := ⟨a,b,P.V ∪ Q.V,D⟩
  have ag : A.Good N := p
  obtain ⟨g',na⟩ := g.add ag v ((disjoint_insert_left.mpr ⟨hw,w⟩).mono_left sub)
  have all' (x : X) : x ∈ points (insert A W) := by
    have hx := h.all x
    rw [e,points_insert,points_insert] at hx
    rw [points_insert]
    change x ∈ (P.V ∪ Q.V) ∪ points W
    rwa [union_assoc]
  have less := h.few _ g' all'
  rw [card_insert_of_notMem na,k] at less
  omega

lemma pair (h : Best N F) (hp : P ∈ F) (hq : Q ∈ F) (ne : P ≠ Q)
    {A B : Tile X Y} (p : A.Good N) (q : B.Good N) (s : A.Sep B)
    (v : A.V ∪ B.V = P.V ∪ Q.V) (w : A.L ∪ B.L = P.L ∪ Q.L) :
    ∃ G, A ∈ G ∧ B ∈ G ∧ Pack N G ∧ (∀ x, x ∈ points G) ∧ G.card = F.card ∧
      (tips G).card + (P.T.card + Q.T.card) = (tips F).card + (A.T.card + B.T.card) ∧
      (A.T ∪ B.T = P.T ∪ Q.T → tips G = tips F) := by
  obtain ⟨W,e,g,k,t,u,r⟩ := h.toPack.del hp hq ne
  obtain ⟨g',k',t'⟩ := g.add_pair p q s (by rw [v]; exact u) (by rw [w]; exact r)
  refine ⟨_,mem_insert_self _ _,mem_insert_of_mem (mem_insert_self _ _),g',
    ?_,k'.trans k.symm,by omega,?_⟩
  · intro x
    have hx := h.all x
    rw [e,points_insert,points_insert,← union_assoc] at hx
    rwa [points_insert,points_insert,← union_assoc,v]
  · intro et
    rw [e,tips_insert,tips_insert,tips_insert,tips_insert,← union_assoc,
        ← union_assoc,et]

lemma change_pair (h : Best N F) (hp : P ∈ F) (hq : Q ∈ F) (ne : P ≠ Q)
    {A B : Tile X Y} (p : A.Good N) (q : B.Good N) (s : A.Sep B)
    (v : A.V ∪ B.V = P.V ∪ Q.V) (w : A.L ∪ B.L = P.L ∪ Q.L)
    (et : A.T ∪ B.T = P.T ∪ Q.T) :
    ∃ G, Best N G ∧ tips G = tips F ∧ A ∈ G := by
  obtain ⟨G,u,_,g,a,e,_,t⟩ := h.pair hp hq ne p q s v w
  exact ⟨G,h.transfer g a e (by rw [t et]),t et,u⟩

lemma no_gain (h : Best N F) (hp : P ∈ F) (hq : Q ∈ F) (ne : P ≠ Q)
    {A B : Tile X Y} (p : A.Good N) (q : B.Good N) (s : A.Sep B)
    (v : A.V ∪ B.V = P.V ∪ Q.V) (w : A.L ∪ B.L = P.L ∪ Q.L) :
    A.T.card + B.T.card ≤ P.T.card + Q.T.card := by
  obtain ⟨G,_,_,g,a,e,t,_⟩ := h.pair hp hq ne p q s v w
  have l := h.high G g a e
  omega

lemma shared (h : Best N F) {z : Y} (free : z ∉ labels F)
    (hp : P ∈ F) (hq : Q ∈ F) {a b : X} (ap : a ∈ P.T) (bq : b ∈ Q.T)
    (ha : a ∈ N z) (hb : b ∈ N z) : P = Q := by
  by_contra ne
  have s := h.sep _ hp _ hq ne
  obtain ⟨c,p⟩ := (h.paths _ hp).turn ap
  obtain ⟨d,q⟩ := (h.paths _ hq).turn bq
  have u : z ∉ P.L := fun hz => free (labels_mem.mpr ⟨_,hp,hz⟩)
  have w : z ∉ Q.L := fun hz => free (labels_mem.mpr ⟨_,hq,hz⟩)
  exact h.no_join hp hq ne free (.link p q.rev s.1 s.2 u w ha hb) (Subset.rfl)

end Best

end

section

variable {F : Finset (Tile X Y)} {P Q : Tile X Y}

/-- Points which can stand alone while the entire endpoint set stays fixed. -/
def Can (N : Y → Finset X) (T : Finset X) (x : X) : Prop :=
  ∃ (G : Finset (Tile X Y)) (P : Tile X Y), Best N G ∧ tips G = T ∧ P ∈ G ∧ P.a = x ∧ P.b = x

noncomputable def pool (N : Y → Finset X) (T : Finset X) : Finset X := by
  classical
  exact T.filter (Can N T)

lemma pool_mem {T : Finset X} {x : X} : x ∈ pool N T ↔ Can N T x := by
  classical
  unfold pool
  rw [mem_filter,and_iff_right_of_imp]
  rintro ⟨G,P,_,rfl,hp,rfl,_⟩
  exact tips_mem.mpr ⟨P,hp,Tile.mem_T.mpr (.inl rfl)⟩

lemma pool_sub (N : Y → Finset X) (T : Finset X) : pool N T ⊆ T := by
  classical
  exact filter_subset _ _

namespace Best

/-- Cut the link with label y and spend y on attaching the singleton to
one of the two pieces. The other piece has to be a singleton, so
its point can be exposed without changing the tips. -/
lemma splice (h : Best N F) (hp : P ∈ F) (hq : Q ∈ F) (ne : P ≠ Q) (ex : P.a = P.b)
    {a b s t : X} {A B : Finset X} {D E : Finset Y} {y : Y}
    (u : Chain N a s A D) (v : Chain N t b B E)
    (ab : Disjoint A B) (de : Disjoint D E) (hd : y ∉ D) (he : y ∉ E)
    (hs : s ∈ N y) (hx : P.a ∈ N y)
    (ev : Q.V = A ∪ B) (el : Q.L = insert y (D ∪ E)) (et : Q.T = {a,b}) :
    t = b ∧ t ∈ pool N (tips F) := by
  obtain ⟨pv,pl⟩ := (h.paths _ hp).single ex
  have pT : P.T = {P.a} := by simp [Tile.T,← ex]
  have sep := (h.sep _ hp _ hq ne).1
  rw [pv,ev,disjoint_union_right] at sep
  let M : Tile X Y := ⟨a,P.a,A ∪ {P.a},insert y (D ∪ ∅)⟩
  let W : Tile X Y := ⟨t,b,B,E⟩
  have m : M.Good N := Chain.link u (.pt _) sep.1.symm (by simp) hd (by simp) hs hx
  have w : W.Good N := v
  have mw : M.Sep W := by
    refine ⟨disjoint_union_left.mpr ⟨ab,sep.2⟩,disjoint_insert_left.mpr ⟨he,?_⟩⟩
    simpa using de
  have vt : M.V ∪ W.V = P.V ∪ Q.V := by
    rw [pv,ev]
    change A ∪ {P.a} ∪ B = _
    rw [union_comm A,union_assoc]
  have lt : M.L ∪ W.L = P.L ∪ Q.L := by
    simp [M,W,pl,el]
  have eq : t = b := by
    by_contra hn
    have hax : a ≠ P.a := disjoint_iff_ne.mp sep.1.symm _ u.ends.1 _ (mem_singleton_self _)
    have bound := h.no_gain hp hq ne m w mw vt lt
    have hm : M.T.card = 2 := card_pair hax
    have hw : W.T.card = 2 := card_pair hn
    have qq : Q.T.card ≤ 2 := by
      rw [et]
      exact card_le_two
    rw [pT,card_singleton,hm,hw] at bound
    omega
  refine ⟨eq,?_⟩
  have same : W.T ∪ M.T = P.T ∪ Q.T := by
    rw [pT,et]
    ext
    simp only [mem_union,Tile.mem_T,mem_insert,mem_singleton,W,M]
    grind
  obtain ⟨G,best,tip,mem⟩ := h.change_pair hp hq ne w m mw.symm
    ((union_comm _ _).trans vt) ((union_comm _ _).trans lt) same
  exact pool_mem.mpr ⟨G,W,best,tip,mem,rfl,eq.symm⟩

lemma fresh (h : Best N F) {z : Y} (hz : z ∉ labels F) {a b : X}
    (ha : a ∈ tips F) (hb : b ∈ tips F) (ea : a ∈ N z) (eb : b ∈ N z) :
    ∃ P ∈ F, a ∈ P.T ∧ b ∈ P.T := by
  obtain ⟨P,hp,ap⟩ := tips_mem.mp ha
  obtain ⟨Q,hq,bq⟩ := tips_mem.mp hb
  obtain rfl := h.shared hz hp hq ap bq ea eb
  exact ⟨_,hp,ap,bq⟩

end Best

end

section

variable {F : Finset (Tile X Y)} {P : Tile X Y}

/-- A label which contains one potential singleton and another tip
must consist of exactly three potential singletons. -/
lemma triple (rank : ∀ y, (N y).card ≤ 3) {T : Finset X} {y : Y} {x b : X}
    (r : x ∈ pool N T) (hb : b ∈ T) (ex : x ∈ N y) (eb : b ∈ N y) (xb : x ≠ b) :
    (N y).card = 3 ∧ N y ⊆ pool N T := by
  have rx := r
  obtain ⟨F,P,h,rfl,hp,ea,ec⟩ := pool_mem.mp r
  subst x
  have single := (h.paths _ hp).single ec.symm
  have used : y ∈ labels F := by
    by_contra unused
    obtain ⟨Q,hq,bq⟩ := tips_mem.mp hb
    have e := h.shared unused hp hq (Tile.mem_T.mpr (.inl rfl)) bq ex eb
    subst Q
    rcases Tile.mem_T.mp bq with rfl | rfl
    · exact xb rfl
    · exact xb ec.symm
  obtain ⟨Q,hq,hy⟩ := labels_mem.mp used
  have ne : P ≠ Q := by
    rintro rfl
    rw [single.2] at hy
    exact notMem_empty _ hy
  obtain ⟨s,t,A,B,D,E,u,v,ab,de,hd,he,hs,ht,ev,el⟩ := Chain.cut (h.paths _ hq) hy
  have rt := (h.splice hp hq ne ec.symm u v ab de hd he hs ex ev el rfl).2
  have rs := (h.splice hp hq ne ec.symm v.rev u.rev ab.symm de.symm he hd ht ex
    (ev.trans (union_comm _ _)) (by rw [el,union_comm D E])
    (by unfold Tile.T; ext; simp [or_comm])).2
  have sep := (h.sep _ hp _ hq ne).1
  rw [ev,disjoint_union_right] at sep
  have xs := disjoint_iff_ne.mp sep.1 _ (h.paths _ hp).first _ u.ends.2
  have xt := disjoint_iff_ne.mp sep.2 _ (h.paths _ hp).first _ v.ends.1
  have st := disjoint_iff_ne.mp ab _ u.ends.2 _ v.ends.1
  have card3 : ({P.a,s,t} : Finset X).card = 3 := by simp [xs,xt,st]
  have eq : {P.a,s,t} = N y := eq_of_subset_of_card_le
    (by intro z hz; simp only [mem_insert,mem_singleton] at hz; grind)
    (by rw [card3]; exact rank _)
  rw [← eq]
  refine ⟨card3,?_⟩
  intro z hz
  simp only [mem_insert,mem_singleton] at hz
  grind

namespace Best

lemma used_three (h : Best N F) {y : Y} (sz : (N y).card = 3)
    (sub : N y ⊆ tips F) : y ∈ labels F := by
  by_contra free
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (N y).card by omega)
  obtain ⟨P,hp,xp⟩ := tips_mem.mp (sub hx)
  have e : N y ⊆ P.T := by
    intro b hb
    obtain ⟨Q,hq,bq⟩ := tips_mem.mp (sub hb)
    have eq := h.shared free hp hq xp bq hx hb
    exact eq.symm ▸ bq
  have le := card_le_card e
  have small : P.T.card ≤ 2 := card_le_two
  omega

lemma many (h : Best N F) (hp : P ∈ F) {y : Y} (hy : y ∈ P.L) {R : Finset X}
    (sub : N y ⊆ R) (st : R ⊆ tips F) :
    P.a ≠ P.b ∧ P.L = {y} ∧ P.T ⊆ R := by
  have ne : P.a ≠ P.b := by
    intro he
    rw [((h.paths _ hp).single he).2] at hy
    exact notMem_empty _ hy
  obtain ⟨s,t,A,B,D,E,u,v,ab,_,_,_,hs,ht,ev,el⟩ := Chain.cut (h.paths _ hp) hy
  have eq : s = P.a := by
    have hv : s ∈ P.V := by rw [ev]; exact mem_union_left _ u.ends.2
    exact (Tile.mem_T.mp (h.at_tip hp hv (st (sub hs)))).resolve_right
      (disjoint_iff_ne.mp ab _ u.ends.2 _ v.ends.2)
  have eq' : t = P.b := by
    have hv : t ∈ P.V := by rw [ev]; exact mem_union_right _ v.ends.1
    exact (Tile.mem_T.mp (h.at_tip hp hv (st (sub ht)))).resolve_left
      (disjoint_iff_ne.mp ab.symm _ v.ends.1 _ u.ends.1)
  subst s t
  refine ⟨ne,?_,?_⟩
  · rw [el,(u.eq_ends rfl).2,(v.eq_ends rfl).2,empty_union,insert_empty_eq]
  · intro x hx
    rcases Tile.mem_T.mp hx with rfl | rfl
    · exact sub hs
    · exact sub ht

end Best

variable {F : Finset (Tile X Y)} {P : Tile X Y}

namespace Best

lemma block_count (h : Best N F) (hp : P ∈ F) {C : Finset Y}
    (good : ∀ y ∈ C, N y ⊆ pool N (tips F)) :
    2 + 2 * (P.L ∩ C).card ≤ P.T.card + (P.T ∩ pool N (tips F)).card := by
  by_cases e : P.a = P.b
  · have iso := (h.paths _ hp).single e
    have x : P.a ∈ pool N (tips F) := pool_mem.mpr ⟨F,P,h,rfl,hp,rfl,e.symm⟩
    simp [Tile.T,← e,iso.2,x]
  have size : P.T.card = 2 := card_pair e
  rcases (P.L ∩ C).eq_empty_or_nonempty with z | ⟨y,hy⟩
  · rw [z,card_empty,size]
    omega
  obtain ⟨hl,hc⟩ := mem_inter.mp hy
  obtain ⟨_,yl,s⟩ := h.many hp hl (good _ hc) (pool_sub _ _)
  rw [inter_eq_left.mpr s,size,yl,inter_eq_left.mpr (singleton_subset_iff.mpr hc),card_singleton]

lemma count_pool (h : Best N F) {C : Finset Y}
    (good : ∀ y ∈ C, (N y).card = 3 ∧ N y ⊆ pool N (tips F)) :
    2 * F.card + 2 * C.card ≤ (tips F).card + (pool N (tips F)).card := by
  let R := pool N (tips F)
  have s : C ⊆ F.biUnion (fun P => P.L ∩ C) := by
    intro y hy
    obtain ⟨z,sub⟩ := good y hy
    obtain ⟨P,hp,hl⟩ := labels_mem.mp (h.used_three z (Subset.trans sub (pool_sub _ _)))
    exact mem_biUnion.mpr ⟨P,hp,mem_inter.mpr ⟨hl,hy⟩⟩
  have le := le_trans (card_le_card s) card_biUnion_le
  have combined : F.biUnion (fun P => P.T ∩ R) = R := by
    ext x
    constructor
    · intro hx
      obtain ⟨P,_,u⟩ := mem_biUnion.mp hx
      exact (mem_inter.mp u).2
    · intro hx
      obtain ⟨P,hp,xt⟩ := tips_mem.mp (pool_sub N (tips F) hx)
      exact mem_biUnion.mpr ⟨P,hp,mem_inter.mpr ⟨xt,hx⟩⟩
  have total : R.card = ∑ P ∈ F, (P.T ∩ R).card := by
    calc
      R.card = (F.biUnion (fun P => P.T ∩ R)).card := congrArg card combined.symm
      _ = _ := by
        apply card_biUnion
        intro P hp Q hq hn
        exact (h.sep _ hp _ hq hn).1.mono
          (Subset.trans inter_subset_left (h.paths _ hp).ends)
          (Subset.trans inter_subset_left (h.paths _ hq).ends)
  have b : ∑ P ∈ F, (2 + 2 * (P.L ∩ C).card) ≤
      ∑ P ∈ F, (P.T.card + (P.T ∩ R).card) :=
    sum_le_sum (fun _ hp => h.block_count hp (fun y hy => (good y hy).2))
  have twice_nat (i : ℕ) : 2*i = i+i := by omega
  simp only [twice_nat,sum_add_distrib,← h.toPack.count,← total] at b
  have h2 : ∑ _P ∈ F, (2 : ℕ) = F.card * 2 := sum_const_nat (fun _ _ => rfl)
  rw [h2] at b
  change _ ≤ (tips F).card + R.card
  omega

end Best

variable {F : Finset (Tile X Y)} {P : Tile X Y}

section Score

variable [Fintype Y]

def hits (N : Y → Finset X) (S : Finset X) : Finset Y :=
  univ.filter fun y => 2 ≤ (N y ∩ S).card

omit [DecidableEq Y] in
lemma hit_iff {y : Y} {S : Finset X} : y ∈ hits N S ↔ 2 ≤ (N y ∩ S).card := by
  simp [hits]

lemma hit_pair {A : Finset X} (h : 2 ≤ A.card) {x : X} (_hx : x ∈ A) :
    ∃ b ∈ A, x ≠ b := by
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp h
  by_cases e : x = a
  · exact ⟨b,hb,e.symm ▸ ne⟩
  · exact ⟨a,ha,e⟩

/-- Isolating all potential singletons simultaneously costs at most
one label for each affected two-point block. -/
lemma Best.score (h : Best N F) (rank : ∀ y, (N y).card ≤ 3)
    (low : ∀ S : Finset X, S.card < F.card + (hits N S).card) :
    ∀ S ⊆ tips F \ pool N (tips F),
       2*S.card+1 < (tips F \ pool N (tips F)).card + 2*(hits N S).card := by
  let T := tips F
  let R := pool N T
  let C := univ.filter fun y => (N y).card = 3 ∧ N y ⊆ R
  have count : 2 * F.card + 2 * C.card ≤ T.card + R.card :=
    h.count_pool (fun _ hy => (mem_filter.mp hy).2)
  intro S hS
  change S ⊆ T \ R at hS
  have s : S ⊆ T := fun x hx => (mem_sdiff.mp (hS hx)).1
  have r : R ⊆ T := pool_sub _ _
  have d : Disjoint S R := disjoint_left.mpr fun _ hx => (mem_sdiff.mp (hS hx)).2
  have inc : hits N (S ∪ R) ⊆ hits N S ∪ C := by
    intro y hy
    have hy' := hit_iff.mp hy
    by_cases e : ∃ x ∈ R, x ∈ N y
    · obtain ⟨x,hx,ex⟩ := e
      obtain ⟨b,hb,ne⟩ := hit_pair hy' (mem_inter.mpr ⟨ex,mem_union_right _ hx⟩)
      obtain ⟨eb,bt⟩ := mem_inter.mp hb
      exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,triple rank hx
        (union_subset s r bt) ex eb ne⟩)
    · refine mem_union_left _ (hit_iff.mpr (le_trans hy' (card_le_card ?_)))
      intro x hx
      obtain ⟨xy,u⟩ := mem_inter.mp hx
      exact mem_inter.mpr ⟨xy,(mem_union.mp u).resolve_right fun k => e ⟨x,k,xy⟩⟩
  have b := le_trans (card_le_card inc) (card_union_le _ _)
  have a := low (S ∪ R)
  rw [card_union_of_disjoint d] at a
  change _ < (T \ R).card + _
  rw [card_sdiff_of_subset r]
  omega

end Score

end

section

variable {F : Finset (Tile X Y)} {P Q : Tile X Y}

def weight (N : Y → Finset X) (U : Finset X) (y : Y) : ℕ := (N y ∩ U).card - 1

omit [DecidableEq Y] in
lemma link_cost {b c : X} {U : Finset X} {y : Y} (hb : b ∈ N y)
    (hc : c ∈ N y) (ne : b ≠ c) (sz : (N y).card ≤ 3) :
    weight N U y ≤ ({b} ∩ U).card + ({c} ∩ U).card := by
  have s : ({b,c} : Finset X) ⊆ N y := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact hb
    · exact mem_singleton.mp hx ▸ hc
  have inc : N y ∩ U ⊆ N y \ {b,c} ∪ (({b} ∩ U) ∪ ({c} ∩ U)) := by
    intro x hx
    simp only [mem_union,mem_inter,mem_sdiff,mem_insert,mem_singleton] at *
    grind
  have l := le_trans (card_le_card inc) (card_union_le _ _)
  have q := card_union_le (({b} : Finset X) ∩ U) ({c} ∩ U)
  rw [card_sdiff_of_subset s,card_pair ne] at l
  unfold weight
  omega

lemma Chain.reserve {a b : X} {V U : Finset X} {D : Finset Y}
    (p : Chain N a b V D) (onlyA : ∀ x ∈ V, x ∈ U → x = a)
    (cost : ∑ y ∈ D, weight N U y ≤ (V ∩ U).card) :
    (∑ y ∈ D, weight N U y) + ({b} ∩ U).card ≤ (V ∩ U).card := by
  by_cases hb : b ∈ U
  · obtain ⟨l,r⟩ := p.eq_ends (onlyA _ p.ends.2 hb).symm
    rw [r,l,onlyA _ p.ends.2 hb]
    simp
  · have e : ({b} : Finset X) ∩ U = ∅ := by simp [hb]
    rwa [e,card_empty,add_zero]

/-- Each label on a path uses two points there. Only one further point
can be present. Any cost is paid by an end actually used in the link. -/
lemma Chain.charge {a b : X} {V U : Finset X} {L : Finset Y}
    (p : Chain N a b V L) (rank : ∀ y, (N y).card ≤ 3)
    (ed : ∀ x ∈ V, x ∈ U → x = a ∨ x = b) :
    ∑ y ∈ L, weight N U y ≤ (V ∩ U).card := by
  induction p with
  | pt => simp
  | @link a b c d A B D E y p q v w hd he hb hc ih jh =>
    have l (x) (hx : x ∈ A) (h : x ∈ U) : x = a :=
      (ed _ (mem_union_left _ hx) h).resolve_right
        (disjoint_iff_ne.mp v _ hx _ q.ends.2)
    have r (x) (hx : x ∈ B) (h : x ∈ U) : x = d :=
      (ed _ (mem_union_right _ hx) h).resolve_left
        (disjoint_iff_ne.mp v.symm _ hx _ p.ends.1)
    have u := p.reserve l (ih fun x hx h => .inl (l _ hx h))
    have u' := q.rev.reserve r (jh fun x hx h => .inr (r _ hx h))
    have z := link_cost (U := U) hb hc (disjoint_iff_ne.mp v _ p.ends.2 _ q.ends.1) (rank y)
    rw [sum_insert (by simp [hd,he]),sum_union w,union_inter_distrib_right,
      card_union_of_disjoint (v.mono inter_subset_left inter_subset_left)]
    omega

end

section

variable {F : Finset (Tile X Y)} {P Q : Tile X Y}

namespace Best

/-- Close P with the unused label z. Opening this cycle at any one of
its old links frees that label to join P to a different path. -/
lemma chord (h : Best N F) (hp : P ∈ F) {z : Y}
    (hz : z ∉ labels F) (see : P.T ⊆ N z)
    {y : Y} (hy : y ∈ P.L) {x : X} (hx : x ∈ tips F) (ey : x ∈ N y) : x ∈ P.V := by
  obtain ⟨Q,hq,xq⟩ := tips_mem.mp hx
  by_cases eq : P = Q
  · subst Q
    exact (h.paths _ hp).ends xq
  obtain ⟨r,q⟩ := (h.paths _ hq).turn xq
  have sep := h.sep _ hp _ hq eq
  obtain ⟨s,t,A,B,D,E,u,v,ab,de,hd,he,hs,_,ev,el⟩ := Chain.cut (h.paths _ hp) hy
  have zz : z ∉ P.L := fun e => hz (labels_mem.mpr ⟨_,hp,e⟩)
  have zd : z ∉ Q.L := fun e => hz (labels_mem.mpr ⟨_,hq,e⟩)
  have wz := sep.2
  rw [el] at zz wz
  obtain ⟨yq,ld⟩ := disjoint_insert_left.mp wz
  simp only [mem_insert,mem_union,not_or] at zz
  have front : Chain N s t P.V (insert z (D ∪ E)) := by
    rw [ev]
    exact .link u.rev v.rev ab de zz.2.1 zz.2.2
      (see (Tile.mem_T.mpr (.inl rfl))) (see (Tile.mem_T.mpr (.inr rfl)))
  have sep' := disjoint_insert_left.mpr ⟨zd,ld⟩
  have yn : y ∉ insert z (D ∪ E) := by simp [Ne.symm zz.1,hd,he]
  apply (h.no_join hp hq eq hz (.link front.rev q.rev sep.1 sep' yn yq hs ey) ?_).elim
  rw [el]
  intro j hj
  simp only [mem_insert,mem_union] at hj ⊢
  grind

/-- The trace of an unused label that meets U twice is exactly the
pair of ends of one path. -/
lemma unused (h : Best N F) {U : Finset X} (sub : U ⊆ tips F)
    {z : Y} (free : z ∉ labels F) (sz : 2 ≤ (N z ∩ U).card) :
    ∃ P ∈ F, N z ∩ U = P.T := by
  obtain ⟨a,ha,b,hb,_⟩ := one_lt_card.mp sz
  obtain ⟨ea,ua⟩ := mem_inter.mp ha
  obtain ⟨eb,ub⟩ := mem_inter.mp hb
  obtain ⟨P,hp,ap,bp⟩ := h.fresh free (sub ua) (sub ub) ea eb
  have inc : N z ∩ U ⊆ P.T := by
    intro x hx
    obtain ⟨ex',ux⟩ := mem_inter.mp hx
    obtain ⟨Q,hq,xq⟩ := tips_mem.mp (sub ux)
    have eq := h.shared free hp hq ap xq ea ex'
    exact eq.symm ▸ xq
  exact ⟨P,hp,eq_of_subset_of_card_le inc (le_trans card_le_two sz)⟩

end Best

section Select

variable [Fintype Y]

/-- Repeated two-point traces may be discarded. Larger traces retain
their multiplicities. -/
lemma representatives (N : Y → Finset X) (U : Finset X) :
    ∃ C : Finset Y, (∀ y ∈ C, 2 ≤ (N y ∩ U).card) ∧
      (∀ y, 2 ≤ (N y ∩ U).card → y ∈ C ∨
        (N y ∩ U).card = 2 ∧ ∃ z ∈ C, N y ∩ U = N z ∩ U) ∧
      ∀ y ∈ C, ∀ z ∈ C, (N y ∩ U).card = 2 → N y ∩ U = N z ∩ U → y = z := by
  classical
  let good := fun (B : Finset X) (y : Y) => N y ∩ U = B
  let rep := fun (B : Finset X) (e : ∃ y, good B y) => Classical.choose e
  have hi (y : Y) : ∃ z, good (N y ∩ U) z := ⟨y,rfl⟩
  let keep := fun y => (N y ∩ U).card = 2 → y = rep (N y ∩ U) (hi y)
  let C := (hits N U).filter keep
  refine ⟨C,fun _ h => hit_iff.mp (mem_filter.mp h).1,?_,?_⟩
  · intro y h
    by_cases card : (N y ∩ U).card = 2
    · let z := rep (N y ∩ U) (hi y)
      have eq : N z ∩ U = N y ∩ U := Classical.choose_spec (hi y)
      right
      refine ⟨card,z,mem_filter.mpr ⟨hit_iff.mpr (by rw [eq];exact h),?_⟩,eq.symm⟩
      intro _
      have aux (B : Finset X) (e : ∃ w, good B w) (t : B = N y ∩ U) : z = rep B e := by
        subst B
        rfl
      exact aux _ _ eq
    · exact .inl (mem_filter.mpr ⟨hit_iff.mpr h,fun c => (card c).elim⟩)
  · intro y hy z hz c e
    have fy := (mem_filter.mp hy).2 c
    have fz := (mem_filter.mp hz).2 (e ▸ c)
    have aux (A B : Finset X) (a : ∃ t, good A t) (b : ∃ t, good B t) (t : A = B) :
        rep A a = rep B b := by subst B; rfl
    exact fy.trans ((aux _ _ _ _ e).trans fz.symm)

end Select

end

section

variable {F : Finset (Tile X Y)} {P : Tile X Y} {C : Finset Y} {U : Finset X}

namespace Best

/-- A path with a free chord is charged only once, since every charge
on that path now has the very same trace. -/
lemma block_charge (h : Best N F) (rank : ∀ y, (N y).card ≤ 3)
    (sub : U ⊆ tips F) (hp : P ∈ F)
    (large : ∀ y ∈ C, 2 ≤ (N y ∩ U).card)
    (unique : ∀ y ∈ C, ∀ z ∈ C, (N y ∩ U).card = 2 → N y ∩ U = N z ∩ U → y = z)
    (localize : ∀ y ∈ C, y ∈ P.L ∨ y ∉ labels F ∧ N y ∩ U = P.T) :
    ∑ y ∈ C, weight N U y ≤ (P.V ∩ U).card := by
  by_cases allL : C ⊆ P.L
  · have ed (x) (hx : x ∈ P.V) (hu : x ∈ U) :=
      Tile.mem_T.mp (h.at_tip hp hx (sub hu))
    exact le_trans (sum_le_sum_of_subset_of_nonneg allL (fun _ _ _ => Nat.zero_le _))
      (Chain.charge (h.paths _ hp) rank ed)
  obtain ⟨z,hz,miss⟩ := not_subset.mp allL
  obtain ⟨free,eq⟩ := (localize z hz).resolve_left miss
  have see : P.T ⊆ N z := by rw [← eq];exact inter_subset_left
  have us : P.T ⊆ U := by rw [← eq];exact inter_subset_right
  have small : P.T.card ≤ 2 := card_le_two
  have big := large z hz
  have every (y) (hy : y ∈ C) : N y ∩ U = P.T := by
    rcases localize y hy with used | ⟨_,e⟩
    · apply eq_of_subset_of_card_le _ (le_trans small (large y hy))
      intro x hx
      obtain ⟨xy,ux⟩ := mem_inter.mp hx
      exact h.at_tip hp (h.chord hp free see used (sub ux) xy) (sub ux)
    · exact e
  have one (y) (hy : y ∈ C) (ne : y ≠ z) : weight N U y = 0 := by
    have cy := large y hy
    exact (ne (unique y hy z hz (by rw [every y hy] at cy ⊢;omega)
      ((every y hy).trans eq.symm))).elim
  have le := card_le_card (show P.T ⊆ P.V ∩ U from
    subset_inter (h.paths _ hp).ends us)
  rw [sum_eq_single_of_mem z hz one]
  unfold weight
  rw [eq]
  omega

lemma sparse [Fintype Y] (h : Best N F) (rank : ∀ y, (N y).card ≤ 3)
    (sub : U ⊆ tips F) :
    ∃ C : Finset Y,
      (∀ y ∈ C, 2 ≤ (N y ∩ U).card ∧ (N y ∩ U).card ≤ 3) ∧
      (∀ y, 2 ≤ (N y ∩ U).card → y ∈ C ∨
        (N y ∩ U).card = 2 ∧ ∃ z ∈ C, N y ∩ U = N z ∩ U) ∧
      ∑ y ∈ C, weight N U y ≤ U.card := by
  obtain ⟨C,large,rep,unique⟩ := representatives N U
  refine ⟨C,fun y hy => ⟨large y hy,le_trans (card_le_card inter_subset_left) (rank y)⟩,
    rep,?_⟩
  let charge := fun (P : Tile X Y) (y : Y) =>
    y ∈ P.L ∨ y ∉ labels F ∧ N y ∩ U = P.T
  have owner (y) (hy : y ∈ C) : ∃ P ∈ F, charge P y := by
    by_cases t : y ∈ labels F
    · obtain ⟨P,hp,e⟩ := labels_mem.mp t
      exact ⟨P,hp,.inl e⟩
    · obtain ⟨P,hp,e⟩ := h.unused sub t (large y hy)
      exact ⟨P,hp,.inr ⟨t,e⟩⟩
  classical
  have total : ∑ P ∈ F, (P.V ∩ U).card = U.card := by
    have eq : F.biUnion (fun P => P.V ∩ U) = U := by
      ext x
      constructor
      · intro t
        obtain ⟨P,_,u⟩ := mem_biUnion.mp t
        exact (mem_inter.mp u).2
      · intro t
        obtain ⟨P,hp,uv⟩ := points_mem.mp (h.all x)
        exact mem_biUnion.mpr ⟨_,hp,mem_inter.mpr ⟨uv,t⟩⟩
    have d : (↑F : Set (Tile X Y)).PairwiseDisjoint (fun P => P.V ∩ U) := by
      intro P hp Q hq hn
      exact (h.sep _ hp _ hq hn).1.mono inter_subset_left inter_subset_left
    exact (card_biUnion d).symm.trans (congrArg card eq)
  calc
    _ ≤ ∑ y ∈ C, ∑ P ∈ F, if charge P y then weight N U y else 0 := by
      apply sum_le_sum
      intro y hy
      obtain ⟨P,hp,ec⟩ := owner y hy
      have l := single_le_sum (f := fun Q => if charge Q y then weight N U y else 0)
        (fun _ _ => Nat.zero_le _) hp
      rwa [ite_eq_left ec] at l
    _ = ∑ P ∈ F, ∑ y ∈ C, if charge P y then weight N U y else 0 := sum_comm
    _ ≤ ∑ P ∈ F, (P.V ∩ U).card := by
      apply sum_le_sum
      intro P hp
      rw [← sum_filter]
      refine h.block_charge rank sub hp (fun y hy => large y (mem_filter.mp hy).1) ?_ ?_
      · exact fun y hy z hz => unique y (mem_filter.mp hy).1 z (mem_filter.mp hz).1
      · exact fun _ hy => (mem_filter.mp hy).2
    _ = _ := total

end Best

end

section

variable {F : Finset (Tile X Y)} {G : SimpleGraph (X ⊕ Y)}

/-- Realize a chain as a path in the incidence graph, preserving both supports. -/
lemma Chain.path {a b : X} {V : Finset X} {L : Finset Y}
    (p : Chain N a b V L)
    (adj : ∀ y x, x ∈ N y ↔ G.Adj (Sum.inl x) (Sum.inr y)) :
    ∃ q : G.Path (Sum.inl a) (Sum.inl b),
      (∀ x, Sum.inl x ∈ q.val.support ↔ x ∈ V) ∧
      (∀ y, Sum.inr y ∈ q.val.support ↔ y ∈ L) := by
  induction p with
  | pt a =>
    refine ⟨⟨.nil,by simp⟩,?_,?_⟩ <;> simp
  | @link a b c d A B D E y _ _ v w hd he hb hc ih jh =>
    obtain ⟨⟨p,hp⟩,px,py⟩ := ih
    obtain ⟨⟨q,hq⟩,qx,qy⟩ := jh
    let r : G.Walk (Sum.inl a) (Sum.inl d) :=
      p.append (.cons ((adj _ _).mp hb) (.cons ((adj _ _).mp hc).symm q))
    have e : r.support = p.support ++ (Sum.inr y :: q.support) := by
      simp [r,SimpleGraph.Walk.support_append]
    have hr : r.IsPath := by
      rw [SimpleGraph.Walk.isPath_def,e]
      apply hp.support_nodup.append
      · exact List.nodup_cons.mpr ⟨fun u => he ((qy y).mp u),hq.support_nodup⟩
      · intro z zp zq
        rcases List.mem_cons.mp zq with rfl | zq
        · exact hd ((py y).mp zp)
        cases z with
        | inl x => exact disjoint_left.mp v ((px x).mp zp) ((qx x).mp zq)
        | inr i => exact disjoint_left.mp w ((py i).mp zp) ((qy i).mp zq)
    refine ⟨⟨r,hr⟩,?_,?_⟩
    · intro x
      change Sum.inl x ∈ r.support ↔ _
      rw [e,List.mem_append,List.mem_cons,px,qx,mem_union]
      simp
    · intro z
      change Sum.inr z ∈ r.support ↔ _
      rw [e,List.mem_append,List.mem_cons,py,qy,mem_insert,mem_union]
      simp only [Sum.inr.injEq]
      grind

lemma Best.realize (h : Best N F)
    (adj : ∀ y x, x ∈ N y ↔ G.Adj (Sum.inl x) (Sum.inr y)) :
    ∃ (start finish : Fin F.card → X ⊕ Y)
      (paths : ∀ i, G.Path (start i) (finish i)),
      (∀ i j, i ≠ j → List.Disjoint (paths i).val.support (paths j).val.support) ∧
      ∀ x : X, ∃ i, Sum.inl x ∈ (paths i).val.support := by
  classical
  let e : Fin F.card ≃ ↥F := (Fintype.equivFinOfCardEq (Fintype.card_coe F)).symm
  let block := fun i => (e i).val
  have get (i) := Chain.path (h.paths _ (e i).property) adj
  choose ps hs using get
  refine ⟨fun i => Sum.inl (block i).a,fun i => Sum.inl (block i).b,ps,?_,?_⟩
  · intro i j ne x a b
    have s := h.sep _ (e i).property _ (e j).property
      (fun he => ne (e.injective (Subtype.ext he)))
    cases x with
    | inl u => exact disjoint_left.mp s.1 (((hs i).1 u).mp a) (((hs j).1 u).mp b)
    | inr y => exact disjoint_left.mp s.2 (((hs i).2 y).mp a) (((hs j).2 y).mp b)
  · intro x
    obtain ⟨P,hp,xp⟩ := points_mem.mp (h.all x)
    obtain ⟨i,hi⟩ := e.surjective ⟨P,hp⟩
    refine ⟨i,((hs i).1 x).mpr ?_⟩
    rw [hi]
    exact xp

end

end BergeEnds
