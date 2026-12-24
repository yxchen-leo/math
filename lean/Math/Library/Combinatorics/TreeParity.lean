module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.Fintype.Parity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section

/-!
# Parity at a vertex of a spanning tree

In an arbitrary finite simple graph G the sum of the tree degrees at v
has the same parity as degree_G(v) times the number of spanning trees.
Pair marked trees by exchanging the two edges through v on a single cycle.
For vertex-transitive graphs this implies the tree divisibility conjecture
of Luc Gillibert and also covers odd orders and even degrees.

See https://github.com/Gillibert/ConjecturesGillibert/blob/main/tree_divisibility_conjecture.tex
and the proof by Chen Yanxi with Codex in
https://github.com/lefttosolve2/open-math-agents/pull/347547.
-/

noncomputable section
open SimpleGraph Finset
open scoped Classical

namespace TreeParity

variable {V : Type*} {T G : SimpleGraph V} {v x y z : V}

/-- Any vertex can be transported to any other by an automorphism. -/
def Transitive (G : SimpleGraph V) : Prop :=
  ∀ a b, ∃ g : G ≃g G, g a = b

/-- Number of spanning trees counted as labelled edge sets on the original vertices. -/
def count (G : SimpleGraph V) : ℕ :=
  Set.ncard {S : SimpleGraph V | S ≤ G ∧ S.IsTree}

/-- Keep just the edges away from v, without changing the vertex type. -/
def away (T : SimpleGraph V) (v : V) : SimpleGraph V where
  Adj a b := T.Adj a b ∧ a ≠ v ∧ b ≠ v
  symm := by constructor; rintro a b ⟨h,ha,hb⟩; exact ⟨h.symm,hb,ha⟩
  loopless := by constructor; intro a h; exact h.1.ne rfl

lemma away_le (T : SimpleGraph V) (v y : V) : away T v ≤ T \ edge v y := by
  intro a b hx
  obtain ⟨h,ha,hb⟩ := hx
  exact ⟨h, by simp [edge_adj, ha, hb]⟩

lemma branch_exists (ht : T.IsTree) (hne : x ≠ v) :
    ∃ y, T.Adj v y ∧ (away T v).Reachable y x := by
  have h := (reachable_iff_reflTransGen v x).mp (ht.connected v x)
  induction h with
  | refl => exact (hne rfl).elim
  | @tail a b _ e ih =>
    by_cases ha : a = v
    · subst a
      exact ⟨b,e,Reachable.rfl⟩
    obtain ⟨y,hy,h⟩ := ih ha
    exact ⟨y,hy,h.trans (Adj.reachable (G := away T v) ⟨e, ha, hne⟩)⟩

lemma one_edge (h : T.Adj v y) : edge v y ≤ T := by
  intro a b he
  rcases (edge_adj _ _ _ _).mp he with ⟨⟨rfl,rfl⟩ | ⟨rfl,rfl⟩,_⟩
  · exact h
  · exact h.symm

lemma separated (ht : T.IsTree) (hy : T.Adj v y) :
    ¬ (T \ edge v y).Reachable v y := by
  have hh : ((T \ edge v y) ⊔ edge v y).IsAcyclic := by
    rw [sdiff_sup_cancel (one_edge hy)]
    exact ht.isAcyclic
  intro h
  have := (isAcyclic_sup_fromEdgeSet_iff.mp hh).2 h
  simp [sdiff_adj, edge_adj, hy.ne] at this

lemma branch_unique (ht : T.IsTree) (hy : T.Adj v y) (hz : T.Adj v z)
    (h : (away T v).Reachable y z) : y = z := by
  by_contra hn
  have h1 : (T \ edge v y).Adj v z :=
    ⟨hz, by simp [edge_adj, Ne.symm hn, hy.ne]⟩
  exact separated ht hy (h1.reachable.trans (h.symm.mono (away_le T v y)))

lemma transfer {T' : SimpleGraph V} (ht : T.Connected)
    (h : ∀ ⦃a b⦄, T.Adj a b → T'.Reachable a b) : T'.Connected := by
  refine @Connected.mk _ _ ?_ ht.nonempty
  intro a b
  have w := (reachable_iff_reflTransGen a b).mp (ht a b)
  induction w with
  | refl => exact .rfl
  | tail _ e ih => exact ih.trans (h e)

def swap (T : SimpleGraph V) (v x y : V) := (T \ edge v y) ⊔ edge v x

lemma swap_adj (h : v ≠ x) : (swap T v x y).Adj v x :=
  Or.inr ((edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl,rfl⟩,h⟩)

lemma swap_away (T : SimpleGraph V) (v x y : V) :
    away (swap T v x y) v = away T v := by
  ext a b
  change ((swap T v x y).Adj a b ∧ a ≠ v ∧ b ≠ v) ↔ T.Adj a b ∧ a ≠ v ∧ b ≠ v
  by_cases ha : a = v <;> by_cases hb : b = v <;>
    simp [swap, sup_adj, sdiff_adj, edge_adj, ha, hb]

lemma swap_tree (ht : T.IsTree) (hy : T.Adj v y) (hx : v ≠ x)
    (h : (away T v).Reachable y x) : (swap T v x y).IsTree := by
  have u := h.mono (away_le T v y)
  refine ⟨transfer ht.connected ?_, ?_⟩
  · have hxy : (swap T v x y).Reachable v y :=
      (swap_adj hx).reachable.trans (u.symm.mono le_sup_left)
    intro a b hab
    by_cases he : (edge v y).Adj a b
    · rcases (edge_adj _ _ _ _).mp he with ⟨⟨rfl,rfl⟩ | ⟨rfl,rfl⟩,_⟩
      · exact hxy
      · exact hxy.symm
    exact Adj.reachable (Or.inl ⟨hab,he⟩)
  · exact (ht.isAcyclic.anti sdiff_le).sup_edge_of_not_reachable
      (fun hh => separated ht hy (hh.trans u.symm))

lemma swap_back (hy : T.Adj v y) (hx : ¬ T.Adj v x) :
    swap (swap T v x y) v y x = T := by
  have hd : Disjoint T (edge v x) := by
    refine disjoint_iff_inf_le.mpr ?_
    intro a b he
    obtain ⟨hab,hh⟩ := he
    rcases (edge_adj _ _ _ _).mp hh with ⟨⟨rfl,rfl⟩ | ⟨rfl,rfl⟩,_⟩
    · exact (hx hab).elim
    · exact (hx hab.symm).elim
  unfold swap
  rw [sup_sdiff_distrib, sdiff_self, sup_bot_eq,
    (hd.mono_left (sdiff_le (a := T) (b := edge v y))).sdiff_eq_left,
    sdiff_sup_cancel (one_edge hy)]

/-- The unique neighbor of v lying in the branch of x (in a tree with x ≠ v). -/
def firstNeighbor (T : SimpleGraph V) (v x : V) : V :=
  if h : ∃ y, T.Adj v y ∧ (away T v).Reachable y x then h.choose else v

lemma first_spec (ht : T.IsTree) (hx : v ≠ x) :
    T.Adj v (firstNeighbor T v x) ∧ (away T v).Reachable (firstNeighbor T v x) x := by
  rw [firstNeighbor, dite_eq_left (branch_exists ht hx.symm)]
  exact (branch_exists ht hx.symm).choose_spec

lemma exchange (ht : T.IsTree) (hsub : T ≤ G) (hx : G.Adj v x) (hmiss : ¬T.Adj v x)
    (hy : T.Adj v y) (h : (away T v).Reachable y x) :
    let S := swap T v x y
    S ≤ G ∧ S.IsTree ∧ G.Adj v y ∧ ¬S.Adj v y ∧ firstNeighbor S v y = x ∧
      swap S v y x = T ∧ y ≠ x := by
  intro S
  have ne : y ≠ x := fun e => hmiss (e ▸ hy)
  have hS : S.IsTree := swap_tree ht hy hx.ne h
  refine ⟨sup_le (le_trans sdiff_le hsub) (one_edge hx), hS, hsub hy, ?_, ?_,
    swap_back hy hmiss, ne⟩
  · simp [S, swap, sup_adj, sdiff_adj, edge_adj, hy.ne, hx.ne, ne]
  · obtain ⟨ha,hb⟩ := first_spec hS hy.ne
    apply branch_unique hS ha (swap_adj hx.ne)
    apply hb.trans
    unfold S
    rw [swap_away]
    exact h

variable [Fintype V]

def trees (G : SimpleGraph V) : Finset (SimpleGraph V) :=
  {T : SimpleGraph V | T ≤ G ∧ T.IsTree}.toFinset

lemma mem_trees : T ∈ trees G ↔ T ≤ G ∧ T.IsTree := by
  simp [trees]

lemma card_trees (G : SimpleGraph V) : (trees G).card = count G := by
  unfold count trees
  rw [Set.ncard_eq_toFinset_card']

abbrev Marked (V : Type*) := Σ _ : SimpleGraph V, V

def marks (G : SimpleGraph V) (v : V) : Finset (Marked V) :=
  (trees G).sigma fun T => G.neighborFinset v \ T.neighborFinset v

lemma mem_marks : (⟨T,x⟩ : Marked V) ∈ marks G v ↔
    (T ≤ G ∧ T.IsTree) ∧ G.Adj v x ∧ ¬ T.Adj v x := by
  simp only [marks, mem_sigma, mem_trees, mem_sdiff, mem_neighborFinset]

def flipMark (v : V) (a : Marked V) : Marked V :=
  let y := firstNeighbor a.1 v a.2
  ⟨swap a.1 v a.2 y, y⟩

lemma flip_spec {a : Marked V} (ha : a ∈ marks G v) :
    flipMark v a ∈ marks G v ∧ flipMark v (flipMark v a) = a ∧ flipMark v a ≠ a := by
  obtain ⟨T,x⟩ := a
  obtain ⟨⟨hsub,ht⟩,hx,hm⟩ := mem_marks.mp ha
  let y := firstNeighbor T v x
  obtain ⟨hy,h⟩ := first_spec ht hx.ne
  obtain ⟨hs,hs',hh,hn,hf,hb,ne⟩ := exchange ht hsub hx hm hy h
  refine ⟨mem_marks.mpr ⟨⟨hs,hs'⟩,hh,hn⟩, ?_, ?_⟩
  · simp only [flipMark]
    rw [hf,hb]
  · intro h
    exact ne (congrArg (fun a : Marked V => a.2) h)

lemma marks_even (G : SimpleGraph V) (v : V) : 2 ∣ (marks G v).card := by
  have e : (∑ _a ∈ marks G v, (1 : ZMod 2)) = 0 :=
    sum_involution (fun a _ => flipMark v a)
      (fun _ _ => by decide) (fun _ h _ => (flip_spec h).2.2)
      (fun _ h => (flip_spec h).1) (fun _ h => (flip_spec h).2.1)
  simpa only [sum_const, nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff] using e

lemma neighbors_le (h : T ≤ G) (v : V) : T.neighborFinset v ⊆ G.neighborFinset v := by
  intro x hx
  rw [mem_neighborFinset] at hx ⊢
  exact h hx

lemma missing_even (G : SimpleGraph V) (v : V) :
    Even (∑ T ∈ trees G, (G.degree v - T.degree v)) := by
  have h := marks_even G v
  rw [marks, card_sigma] at h
  have he : (∑ T ∈ trees G, #(G.neighborFinset v \ T.neighborFinset v)) =
      ∑ T ∈ trees G, (G.degree v - T.degree v) := by
    refine sum_congr rfl ?_
    intro T hT
    rw [card_sdiff_of_subset (neighbors_le (mem_trees.mp hT).1 v),
      card_neighborFinset_eq_degree, card_neighborFinset_eq_degree]
  rw [he] at h
  exact even_iff_two_dvd.mpr h

lemma total_identity (G : SimpleGraph V) (v : V) :
    (∑ T ∈ trees G, (G.degree v - T.degree v)) + (∑ T ∈ trees G, T.degree v) =
      count G * G.degree v := by
  rw [← sum_add_distrib, ← card_trees, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl ?_
  intro T hT
  apply Nat.sub_add_cancel
  simpa only [card_neighborFinset_eq_degree] using
    card_le_card (neighbors_le (mem_trees.mp hT).1 v)

lemma pull_tree (f : G ≃g G) (h : T ∈ trees G) : T.comap f ∈ trees G := by
  obtain ⟨hs,ht⟩ := mem_trees.mp h
  apply mem_trees.mpr
  exact ⟨fun _ _ ha => f.map_adj_iff.mp (hs ha), (Iso.comap f.toEquiv T).isTree_iff.mpr ht⟩

omit [Fintype V] in
lemma pull_cancel (f : G ≃g G) (T : SimpleGraph V) :
    (T.comap f).comap f.symm = T := by
  ext a b
  simp

lemma transitive_sum (G : SimpleGraph V) (h : Transitive G) (u v : V) :
    (∑ T ∈ trees G, T.degree u) = ∑ T ∈ trees G, T.degree v := by
  obtain ⟨f,rfl⟩ := h v u
  exact sum_bij' (fun T _ => T.comap f) (fun T _ => T.comap f.symm)
    (fun _ h => pull_tree f h) (fun _ h => pull_tree f.symm h)
    (fun T _ => pull_cancel f T) (fun T _ => pull_cancel f.symm T)
    (fun T _ => (Iso.comap f.toEquiv T).degree_eq v)

lemma handshake (G : SimpleGraph V) (h : Transitive G) (v : V) :
    Fintype.card V * (∑ T ∈ trees G, T.degree v) =
      2 * (Fintype.card V - 1) * count G := by
  calc
    _ = ∑ _u : V, ∑ T ∈ trees G, T.degree v := by simp
    _ = ∑ u : V, ∑ T ∈ trees G, T.degree u :=
      sum_congr rfl fun u _ => transitive_sum G h v u
    _ = ∑ T ∈ trees G, ∑ u, T.degree u := sum_comm
    _ = ∑ _T ∈ trees G, 2 * (Fintype.card V - 1) := by
      refine sum_congr rfl ?_
      intro T ht
      rw [T.sum_degrees_eq_twice_card_edges]
      have e := (mem_trees.mp ht).2.card_edgeFinset
      rw [← e, Nat.add_sub_cancel]
    _ = _ := by rw [sum_const, smul_eq_mul, card_trees, mul_comm]

lemma count_dvd_twice {n D t : ℕ} (hn : 0 < n) (h : n*D = 2*(n-1)*t) :
    n ∣ 2*t := by
  have hc : n.Coprime (n-1) := (Nat.coprime_self_sub_right hn).mpr (Nat.coprime_one_right _)
  apply hc.dvd_of_dvd_mul_left
  rw [show (n-1) * (2*t) = 2*(n-1)*t by ring, ← h]
  exact dvd_mul_right _ _

lemma even_degree_sum_dvd {n D t : ℕ} (hn : 0 < n) (h : n*D = 2*(n-1)*t)
    (he : Even D) : n ∣ t := by
  obtain ⟨k,hk⟩ := he
  have hc : n.Coprime (n-1) := (Nat.coprime_self_sub_right hn).mpr (Nat.coprime_one_right _)
  apply hc.dvd_of_dvd_mul_left
  refine ⟨k, ?_⟩
  rw [hk] at h
  nlinarith only [h]

/-- The stronger criterion also gives the even-degree case. -/
lemma tree_dvd (G : SimpleGraph V) (h : Transitive G) (v : V)
    (he : Even (count G * G.degree v)) :
    Fintype.card V ∣ count G := by
  have : Nonempty V := ⟨v⟩
  apply even_degree_sum_dvd Fintype.card_pos (handshake G h v)
  have ea := missing_even G v
  have eb := total_identity G v
  rw [← eb] at he
  rw [Nat.even_iff] at ea he ⊢
  omega

lemma tree_divisibility (G : SimpleGraph V) (hc : G.Connected)
    (h : Transitive G) (hd : 4 ∣ Fintype.card V) :
    Fintype.card V ∣ count G := by
  obtain ⟨v⟩ := hc.nonempty
  have : Nonempty V := ⟨v⟩
  have hz := hd.trans (count_dvd_twice Fintype.card_pos (handshake G h v))
  have he : Even (count G) := Nat.even_iff.mpr (by omega)
  exact tree_dvd G h v (he.mul_right _)

/-- Divisibility at odd order follows from the degree sum without a parity argument. -/
lemma odd_order (G : SimpleGraph V) (h : Transitive G) (v : V) (ho : Odd (Fintype.card V)) :
    Fintype.card V ∣ count G := by
  have : Nonempty V := ⟨v⟩
  exact (Nat.coprime_two_right.mpr ho).dvd_of_dvd_mul_left
    (count_dvd_twice Fintype.card_pos (handshake G h v))

/-- A vertex with even ambient degree suffices. -/
lemma even_degree (G : SimpleGraph V) (h : Transitive G) (v : V) (he : Even (G.degree v)) :
    Fintype.card V ∣ count G :=
  tree_dvd G h v (he.mul_left _)

end TreeParity
end

