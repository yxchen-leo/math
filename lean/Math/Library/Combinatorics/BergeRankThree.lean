module

public import Math.Library.Combinatorics.BergeEnds

/-!
# Path covers from linear forests with distinct labels

A label is a finite set of points with its own index. The deficiency of a
set S is its cardinality minus the number of labels seeing at least two of
its points. A path cover counts isolated points as paths.

* `Stuck.score` bounds the number of components of a linear forest when
  no one-label augmentation can preserve its pointwise lower degree bounds.
  Only the labels used by the forest need to have size at most three.
* `cover_bound` allows arbitrary labels outside a chosen small family U.
  The additive loss is at most the number of outside labels minus one,
  with subtraction truncated at zero.
* `one_exception` and `rank_three_cover` give disjoint Mathlib paths
  covering all points with no additive loss.

Motivated by Lavrov and Vandenbussche (arXiv:2310.05248). The simultaneous
lifting argument and the case of one unrestricted label follow Ho2ru's
notes 2637638, 2637645 and 2637649 on the Left to Solve board for that
paper, building on brennanmceachran's fixed-label idea in 2450865.
The proof records the path pairing obstruction directly as a closed set of
links and a partial matching on incidences.
-/

@[expose] public section

universe u v

open Finset

namespace ForestLinks

variable {X : Type u} {Y : Type v} [DecidableEq X] [DecidableEq Y]
variable {N : Y → Finset X} {A B : Finset Y} {e f : Y → X × X}
variable {x y z w : X} {i j : Y}

/-- Each selected label is used once, with a specified pair of points. -/
def tick (x y : X) : ℕ := if x = y then 1 else 0

lemma tick_same (x : X) : tick x x = 1 := by simp [tick]

lemma tick_diff (h : x ≠ y) : tick x y = 0 := by simp [tick,h]

lemma tick_le (x y : X) : tick x y ≤ 1 := by unfold tick; split <;> omega

def deg (A : Finset Y) (e : Y → X × X) (x : X) : ℕ :=
  ∑ i ∈ A, (tick x (e i).1 + tick x (e i).2)

omit [DecidableEq Y] in
lemma deg_congr (h : ∀ i ∈ A, e i = f i) (x : X) : deg A e x = deg A f x :=
  sum_congr rfl (fun i hi => by rw [h i hi])

omit [DecidableEq Y] in
lemma deg_sub (s : A ⊆ B) (e : Y → X × X) (x : X) : deg A e x ≤ deg B e x :=
  sum_le_sum_of_subset_of_nonneg s (fun _ _ _ => Nat.zero_le _)

lemma deg_insert (hi : i ∉ A) (e : Y → X × X) (x : X) :
    deg (insert i A) e x = tick x (e i).1 + tick x (e i).2 + deg A e x := by
  rw [deg,sum_insert hi,deg]

lemma deg_union (h : Disjoint A B) (e : Y → X × X) (x : X) :
    deg (A ∪ B) e x = deg A e x + deg B e x := by
  exact sum_union h

omit [DecidableEq Y] in
lemma deg_hit (hi : i ∈ A) (x : X) (e : Y → X × X) :
    tick x (e i).1 + tick x (e i).2 ≤ deg A e x :=
  single_le_sum (f := fun i => tick x (e i).1 + tick x (e i).2) (fun _ _ => Nat.zero_le _) hi

omit [DecidableEq Y] in
lemma deg_total [Fintype X] (A : Finset Y) (e : Y → X × X) :
    ∑ x, deg A e x = 2 * A.card := by
  unfold deg
  rw [sum_comm]
  have sum1 (y : X) : ∑ x, tick x y = 1 := by
    rw [sum_eq_single_of_mem y (mem_univ _) (fun _ _ h => tick_diff h),tick_same]
  simp only [sum_add_distrib,sum1]
  simp; omega

def Flat (A : Finset Y) (e : Y → X × X) (P : X → Prop) : Prop :=
  ∀ i ∈ A, P (e i).1 ↔ P (e i).2

/-- Endpoints cannot be separated by a union of components. -/
def Link (A : Finset Y) (e : Y → X × X) (x y : X) : Prop :=
  ∀ P : X → Prop, Flat A e P → (P x ↔ P y)

section
omit [DecidableEq X] [DecidableEq Y]

lemma Link.refl (A : Finset Y) (e : Y → X × X) (x : X) : Link A e x x :=
  fun _ _ => Iff.rfl

lemma Link.symm (h : Link A e x y) : Link A e y x :=
  fun P t => (h P t).symm

lemma Link.trans (h : Link A e x y) (p : Link A e y z) : Link A e x z :=
  fun P t => (h P t).trans (p P t)

lemma Link.edge (h : i ∈ A) (e : Y → X × X) : Link A e (e i).1 (e i).2 :=
  fun _ p => p i h

lemma Link.sub (h : Link A e x y) (s : A ⊆ B) : Link B e x y :=
  fun P p => h P (fun _ hi => p _ (s hi))

lemma Link.congr (p : Link A e x y) (h : ∀ i ∈ A, e i = f i) : Link A f x y :=
  fun P q => p P (fun i hi => by rw [h i hi]; exact q i hi)

lemma Link.flat (A : Finset Y) (e : Y → X × X) (x : X) :
    Flat A e (Link A e x) := by
  intro i hi
  have ei := Link.edge hi e
  exact ⟨fun h => h.trans ei,fun h => h.trans ei.symm⟩

end

omit [DecidableEq Y] in
lemma isolated (d : deg A e x = 0) (h : Link A e x y) : x = y := by
  apply (h (x = ·) ?_).mp rfl
  intro i hi
  have t := deg_hit hi x e
  by_cases a : x = (e i).1
  · rw [a,tick_same] at t
    subst x
    omega
  by_cases b : x = (e i).2
  · subst x
    rw [tick_same] at t
    omega
  exact iff_of_false a b

omit [DecidableEq X] in
lemma Link.split (h : Link (insert i A) e x y) :
    Link A e x y ∨ Link A e x (e i).1 ∧ Link A e (e i).2 y ∨
      Link A e x (e i).2 ∧ Link A e (e i).1 y := by
  let R := fun z => Link A e x z ∨ Link A e x (e i).1 ∧ Link A e (e i).2 z ∨
      Link A e x (e i).2 ∧ Link A e (e i).1 z
  suffices g : Flat (insert i A) e R from (h R g).mp (Or.inl (.refl _ _ _))
  intro j hj
  rcases mem_insert.mp hj with rfl|hj
  · unfold R
    have a := Link.refl A e (e j).1
    have b := Link.refl A e (e j).2
    tauto
  · unfold R
    rw [Link.flat A e x j hj,Link.flat A e (e i).1 j hj,Link.flat A e (e i).2 j hj]

/-- Independence of the links, tested by cutting each link in turn. -/
def Forest (A : Finset Y) (e : Y → X × X) : Prop :=
  ∀ i ∈ A, ¬ Link (A.erase i) e (e i).1 (e i).2

section
omit [DecidableEq X]

lemma Forest.ne (h : Forest A e) (hi : i ∈ A) : (e i).1 ≠ (e i).2 :=
  fun eq => h i hi (eq ▸ Link.refl _ _ _)

lemma Forest.sub (h : Forest A e) (s : B ⊆ A) : Forest B e :=
  fun i hi t => h i (s hi) (t.sub (erase_subset_erase i s))

lemma Forest.congr (h : Forest A e) (s : ∀ i ∈ A, e i = f i) : Forest A f := by
  intro i hi p
  rw [← s i hi] at p
  exact h i hi (p.congr fun j hj => (s j (mem_of_mem_erase hj)).symm)

lemma Forest.insert (h : Forest A e) (hi : i ∉ A)
    (ne : ¬ Link A e (e i).1 (e i).2) : Forest (insert i A) e := by
  intro j hj hjl
  rcases mem_insert.mp hj with rfl|ha
  · rw [erase_insert hi] at hjl
    exact ne hjl
  have ji : j ≠ i := by rintro rfl; contradiction
  rw [erase_insert_of_ne ji.symm] at hjl
  have edge := Link.edge ha e
  rcases hjl.split with q|⟨p,q⟩|⟨p,q⟩
  · exact h j ha q
  · exact ne (((p.sub (erase_subset ..)).symm.trans edge).trans (q.sub (erase_subset ..)).symm)
  · exact ne (((q.sub (erase_subset ..)).trans edge.symm).trans (p.sub (erase_subset ..)))

end

/-- A labelled linear forest. Isolated points are implicit. -/
structure Run (N : Y → Finset X) (A : Finset Y) (e : Y → X × X) : Prop where
  inside : ∀ i ∈ A, (e i).1 ∈ N i ∧ (e i).2 ∈ N i
  thin : ∀ x, deg A e x ≤ 2
  tree : Forest A e

lemma Run.sub (h : Run N A e) (s : B ⊆ A) : Run N B e :=
  ⟨fun i hi => h.inside i (s hi),fun x => le_trans (deg_sub s e x) (h.thin x),h.tree.sub s⟩

open BergeEnds

section

variable {a b c d : X} {V W : Finset X} {I J : Finset Y}

/-- The component of x, together with its exact two endpoint slots. -/
structure Track (N : Y → Finset X) (A : Finset Y) (e : Y → X × X)
    (x a b : X) (V : Finset X) (I : Finset Y) : Prop where
  path : Chain N a b V I
  pts : ∀ z, z ∈ V ↔ Link A e x z
  ids : ∀ j, j ∈ I ↔ j ∈ A ∧ Link A e x (e j).1
  slots : ∀ z ∈ V, deg A e z + tick z a + tick z b = 2

namespace Track

lemma rev (h : Track N A e x a b V I) : Track N A e x b a V I :=
  ⟨h.path.rev,h.pts,h.ids,fun z hz => by have := h.slots z hz; omega⟩

lemma home (h : Track N A e x a b V I) : x ∈ V :=
  (h.pts x).mpr (.refl _ _ _)

lemma at_end (h : Track N A e x a b V I) (hz : z ∈ V) (t : deg A e z ≤ 1) :
    z = a ∨ z = b := by
  have s := h.slots z hz
  by_cases p : z = a
  · exact Or.inl p
  by_cases q : z = b
  · exact Or.inr q
  rw [tick_diff p,tick_diff q] at s
  omega

lemma start (h : Track N A e x a b V I) (t : deg A e x ≤ 1) :
    ∃ d, Track N A e x x d V I := by
  rcases h.at_end h.home t with rfl|rfl
  · exact ⟨_,h⟩
  · exact ⟨_,h.rev⟩

lemma rebase (p : Track N A e a b c V I) (h : Link A e x a) :
    Track N A e x b c V I := by
  refine ⟨p.path,?_,?_,p.slots⟩
  · intro z
    rw [p.pts]
    exact ⟨h.trans,h.symm.trans⟩
  · intro j
    rw [p.ids]
    exact and_congr_right fun _ => ⟨h.trans,h.symm.trans⟩

lemma separated (p : Track N A e x a b V I) (q : Track N A e y c d W J)
    (h : ¬ Link A e x y) : Disjoint V W ∧ Disjoint I J := by
  constructor
  · exact disjoint_left.mpr fun z hz hw =>
      h (((p.pts z).mp hz).trans ((q.pts z).mp hw).symm)
  · exact disjoint_left.mpr fun t ht ht' =>
      h (((p.ids t).mp ht).2.trans ((q.ids t).mp ht').2.symm)

lemma join (p : Track N A e (e i).1 a (e i).1 V I)
    (q : Track N A e (e i).2 (e i).2 b W J)
    (hi : i ∉ A) (ne : ¬ Link A e (e i).1 (e i).2)
    (mem : (e i).1 ∈ N i ∧ (e i).2 ∈ N i) :
    Track N (insert i A) e (e i).1 a b (V ∪ W) (insert i (I ∪ J)) := by
  obtain ⟨vw,ij⟩ := p.separated q ne
  have li : i ∉ I := fun h => hi ((p.ids i).mp h).1
  have lj : i ∉ J := fun h => hi ((q.ids i).mp h).1
  have lk (z) : Link (insert i A) e (e i).1 z ↔
      Link A e (e i).1 z ∨ Link A e (e i).2 z := by
    constructor
    · intro h
      rcases h.split with r|⟨_,r⟩|⟨r,_⟩
      · exact Or.inl r
      · exact Or.inr r
      · exact (ne r).elim
    · rintro (r|r)
      · exact r.sub (subset_insert ..)
      · exact (Link.edge (mem_insert_self i A) e).trans (r.sub (subset_insert ..))
  refine ⟨.link p.path q.path vw ij li lj mem.1 mem.2,?_,?_,?_⟩
  · intro z
    rw [mem_union,p.pts,q.pts,lk]
  · intro j
    rw [mem_insert,mem_union,p.ids,q.ids,mem_insert,lk]
    by_cases v : j = i
    · subst j
      simp [Link.refl]
    · simp only [v,false_or,and_or_left]
  · intro z hz
    rw [deg_insert hi]
    rcases mem_union.mp hz with u|u
    · have t := p.slots z u
      have k (s) (hs : s ∈ W) : z ≠ s := fun q => disjoint_left.mp vw u (q.symm ▸ hs)
      rw [tick_diff (k _ q.home),tick_diff (k _ q.path.ends.2)]
      omega
    · have t := q.slots z u
      have k (s) (hs : s ∈ V) : z ≠ s := fun q => disjoint_left.mp vw (q.symm ▸ hs) u
      rw [tick_diff (k _ p.home),tick_diff (k _ p.path.ends.1)]
      omega

end Track

end

lemma ends_small (h : Run N (insert i A) e) (hi : i ∉ A) :
    deg A e (e i).1 ≤ 1 ∧ deg A e (e i).2 ≤ 1 := by
  have a := h.thin (e i).1
  have b := h.thin (e i).2
  rw [deg_insert hi,tick_same] at a b
  omega

lemma Run.track (h : Run N A e) (x : X) :
    ∃ a b V I, Track N A e x a b V I := by
  induction A using Finset.strongInductionOn generalizing x with
  | _ A ih =>
    by_cases d : deg A e x = 0
    · refine ⟨x,x,{x},∅,.pt x,?_,?_,?_⟩
      · intro z
        rw [mem_singleton]
        exact ⟨by rintro rfl; exact .refl _ _ _,fun p => (isolated d p).symm⟩
      · intro j
        constructor
        · simp
        · rintro ⟨hj,t⟩
          have g := deg_hit hj x e
          have ht := isolated d t
          rw [d,ht,tick_same] at g
          omega
      · intro z hz
        obtain rfl := mem_singleton.mp hz
        simp [tick_same,d]
    obtain ⟨i,hi,t⟩ : ∃ i ∈ A, Link A e x (e i).1 := by
      by_contra! bad
      apply d
      unfold deg
      apply sum_eq_zero
      intro j hj
      have u : x ≠ (e j).1 := by rintro rfl; exact bad j hj (.refl _ _ _)
      have v : x ≠ (e j).2 := by rintro rfl; exact bad j hj (Link.edge hj e).symm
      rw [tick_diff u,tick_diff v,zero_add]
    have ne := h.tree i hi
    have mem := h.inside i hi
    have q := ih _ (erase_ssubset hi) (h.sub (erase_subset ..))
    obtain ⟨a,b,V,I,p⟩ := q (e i).1
    obtain ⟨c,k,W,J,r⟩ := q (e i).2
    have he : Run N (insert i (A.erase i)) e := (insert_erase hi).symm ▸ h
    have s := ends_small he (notMem_erase _ _)
    obtain ⟨a,p'⟩ := p.start s.1
    obtain ⟨b,r'⟩ := r.start s.2
    have g := p'.rev.join r' (notMem_erase _ _) ne mem
    rw [insert_erase hi] at g
    exact ⟨_,_,_,_,g.rebase t⟩

lemma Run.mate (h : Run N A e) (hx : deg A e x ≤ 1) (hy : deg A e y ≤ 1)
    (hz : deg A e z ≤ 1) (xy : x ≠ y) (xz : x ≠ z)
    (p : Link A e x y) (q : Link A e x z) : y = z := by
  obtain ⟨_,_,_,_,r⟩ := h.track x
  obtain ⟨b,g⟩ := r.start hx
  have u := (g.at_end ((g.pts y).mpr p) hy).resolve_left xy.symm
  have v := (g.at_end ((g.pts z).mpr q) hz).resolve_left xz.symm
  exact u.trans v.symm

/-- Glue two different components at free ends. -/
lemma Run.attach (h : Run N A e) (out : i ∉ A) (hx : x ∈ N i) (hy : y ∈ N i)
    (dx : deg A e x ≤ 1) (dy : deg A e y ≤ 1) (ne : ¬ Link A e x y) :
    ∃ f, Run N (insert i A) f ∧ ∀ t, deg (insert i A) f t =
      deg A e t + tick t x + tick t y := by
  let f := fun j => if j = i then (x,y) else e j
  have r : f i = (x,y) := ite_eq_left rfl
  have s (j) (hj : j ∈ A) : f j = e j :=
    ite_eq_right (show j ≠ i from by rintro rfl; contradiction)
  have d (t) : deg (insert i A) f t = deg A e t + tick t x + tick t y := by
    rw [deg_insert out,deg_congr s,r]
    dsimp only
    omega
  refine ⟨f,⟨?_,?_,?_⟩,d⟩
  · intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · rw [r]
      exact ⟨hx,hy⟩
    · rw [s j hj]
      exact h.inside j hj
  · intro z
    rw [d]
    have xy : x ≠ y := by rintro rfl; exact ne (.refl _ _ _)
    by_cases l : z = x
    · subst z
      simpa [tick,xy] using (show deg A e x + 1 ≤ 2 by omega)
    by_cases m : z = y
    · subst z
      simpa [tick,l] using (show deg A e y + 1 ≤ 2 by omega)
    rw [tick_diff l,tick_diff m,add_zero,add_zero]
    exact h.thin _
  · apply (h.tree.congr (fun j hj => (s j hj).symm)).insert out
    rw [r]
    exact fun l => ne (l.congr s)

def Joins (e : Y → X × X) (i : Y) (x y : X) : Prop :=
  e i = (x,y) ∨ e i = (y,x)

omit [DecidableEq X] [DecidableEq Y] in
lemma Joins.flip (h : Joins e i x y) : Joins e i y x := Or.symm h

lemma Run.view (h : Run N A e) (hi : i ∈ A) (v : Joins e i x y) :
    x ∈ N i ∧ y ∈ N i ∧ x ≠ y ∧ Link A e x y ∧ ¬ Link (A.erase i) e x y := by
  have s := h.inside i hi
  have n := h.tree.ne hi
  have t := h.tree i hi
  have a := Link.edge hi e
  rcases v with u|u
  · rw [u] at s n t a
    exact ⟨s.1,s.2,n,a,t⟩
  · rw [u] at s n t a
    exact ⟨s.2,s.1,Ne.symm n,a.symm,fun r => t r.symm⟩

lemma Joins.cost (h : Joins e i x y) (hi : i ∈ A) (z : X) :
    deg A e z = deg (A.erase i) e z + tick z x + tick z y := by
  have d := deg_insert (notMem_erase i A) e z
  rw [insert_erase hi] at d
  rcases h with u|u <;> rw [u] at d <;> dsimp only at d <;> omega

lemma Run.view_deg (h : Run N A e) (hi : i ∈ A) (v : Joins e i x y) :
    deg A e x = deg (A.erase i) e x + 1 ∧ deg A e y = deg (A.erase i) e y + 1 := by
  have l := v.cost hi x
  have r := v.cost hi y
  have ne := (h.view hi v).2.2.1
  rw [tick_same,tick_diff ne] at l
  rw [tick_same,tick_diff ne.symm] at r
  omega

omit [DecidableEq X] [DecidableEq Y] in
lemma Joins.at_right (h : Joins e i x y) : x = (e i).1 ∨ x = (e i).2 := by
  rcases h with u|u <;> simp [u]

omit [DecidableEq X] [DecidableEq Y] in
lemma Joins.unique (h : Joins e i x y) (t : Joins e i x z) : y = z := by
  unfold Joins at *
  grind

lemma Run.present (h : Run N A e) (iA : i ∈ A) (v : Joins e i x y)
    (jA : j ∈ A) (w : Joins e j x z) (dx : deg A e x = 1) : i = j := by
  by_contra ne
  have d := (h.view_deg iA v).1
  have jq := mem_erase.mpr ⟨Ne.symm ne,jA⟩
  have s := ((h.sub (erase_subset i A)).view_deg jq w).1
  omega

omit [DecidableEq Y] in
lemma find_join (d : 0 < deg A e x) : ∃ i ∈ A, ∃ y, Joins e i x y := by
  by_contra! bad
  apply (Nat.ne_of_gt d)
  unfold deg
  apply sum_eq_zero
  intro j hj
  have u : x ≠ (e j).1 := by
    rintro rfl
    exact bad _ hj (e j).2 (Or.inl (Prod.eta _).symm)
  have v : x ≠ (e j).2 := by
    rintro rfl
    exact bad _ hj (e j).1 (Or.inr (Prod.eta _).symm)
  rw [tick_diff u,tick_diff v,zero_add]

/-- Maximality under adding a single unused label, allowing arbitrary
reassignments and requiring all old degrees to be maintained. -/
def Stuck (N : Y → Finset X) (B A : Finset Y) (e : Y → X × X) : Prop :=
  ∀ i ∈ B, ∀ f, Run N (insert i A) f → (∀ x, deg A e x ≤ deg (insert i A) f x) → False

lemma Stuck.same (h : Stuck N B A e) (g : Run N A e) (dis : Disjoint B A)
    (hi : i ∈ B) (hx : x ∈ N i) (hy : y ∈ N i)
    (dx : deg A e x ≤ 1) (dy : deg A e y ≤ 1) : Link A e x y := by
  by_contra bad
  obtain ⟨f,r,s⟩ := g.attach (disjoint_left.mp dis hi) hx hy dx dy bad
  apply h i hi f r
  intro t
  rw [s]
  omega

lemma Stuck.shift (h : Stuck N B A e) (g : Run N A e) (dis : Disjoint B A)
    (hi : i ∈ B) (hx : x ∈ N i) (hy : y ∈ N i)
    (dx : deg A e x = 1) (dy : deg A e y ≤ 1) (xy : x ≠ y)
    (hj : j ∈ A) (v : Joins e j x w) (hz : z ∈ N j) (dz : deg A e z ≤ 1)
    (zx : z ≠ x) (zy : z ≠ y) : False := by
  have l := h.same g dis hi hx hy dx.le dy
  have q := g.view hj v
  have k := g.view_deg hj v
  have s := g.sub (erase_subset j A)
  have sep : ¬ Link (A.erase j) e z w := by
    intro p
    have f := q.2.2.2.1.trans (p.sub (erase_subset ..)).symm
    exact zy (g.mate dx.le dz dy zx.symm xy f l)
  have out := disjoint_left.mp dis hi
  obtain ⟨f,r,t⟩ := s.attach (notMem_erase j A) hz q.2.1
    (le_trans (deg_sub (erase_subset j A) _ _) dz) (by have := g.thin w; omega) sep
  rw [insert_erase hj] at r t
  have x0 : deg A f x = 0 := by
    rw [t,tick_diff zx.symm,tick_diff q.2.2.1]
    omega
  have y1 : deg A f y ≤ 1 := by
    rw [t,tick_diff zy.symm]
    have u := v.cost hj y
    omega
  obtain ⟨a,b,c⟩ := r.attach out hx hy (by omega) y1 (fun e => xy (isolated x0 e))
  apply h i hi a b
  intro u
  rw [c,t,v.cost hj]
  omega

/-- A dominated extension by one label spends exactly two extra incidences. -/
lemma extras [Fintype X] (hi : i ∉ A) (d : ∀ t, deg A e t ≤ deg (insert i A) f t) :
    ∃ a b, ∀ t, deg (insert i A) f t = deg A e t + tick t a + tick t b := by
  let m (t) := deg (insert i A) f t - deg A e t
  have u (t) : deg (insert i A) f t = deg A e t + m t := by
    have := d t
    dsimp [m]
    omega
  have sm : ∑ t, m t = 2 := by
    have h : (∑ t, deg (insert i A) f t) = ∑ t, (deg A e t + m t) :=
      sum_congr rfl (fun t _ => u t)
    rw [sum_add_distrib,deg_total,deg_total,card_insert_of_notMem hi] at h
    omega
  have get (g : X → ℕ) (h : 0 < ∑ t, g t) :
      ∃ (a : X) (g' : X → ℕ), (∀ t, g t = g' t + tick t a) ∧ (∑ t, g t) = (∑ t, g' t) + 1 := by
    obtain ⟨a,_,q⟩ := exists_ne_zero_of_sum_ne_zero h.ne'
    let g' := fun t => g t - tick t a
    have eq (t) : g t = g' t + tick t a := by
      dsimp [g']
      by_cases v : t = a
      · subst t
        rw [tick_same]
        omega
      · rw [tick_diff v]
        omega
    refine ⟨a,g',eq,?_⟩
    have p : ∑ t, tick t a = 1 := by
      rw [sum_eq_single_of_mem a (mem_univ _) (fun _ _ h => tick_diff h),tick_same]
    calc
      _ = ∑ t, (g' t + tick t a) := sum_congr rfl fun _ _ => eq _
      _ = _ := by rw [sum_add_distrib,p]
  obtain ⟨a,g,r,s⟩ := get m (by omega)
  obtain ⟨b,k,l,w⟩ := get g (by omega)
  refine ⟨a,b,fun t => ?_⟩
  have kt : k t ≤ ∑ z, k z := single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (mem_univ _)
  rw [u,r,l]
  omega

lemma tick3 (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (t : X) :
    tick x t + tick y t + tick z t ≤ 1 := by
  unfold tick
  split_ifs <;> first | omega | grind

/-- Three terminals available for a link. After peeling, at least
two are isolated. Either the old link or one of the other two links
can always be inserted, preserving all original degrees. -/
lemma restore_three (r : Run N B f) (ib : i ∉ B) (hx : x ∈ N i) (hy : y ∈ N i) (hz : z ∈ N i)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (c : X → ℕ) (low : ∀ u, c u ≤ deg B f u)
    (cx : c x = 0) (cy : c y ≤ 1) (budget : deg B f x + deg B f y + deg B f z ≤ 3) :
    ∃ g, Run N (insert i B) g ∧ ∀ t, c t + tick t x + tick t y ≤ deg (insert i B) g t := by
  have sep (u v : X) (uv : u ≠ v) (small : deg B f u + deg B f v ≤ 1) :
      ¬ Link B f u v := by
    intro p
    by_cases h : deg B f u = 0
    · exact uv (isolated h p)
    · exact uv.symm (isolated (by omega) p.symm)
  have useYZ (dx : 0 < deg B f x) (dy : deg B f y ≤ 1) (dz : deg B f z ≤ 1)
      (ne : ¬ Link B f y z) :
      ∃ g, Run N (insert i B) g ∧ ∀ t, c t + tick t x + tick t y ≤ deg (insert i B) g t := by
    obtain ⟨g,h,d⟩ := r.attach ib hy hz dy dz ne
    refine ⟨g,h,fun t => ?_⟩
    rw [d]
    by_cases eq : t = x
    · subst t
      rw [tick_same]
      omega
    · rw [tick_diff eq]
      have := low t
      omega
  by_cases dx : 1 < deg B f x
  · exact useYZ (by omega) (by omega) (by omega) (sep _ _ yz (by omega))
  by_cases dy : 1 < deg B f y
  · obtain ⟨g,h,d⟩ := r.attach ib hx hz (by omega) (by omega) (sep _ _ xz (by omega))
    refine ⟨g,h,fun t => ?_⟩
    rw [d]
    by_cases eq : t = y
    · subst t
      rw [tick_same]
      omega
    · rw [tick_diff eq]
      have := low t
      omega
  by_cases p : Link B f x y
  · have a : deg B f x ≠ 0 := fun d => xy (isolated d p)
    have b : deg B f y ≠ 0 := fun d => xy.symm (isolated d p.symm)
    refine useYZ (by omega) (by omega) (by omega) (fun q => ?_)
    exact xz (r.mate (by omega) (by omega) (by omega) xy.symm yz p.symm q)
  obtain ⟨g,h,d⟩ := r.attach ib hx hy (by omega) (by omega) p
  refine ⟨g,h,fun t => ?_⟩
  rw [d]
  have := low t
  omega

lemma Stuck.peel [Fintype X] (h : Stuck N B A e) (r : Run N A e)
    (dis : Disjoint B A) (hi : i ∈ A) (v : Joins e i x y) (hx : deg A e x = 1)
    (hz : z ∈ N i) (xz : x ≠ z) (yz : y ≠ z) (s : deg A e y + deg A e z ≤ 2) :
    Stuck N B (A.erase i) e := by
  intro j hj f p d
  have ja := disjoint_left.mp dis hj
  have ji : j ≠ i := by rintro rfl; contradiction
  have v' := r.view hi v
  have a := r.view_deg hi v
  have k := v.cost hi z
  rw [tick_diff xz.symm,tick_diff yz.symm] at k
  obtain ⟨u,w,b⟩ := extras (notMem_mono (erase_subset i A) ja) d
  have u' := tick3 v'.2.2.1 xz yz u
  have w' := tick3 v'.2.2.1 xz yz w
  have ib : i ∉ insert j (A.erase i) := by simp [ji.symm]
  obtain ⟨g,t,c⟩ := restore_three p ib v'.1 v'.2.1 hz v'.2.2.1 xz yz
    (deg (A.erase i) e) d (by omega) (by omega) (by rw [b,b,b]; omega)
  rw [insert_comm i j, insert_erase hi] at t c
  exact h j hj g t (fun x => by rw [v.cost hi]; exact c x)

section Colors

/-- A finite directed graph of outdegree at most one admits two colours
if no subsystem carries a permutation with all orbit sizes at least three. -/
lemma paint (U : Finset X) (D : X → X → Prop)
    (uniq : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, D x y → D x z → y = z)
    (loop : ∀ x ∈ U, ¬ D x x)
    (long : ∀ (ι : Type u) [Fintype ι] [Nonempty ι] (σ : Equiv.Perm ι) (v : ι → X),
      Function.Injective v → (∀ j, v j ∈ U) → (∀ j, σ (σ j) ≠ j) →
      (∀ j, D (v j) (v (σ j))) → False) :
    ∃ c : X → Bool, ∀ x ∈ U, ∀ y ∈ U, D x y → c x ≠ c y := by
  classical
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases all : ∀ y ∈ U, ∃ x ∈ U, D x y
    · have inj : ∀ y : ↥U, ∃ x : ↥U, D x.val y.val := by
        intro y
        obtain ⟨x,m,d⟩ := all _ y.property
        exact ⟨⟨x,m⟩,d⟩
      choose g hg using inj
      have one : Function.Injective g := by
        intro a b h
        apply Subtype.ext
        apply uniq _ (g a).property _ a.property _ b.property (hg a)
        rw [h]
        exact hg b
      let p := Equiv.ofBijective g (Finite.injective_iff_bijective.mp one)
      let s := p.symm
      have arr (x : ↥U) : D x.val (s x).val := by
        have t := hg (s x)
        change D (p (p.symm x)).val _ at t
        simpa only [Equiv.apply_symm_apply] using t
      have inv (x : ↥U) : s (s x) = x := by
        by_contra bad
        let T := {u : ↥U // s (s u) ≠ u}
        let _ : Nonempty T := ⟨⟨x,bad⟩⟩
        let r : T → T := fun u => ⟨s u.val,fun h => u.property (s.injective h)⟩
        have ri : Function.Injective r := fun a b h =>
          Subtype.ext (s.injective (congrArg Subtype.val h))
        let σ := Equiv.ofBijective r (Finite.injective_iff_bijective.mp ri)
        exact long T σ (fun u => u.val.val)
          (fun _ _ h => Subtype.ext (Subtype.ext h)) (fun u => u.val.property)
          (fun u h => u.property (congrArg Subtype.val h)) (fun u => arr u.val)
      let n := Fintype.equivFin ↥U
      let c : X → Bool := fun x =>
        if h : x ∈ U then decide (n ⟨x,h⟩ < n (s ⟨x,h⟩)) else false
      refine ⟨c,fun x hx y hy d => ?_⟩
      let a : ↥U := ⟨x,hx⟩
      let b : ↥U := ⟨y,hy⟩
      have ab : b = s a :=
        Subtype.ext (uniq x hx y hy _ (s a).property d (arr a))
      have ne : n a ≠ n (s a) := by
        intro h
        have k : x = y := congrArg Subtype.val ((n.injective h).trans ab.symm)
        exact loop x hx (k.symm ▸ d)
      dsimp only [c]
      rw [dite_eq_left hx,dite_eq_left hy]
      change decide (n a < n (s a)) ≠ decide (n b < n (s b))
      rw [ab,inv]
      rcases lt_or_gt_of_ne ne with t|t
      · simp [t,t.not_gt]
      · simp [t,t.not_gt]
    push Not at all
    obtain ⟨a,ha,nn⟩ := all
    have sub := erase_subset a U
    obtain ⟨d,ok⟩ := ih _ (erase_ssubset ha)
      (fun x hx y hy z hz => uniq x (sub hx) y (sub hy) z (sub hz))
      (fun x hx => loop x (sub hx))
      (fun I _ _ s v o m => long I s v o (fun i => sub (m i)))
    let col := fun x => if x = a then !(decide (∃ z ∈ U, D a z ∧ d z = true)) else d x
    refine ⟨col,fun x hx y hy h => ?_⟩
    have ya : y ≠ a := by rintro rfl; exact nn x hx h
    by_cases xa : x = a
    · subst x
      have ex : (∃ z ∈ U, D a z ∧ d z = true) ↔ d y = true := by
        constructor
        · rintro ⟨z,hz,v,u⟩
          rwa [uniq a ha y hy z hz h v]
        · exact fun q => ⟨y,hy,h,q⟩
      simp [col,ya,ex]
    · simpa [col,xa,ya] using ok _ (mem_erase.mpr ⟨xa,hx⟩) _ (mem_erase.mpr ⟨ya,hy⟩) h

end Colors

def Clean (N : Y → Finset X) (A : Finset Y) (e : Y → X × X) : Prop :=
  ∀ i ∈ A, ∀ x y, Joins e i x y → deg A e x = 1 →
    ∀ z ∈ N i, x ≠ z → y ≠ z → 3 ≤ deg A e y + deg A e z

/-- A terminal points to a different terminal seen by its link. -/
def Aim (N : Y → Finset X) (A : Finset Y) (e : Y → X × X) (x y : X) : Prop :=
  x ≠ y ∧ deg A e y = 1 ∧ ∃ i ∈ A, ∃ w, Joins e i x w ∧ y ∈ N i

/-- Also pair up the two ends of a path when neither end points anywhere. -/
def Arrow (N : Y → Finset X) (A : Finset Y) (e : Y → X × X) (x y : X) : Prop :=
  Aim N A e x y ∨ x ≠ y ∧ Link A e x y ∧
    (∀ t, ¬ Aim N A e x t) ∧ (∀ t, ¬ Aim N A e y t)

omit [DecidableEq Y] in
lemma rank_three {T : Finset X} (sz : T.card ≤ 3)
    (hx : x ∈ T) (hw : w ∈ T) (hy : y ∈ T) (hz : z ∈ T)
    (xw : x ≠ w) (xy : x ≠ y) (xz : x ≠ z) (wy : w ≠ y) (wz : w ≠ z) : y = z := by
  by_contra ne
  have sub : ({x,w,y,z} : Finset X) ⊆ T := by
    intro t ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl <;> assumption
  have s : ({x,w,y,z} : Finset X).card = 4 := by
    simp [xw,xy,xz,wy,wz,ne]
  have := card_le_card sub
  omega

lemma Clean.unique (c : Clean N A e) (r : Run N A e)
    (sz : ∀ i ∈ A, (N i).card ≤ 3)
    (dx : deg A e x = 1) (p : Aim N A e x y) (q : Aim N A e x z) :
    y = z := by
  obtain ⟨xy,dy,i,hi,w,v,hy⟩ := p
  obtain ⟨xz,dz,j,hj,t,u,hz⟩ := q
  obtain rfl := r.present hi v hj u dx
  have h := r.view hi v
  by_cases wy : w = y
  · subst w
    by_contra yz
    have := c _ hi _ _ v dx z hz xz yz
    omega
  by_cases wz : w = z
  · subst w
    have := c _ hi _ _ v dx y hy xy wy
    omega
  exact rank_three (sz i hi) h.1 h.2.1 hy hz h.2.2.1 xy xz wy wz

lemma Clean.unique_arrow (c : Clean N A e) (r : Run N A e)
    (sz : ∀ i ∈ A, (N i).card ≤ 3)
    (dx : deg A e x = 1) (dy : deg A e y = 1) (dz : deg A e z = 1)
    (p : Arrow N A e x y) (q : Arrow N A e x z) : y = z := by
  rcases p with p|⟨xy,a,b,_⟩ <;> rcases q with q|⟨xz,d,g,_⟩
  · exact c.unique r sz dx p q
  · exact (g _ p).elim
  · exact (b _ q).elim
  · exact r.mate dx.le dy.le dz.le xy xz a d

/-- A family of directed cycles of length at least three. Each label l j
currently joins the terminal v j to w j and also sees v (σ j). -/
structure Wheel {ι : Type u} (N : Y → Finset X) (A : Finset Y) (e : Y → X × X)
    (σ : Equiv.Perm ι) (v w : ι → X) (l : ι → Y) : Prop where
  large : ∀ j, σ (σ j) ≠ j
  inj : Function.Injective v
  mono : Function.Injective l
  active : ∀ j, l j ∈ A
  used : ∀ j, Joins e (l j) (v j) (w j)
  extra : ∀ j, v (σ j) ∈ N (l j)
  endpoint : ∀ j, deg A e (v j) = 1
  inner : ∀ j, deg A e (w j) = 2

lemma Clean.wheel (c : Clean N A e) (r : Run N A e)
    {ι : Type u} (σ : Equiv.Perm ι) (v : ι → X) (iv : Function.Injective v)
    (tip : ∀ j, deg A e (v j) = 1)
    (big : ∀ j, σ (σ j) ≠ j) (arr : ∀ j, Arrow N A e (v j) (v (σ j))) :
    ∃ w l, Wheel N A e σ v w l := by
  have act (j) : Aim N A e (v j) (v (σ j)) := by
    rcases arr j with t|⟨ne,h,p,q⟩
    · exact t
    rcases arr (σ j) with u|⟨ne',h',_,_⟩
    · exact (q _ u).elim
    have eq := r.mate (tip (σ j)).le (tip j).le (tip (σ (σ j))).le ne.symm ne' h.symm h'
    exact (big j (iv eq.symm)).elim
  choose l hl w hw hm using fun j => (act j).2.2
  have inside (j) : deg A e (w j) = 2 := by
    have ne : w j ≠ v (σ j) := by
      intro eq
      have m : Joins e (l j) (v (σ j)) (v j) := by rw [← eq]; exact (hw j).flip
      have k := r.present (hl j) m (hl (σ j)) (hw (σ j)) (tip (σ j))
      have u := m.unique (show Joins e (l j) (v (σ j)) (w (σ j)) by rw [k]; exact hw _)
      have ne' : v j ≠ v (σ (σ j)) := fun h => big j (iv h.symm)
      have d := c _ (hl (σ j)) _ _ (hw (σ j)) (tip _) _ (hm (σ j)) (act _).1 (u ▸ ne')
      rw [← u,tip,tip] at d
      omega
    have d := c _ (hl j) _ _ (hw j) (tip j) _ (hm j) (act j).1 ne
    have := r.thin (w j)
    rw [tip] at d
    omega
  refine ⟨w,l,big,iv,?_,hl,hw,hm,tip,inside⟩
  intro i j h
  have t : Joins e (l j) (v i) (w i) := by rw [← h]; exact hw _
  have q : v i ≠ w j := by
    intro eq
    have d := tip i
    rw [eq,inside] at d
    omega
  apply iv
  have p := hw j
  unfold Joins at t p
  grind

/-- Labels seeing at least two points of the given set. -/
def doubles (N : Y → Finset X) (D : Finset Y) (S : Finset X) : Finset Y :=
  D.filter fun i => 2 ≤ (N i ∩ S).card

def Score [Fintype X] (N : Y → Finset X) (B A : Finset Y) : Prop :=
  ∃ S : Finset X, Fintype.card X + (doubles N (A ∪ B) S).card ≤ S.card + A.card

lemma Score.lift [Fintype X] (s : A ⊆ B) {D : Finset Y} (h : Score N D A) :
    Score N D B := by
  obtain ⟨S,b⟩ := h
  refine ⟨S,?_⟩
  have sub : doubles N (B ∪ D) S ⊆ doubles N (A ∪ D) S ∪ (B \ A) := by
    intro i hi
    obtain ⟨m,t⟩ := mem_filter.mp hi
    by_cases ok : i ∈ A ∪ D
    · exact mem_union_left _ (mem_filter.mpr ⟨ok,t⟩)
    · rw [mem_union,not_or] at ok
      exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_union.mp m).resolve_right ok.2,ok.1⟩)
  have a := le_trans (card_le_card sub) (card_union_le _ _)
  have u := card_sdiff_add_card_eq_card s
  omega

section

variable [Fintype X]

omit [DecidableEq Y] in
lemma colour_count (A : Finset Y) (e : Y → X × X) (low : ∀ x, deg A e x ≤ 2)
    (c : X → Bool) :
    ∃ S : Finset X, Fintype.card X ≤ S.card + A.card ∧
      (∀ x ∈ S, deg A e x ≤ 1) ∧ (∀ x ∈ S, ∀ y ∈ S, deg A e x = 1 →
        deg A e y = 1 → c x = c y) := by
  let S := fun b => univ.filter fun x => deg A e x = 0 ∨ deg A e x = 1 ∧ c x = b
  have eq (x : X) :
      2 = (if x ∈ S true then 1 else 0) + (if x ∈ S false then 1 else 0) + deg A e x := by
    have k := low x
    rcases (show deg A e x = 0 ∨ deg A e x = 1 ∨ deg A e x = 2 by omega) with h|h|h <;>
      cases t : c x <;> simp [S,h,t]
  have sz : ∑ _ : X, 2 = ∑ x : X, ((if x ∈ S true then 1 else 0) +
      (if x ∈ S false then 1 else 0) + deg A e x) := sum_congr rfl fun _ _ => eq _
  have summ (b) : (∑ x : X, if x ∈ S b then 1 else 0 : ℕ) = (S b).card := by
    rw [← sum_filter]
    simp
  rw [sum_add_distrib,sum_add_distrib,summ,summ,deg_total] at sz
  simp at sz
  obtain ⟨b,hb⟩ : ∃ b, Fintype.card X ≤ (S b).card + A.card := by
    by_cases h : Fintype.card X ≤ (S true).card + A.card
    · exact ⟨true,h⟩
    · exact ⟨false,by omega⟩
  refine ⟨S b,hb,?_,?_⟩
  · intro x hx
    rcases (mem_filter.mp hx).2 with h|h <;> omega
  · intro x hx y hy dx dy
    have q := (mem_filter.mp hx).2
    have t := (mem_filter.mp hy).2
    exact (q.resolve_left (by omega)).2.trans (t.resolve_left (by omega)).2.symm

end

lemma Clean.hit (cl : Clean N A e) (r : Run N A e) (sz : ∀ i ∈ A, (N i).card ≤ 3)
    (hi : i ∈ A) (hx : x ∈ N i) (hy : y ∈ N i) (xy : x ≠ y)
    (dx : deg A e x ≤ 1) (dy : deg A e y ≤ 1) :
    deg A e x = 1 ∧ deg A e y = 1 ∧ (Aim N A e x y ∨ Aim N A e y x) := by
  have atLink (u w v) (p : Joins e i u w) (hu : deg A e u ≤ 1)
      (hv : deg A e v ≤ 1) (vz : v ∈ N i) (ne : u ≠ v) :
      deg A e u = 1 ∧ deg A e v = 1 ∧ Aim N A e u v := by
    have d := r.view_deg hi p
    have us : deg A e u = 1 := by omega
    have vs : deg A e v = 1 := by
      by_cases h : w = v
      · subst w
        omega
      · have := cl _ hi _ _ p us _ vz ne h
        have := r.thin w
        omega
    exact ⟨us,vs,ne,vs,i,hi,w,p,vz⟩
  have z : (∃ w, Joins e i x w) ∨ (∃ w, Joins e i y w) := by
    by_contra! bad
    have f (u) (b : ∀ w, ¬ Joins e i u w) : (e i).1 ≠ u ∧ (e i).2 ≠ u := by
      constructor
      · rintro rfl
        exact b _ (Or.inl (Prod.eta _).symm)
      · rintro rfl
        exact b _ (Or.inr (Prod.eta _).symm)
    obtain ⟨lx,rx⟩ := f x bad.1
    obtain ⟨ly,ry⟩ := f y bad.2
    have s := r.inside i hi
    exact xy (rank_three (sz i hi) s.1 s.2 hx hy (r.tree.ne hi) lx ly rx ry)
  rcases z with ⟨w,p⟩|⟨w,p⟩
  · obtain ⟨a,b,c⟩ := atLink _ _ _ p dx dy hy xy
    exact ⟨a,b,Or.inl c⟩
  · obtain ⟨a,b,c⟩ := atLink _ _ _ p dy dx hx xy.symm
    exact ⟨b,a,Or.inr c⟩

lemma Stuck.finish (h : Stuck N B A e) (r : Run N A e) (dis : Disjoint B A)
    (hi : i ∈ B) (hx : x ∈ N i) (hy : y ∈ N i) (xy : x ≠ y)
    (dx : deg A e x ≤ 1) (dy : deg A e y ≤ 1) :
    deg A e x = 1 ∧ deg A e y = 1 ∧ (Arrow N A e x y ∨ Arrow N A e y x) := by
  have l := h.same r dis hi hx hy dx dy
  have a : deg A e x = 1 := by
    have u : deg A e x ≠ 0 := fun q => xy (isolated q l)
    omega
  have b : deg A e y = 1 := by
    have u : deg A e y ≠ 0 := fun q => xy.symm (isolated q l.symm)
    omega
  have get {s t} (u : s ∈ N i) (v : t ∈ N i) (w : s ≠ t)
      (ds : deg A e s = 1) (dt : deg A e t = 1)
      (bad : ¬ Aim N A e s t) (z) (g : Aim N A e s z) : False := by
    obtain ⟨sz,dz,j,hj,w',p,hz⟩ := g
    have ne : z ≠ t := by rintro rfl; exact bad ⟨sz,dz,j,hj,w',p,hz⟩
    exact h.shift r dis hi u v ds dt.le w hj p hz dz.le sz.symm ne
  refine ⟨a,b,?_⟩
  by_cases u : Aim N A e x y
  · exact Or.inl (Or.inl u)
  by_cases v : Aim N A e y x
  · exact Or.inr (Or.inl v)
  exact Or.inl (Or.inr ⟨xy,l,get hx hy xy a b u,get hy hx xy.symm b a v⟩)

/-- Local statement about restoring directed cycles. -/
def CanPeel (N : Y → Finset X) : Prop :=
  ∀ {B A : Finset Y} {e : Y → X × X}, Stuck N B A e → Run N A e → Disjoint B A →
    ∀ {ι : Type u} [Fintype ι] [Nonempty ι] {σ : Equiv.Perm ι} {v w : ι → X} {l : ι → Y},
      Wheel N A e σ v w l → ∃ J ⊂ A, Stuck N B J e

lemma Stuck.score [Fintype X] (h : Stuck N B A e) (r : Run N A e)
    (dis : Disjoint B A) (sz : ∀ i ∈ A, (N i).card ≤ 3)
    (peel : CanPeel N) : Score N B A := by
  classical
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    have step (J : Finset Y) (s : J ⊂ A) (b : Stuck N B J e) : Score N B A :=
      Score.lift s.1 (ih J s b (r.sub s.1) (dis.mono_right s.1) (fun j hj => sz j (s.1 hj)))
    by_cases cl : Clean N A e
    swap
    · unfold Clean at cl
      push Not at cl
      obtain ⟨i,hi,x,y,p,d,z,hz,xz,yz,m⟩ := cl
      exact step _ (erase_ssubset hi) (h.peel r dis hi p d hz xz yz (by omega))
    let U := univ.filter fun x => deg A e x = 1
    have tip (x) (hx : x ∈ U) := (mem_filter.mp hx).2
    by_contra bad
    obtain ⟨c,proper⟩ : ∃ c : X → Bool,
        ∀ x ∈ U, ∀ y ∈ U, Arrow N A e x y → c x ≠ c y := by
      apply paint
      · exact fun _ hx _ hy _ hz => cl.unique_arrow r sz (tip _ hx) (tip _ hy) (tip _ hz)
      · rintro x _ (a|b)
        · exact a.1 rfl
        · exact b.1 rfl
      · intro T ft nt p v inj m sq arr
        obtain ⟨w,l,g⟩ := cl.wheel r p v inj (fun t => tip _ (m t)) sq arr
        obtain ⟨J,s,b⟩ := peel h r dis g
        exact bad (step J s b)
    obtain ⟨S,large,small,mono⟩ := colour_count A e r.thin c
    have nil : doubles N (A ∪ B) S = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      obtain ⟨m,t⟩ := mem_filter.mp hi
      obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp t
      obtain ⟨u,a⟩ := mem_inter.mp hx
      obtain ⟨v,b⟩ := mem_inter.mp hy
      obtain ⟨dx,dy,f⟩ : deg A e x = 1 ∧ deg A e y = 1 ∧
          (Arrow N A e x y ∨ Arrow N A e y x) := by
        rcases mem_union.mp m with s|s
        · obtain ⟨dx,dy,t⟩ := cl.hit r sz s u v ne (small x a) (small y b)
          exact ⟨dx,dy,t.imp Or.inl Or.inl⟩
        · exact h.finish r dis s u v ne (small x a) (small y b)
      have xu : x ∈ U := mem_filter.mpr ⟨mem_univ _,dx⟩
      have yu : y ∈ U := mem_filter.mpr ⟨mem_univ _,dy⟩
      have same := mono x a y b dx dy
      exact f.elim (fun q => proper x xu y yu q same)
        (fun q => proper y yu x xu q same.symm)
    exact bad ⟨S,by simpa [nil] using large⟩

section Extend

variable {ι : Type u}

/-- A closed collection has no occurrence whose old component contains
only that occurrence. Such a collection is necessary for a new cycle. -/
def Closed (A : Finset Y) (e : Y → X × X) (T : Finset ι) (p q : ι → X) : Prop :=
  ∀ i ∈ T,
    (Link A e (p i) (q i) ∨ ∃ j ∈ T, j ≠ i ∧
      (Link A e (p i) (p j) ∨ Link A e (p i) (q j))) ∧
    (Link A e (q i) (p i) ∨ ∃ j ∈ T, j ≠ i ∧
      (Link A e (q i) (p j) ∨ Link A e (q i) (q j)))

variable {T : Finset ι} {p q : ι → X} {l : ι → Y}

omit [DecidableEq X] in
lemma away (s : ∀ j ∈ T, ¬ Link A e x (p j) ∧ ¬ Link A e x (q j))
    (g : ∀ i ∈ A, f i = e i) (d : ∀ j ∈ T, f (l j) = (p j,q j))
    (h : Link (A ∪ T.image l) f x y) : Link A e x y := by
  apply (h (Link A e x) ?_).mp (.refl _ _ _)
  intro k hk
  rcases mem_union.mp hk with u|u
  · rw [g _ u]
    exact Link.flat A e x _ u
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp u
    rw [d _ hj]
    exact iff_of_false (s j hj).1 (s j hj).2

omit [DecidableEq X] in
lemma extend_forest (h : Forest A e) (g : ∀ i ∈ A, f i = e i)
    (d : ∀ j ∈ T, f (l j) = (p j,q j))
    (inj : Function.Injective l) (out : ∀ j, l j ∉ A)
    (ok : ∀ J ⊆ T, J.Nonempty → ¬ Closed A e J p q) :
    Forest (A ∪ T.image l) f := by
  classical
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with rfl|ex
    · simpa using h.congr (fun i hi => (g i hi).symm)
    have one := ok T (Subset.refl _) ex
    unfold Closed at one
    obtain ⟨i,bad⟩ := not_forall.mp one
    obtain ⟨hi,free⟩ := Classical.not_imp.mp bad
    have sub := erase_subset i T
    have prev := ih (T.erase i) (erase_ssubset hi) (fun j hj => d j (sub hj))
      (fun J js => ok J (js.trans sub))
    have dis : l i ∉ A ∪ (T.erase i).image l := by
      intro u
      obtain ⟨j,hj,t⟩ := mem_image.mp ((mem_union.mp u).resolve_left (out i))
      exact (mem_erase.mp hj).1 (inj t)
    have eq : A ∪ T.image l = insert (l i) (A ∪ (T.erase i).image l) := by
      rw [← union_insert,← image_insert,insert_erase hi]
    rw [eq]
    apply prev.insert dis
    rw [d i hi]
    intro link
    apply free
    constructor
    · by_contra! u
      apply u.1
      refine away (p := p) (q := q) ?_ g (fun j hj => d j (sub hj)) link
      intro j hj
      exact u.2 j (sub hj) (mem_erase.mp hj).1
    · by_contra! u
      apply u.1
      refine away (p := p) (q := q) ?_ g (fun j hj => d j (sub hj)) link.symm
      intro j hj
      exact u.2 j (sub hj) (mem_erase.mp hj).1

end Extend

section Extend

variable {ι : Type u} [Fintype ι] [Nonempty ι]

noncomputable def count (p : ι → X) (x : X) : ℕ := ∑ i, tick x (p i)

omit [Nonempty ι] in
lemma count_at {p : ι → X} (h : Function.Injective p) (i : ι) : count p (p i) = 1 := by
  classical
  unfold count
  rw [sum_eq_single_of_mem i (mem_univ _) (fun j _ ne => tick_diff (fun t => ne (h t.symm))),
    tick_same]

omit [Nonempty ι] in
lemma count_zero {p : ι → X} (h : ∀ i, x ≠ p i) : count p x = 0 :=
  sum_eq_zero (fun i _ => tick_diff (h i))

omit [Nonempty ι] in
lemma count_hit {p : ι → X} (i : ι) : 0 < count p (p i) := by
  have z := single_le_sum (f := fun j => tick (p i) (p j))
    (fun _ _ => Nat.zero_le _) (mem_univ i)
  rw [tick_same] at z
  exact z

omit [Nonempty ι] in
lemma add_degree (l : ι → Y) (p q : ι → X) (inj : Function.Injective l)
    (u : ∀ i, Joins e (l i) (p i) (q i)) (t : X) :
    deg (univ.image l) e t = count p t + count q t := by
  classical
  unfold deg count
  rw [sum_image inj.injOn,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rcases u i with eq|eq
  · rw [eq]
  · rw [eq,add_comm]

lemma Run.grow (r : Run N A e)
    (l : ι → Y) (p q : ι → X) (inj : Function.Injective l) (out : ∀ j, l j ∉ A)
    (inside : ∀ j, p j ∈ N (l j) ∧ q j ∈ N (l j))
    (cap : ∀ x, deg A e x + count p x + count q x ≤ 2)
    (ok : ∀ (J : Finset ι), J.Nonempty → ¬ Closed A e J p q) :
    ∃ f, Run N (A ∪ univ.image l) f ∧
      ∀ t, deg (A ∪ univ.image l) f t = deg A e t + count p t + count q t := by
  classical
  let f := fun i => if i ∈ A then e i else (p (Function.invFun l i), q (Function.invFun l i))
  have g (i) (hi : i ∈ A) : f i = e i := ite_eq_left hi
  have z (j) : f (l j) = (p j,q j) := by
    simp only [f,ite_eq_right (out j),Function.leftInverse_invFun inj j]
  have sep : Disjoint A (univ.image l) := by
    apply disjoint_right.mpr
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact out j
  have d (t) : deg (A ∪ univ.image l) f t = deg A e t + count p t + count q t := by
    rw [deg_union sep,deg_congr g,add_degree l p q inj (fun j => Or.inl (z j)),add_assoc]
  refine ⟨f,⟨?_,fun t => by rw [d]; exact cap t,?_⟩,d⟩
  · intro i hi
    rcases mem_union.mp hi with a|a
    · rw [g i a]
      exact r.inside i a
    · obtain ⟨j,_,rfl⟩ := mem_image.mp a
      rw [z]
      exact inside j
  · exact extend_forest r.tree g (fun j _ => z j) inj out (fun J _ => ok J)

end Extend

/-- Old forest plus the free slots after all directed cycle links are
removed. D specifies the slots at w which have already been taken.
The capacity c is the desired lower bound on the final degrees. -/
structure Layout {ι : Type u} [Fintype ι] [DecidableEq ι]
    (N : Y → Finset X) (A : Finset Y) (e : Y → X × X)
    (σ : Equiv.Perm ι) (v w : ι → X) (D : Finset ι) (c : X → ℕ) : Prop where
  forest : Run N A e
  large : ∀ i, σ (σ i) ≠ i
  inj : Function.Injective v
  sep : ∀ i j, v i ≠ w j
  target : ∀ i, c (v i) = 1
  fill : ∀ x, (∀ i, x ≠ v i) →
    c x ≤ deg A e x + ∑ j ∈ univ \ D, tick x (w j) ∧
    deg A e x + ∑ j ∈ univ \ D, tick x (w j) ≤ 2

/-- The replacement need only use the three prescribed points of each label. -/
def Replace {ι : Type u} [Fintype ι] (A : Finset Y) (e : Y → X × X)
    (σ : Equiv.Perm ι) (v w : ι → X) (c : X → ℕ) : Prop :=
  ∃ p q : ι → X, (∀ i, p i ∈ ({v i, v (σ i),w i} : Finset X) ∧
      q i ∈ ({v i, v (σ i),w i} : Finset X)) ∧
    (∀ t, c t ≤ deg A e t + count p t + count q t ∧ deg A e t + count p t + count q t ≤ 2) ∧
    ∀ J : Finset ι, J.Nonempty → ¬ Closed A e J p q

section

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {σ : Equiv.Perm ι}
variable {v w : ι → X} {D T J : Finset ι} {a b i j k : ι} {c : X → ℕ}

lemma Layout.ne (r : Layout N A e σ v w D c) (i) : σ i ≠ i := by
  intro h
  exact r.large i (by rw [h,h])

lemma Layout.back (r : Layout N A e σ v w D c) :
    Layout N A e σ.symm v (w ∘ σ.symm) (D.image σ) c := by
  refine ⟨r.forest,?_,r.inj,fun i j => r.sep i _,r.target,?_⟩
  · intro i h
    apply r.large i
    simpa using (congrArg σ (congrArg σ h)).symm
  · intro x hx
    have eq : (univ \ D.image σ) = (univ \ D).image σ := by
      ext i
      simp only [mem_sdiff,mem_univ,true_and,mem_image]
      constructor
      · exact fun h => ⟨σ.symm i,fun a => h ⟨_,a,σ.apply_symm_apply i⟩,σ.apply_symm_apply i⟩
      · rintro ⟨j,n,rfl⟩ ⟨k,u,z⟩
        exact n (σ.injective z ▸ u)
    rw [eq,sum_image σ.injective.injOn]
    simpa using r.fill x hx

omit [DecidableEq ι] [DecidableEq Y] in
lemma Replace.back (r : Replace A e σ.symm v (w ∘ σ.symm) c) :
    Replace A e σ v w c := by
  obtain ⟨p,q,m,g,f⟩ := r
  refine ⟨p ∘ σ,q ∘ σ,?_,?_,?_⟩
  · intro i
    have h := m (σ i)
    simp only [Function.comp_apply,Equiv.symm_apply_apply,mem_insert,mem_singleton] at h ⊢
    tauto
  · intro x
    have same (z : ι → X) : count (z ∘ σ) x = count z x :=
      Equiv.sum_comp σ (fun i => tick x (z i))
    rw [same,same]
    exact g x
  · classical
    intro J ne h
    apply f (J.image σ) (ne.image σ)
    intro t ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    obtain ⟨a,b⟩ := h i hi
    constructor
    · rcases a with u|⟨j,hj,d,z⟩
      · exact Or.inl u
      · exact Or.inr ⟨σ j,mem_image_of_mem σ hj,σ.injective.ne d,z⟩
    · rcases b with u|⟨j,hj,d,z⟩
      · exact Or.inl u
      · exact Or.inr ⟨σ j,mem_image_of_mem σ hj,σ.injective.ne d,z⟩

/-- The labels in T point forward instead of to their own terminal.
Labels in D join two terminals. -/
def front (σ : Equiv.Perm ι) (v : ι → X) (T : Finset ι) (i : ι) : X :=
  if i ∈ T then v (σ i) else v i

def rear (σ : Equiv.Perm ι) (v w : ι → X) (D : Finset ι) (i : ι) : X :=
  if i ∈ D then v (σ i) else w i

lemma Layout.countV (r : Layout N A e σ v w D c) (T : Finset ι) (i : ι) :
    count (front σ v T) (v i) + count (rear σ v w D) (v i) =
      (if i ∈ T then 0 else 1) + (if σ.symm i ∈ T then 1 else 0) +
      (if σ.symm i ∈ D then 1 else 0) := by
  have u (j : ι) : tick (v i) (front σ v T j) =
      tick j i * (if i ∈ T then 0 else 1) + tick j (σ.symm i) * (if σ.symm i ∈ T then 1 else 0) := by
    have p : v i = v j ↔ j = i := r.inj.eq_iff.trans eq_comm
    have q : v i = v (σ j) ↔ j = σ.symm i := r.inj.eq_iff.trans (eq_comm.trans σ.eq_symm_apply.symm)
    simp only [front,tick]
    by_cases h : j ∈ T <;> simp only [h,ite_true,ite_false,p,q] <;> split_ifs <;> grind
  have z (j : ι) : tick (v i) (rear σ v w D j) =
      tick j (σ.symm i) * (if σ.symm i ∈ D then 1 else 0) := by
    have q : v i = v (σ j) ↔ j = σ.symm i := r.inj.eq_iff.trans (eq_comm.trans σ.eq_symm_apply.symm)
    by_cases h : j ∈ D <;> simp only [rear,tick,h,ite_true,ite_false,r.sep,q] <;> split_ifs <;> grind
  have s (j : ι) (t : ℕ) : (∑ k, tick k j * t) = t := by
    rw [sum_eq_single_of_mem j (mem_univ _) (fun m _ ne => by rw [tick_diff ne,Nat.zero_mul]),tick_same,Nat.one_mul]
  simp only [count,u,z,sum_add_distrib,s]

lemma Layout.countW (r : Layout N A e σ v w D c) (T : Finset ι) (x : X) (hx : ∀ i, x ≠ v i) :
    c x ≤ deg A e x + count (front σ v T) x + count (rear σ v w D) x ∧
    deg A e x + count (front σ v T) x + count (rear σ v w D) x ≤ 2 := by
  have u : count (front σ v T) x = 0 :=
    count_zero fun i => by unfold front; split <;> exact hx _
  have z : count (rear σ v w D) x = ∑ i ∈ univ \ D, tick x (w i) := by
    rw [show (univ \ D) = univ.filter (fun i => i ∉ D) by ext; simp,sum_filter]
    unfold count
    apply sum_congr rfl
    intro i _
    by_cases h : i ∈ D <;> simp [rear,h,tick_diff (hx _)]
  rw [u,add_zero,z]
  exact r.fill _ hx

end

section

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {σ : Equiv.Perm ι}
variable {v w : ι → X} {D T J : Finset ι} {a b i j k : ι} {c : X → ℕ}

/-- Marks for a once-used terminal and for each available end slot at w. -/
def site (v w : ι → X) : ι ⊕ ι → X := Sum.elim v w

def Mark (A : Finset Y) (e : Y → X × X) (v : ι → X) (D : Finset ι) : ι ⊕ ι → Prop
  | .inl i => deg A e (v i) = 1
  | .inr i => i ∉ D

def Match (A : Finset Y) (e : Y → X × X) (v w : ι → X) (D : Finset ι)
    (x y : ι ⊕ ι) : Prop :=
  x ≠ y ∧ Mark A e v D x ∧ Mark A e v D y ∧ Link A e (site v w x) (site v w y)

variable {p q t : ι ⊕ ι}

omit [DecidableEq Y] [Fintype ι] [DecidableEq ι] in
lemma Match.swap (h : Match A e v w D p q) : Match A e v w D q p :=
  ⟨h.1.symm,h.2.2.1,h.2.1,h.2.2.2.symm⟩

lemma Layout.slotBound (r : Layout N A e σ v w D c) {W : Finset ι}
    (s : ∀ i ∈ W, i ∉ D ∧ x = w i) : deg A e x + W.card ≤ 2 := by
  rcases W.eq_empty_or_nonempty with eq|⟨i,hi⟩
  · simpa [eq] using r.forest.thin x
  have eq := (s i hi).2
  have nx (j) : x ≠ v j := eq.symm ▸ (r.sep j i).symm
  have u := (r.fill x nx).2
  have v' : W ⊆ univ \ D := fun j hj => mem_sdiff.mpr ⟨mem_univ _,(s j hj).1⟩
  have q : W.card = ∑ j ∈ W, tick x (w j) := by
    calc
      W.card = ∑ _j ∈ W, 1 := by simp
      _ = _ := sum_congr rfl fun j hj => by rw [(s j hj).2,tick_same]
  rw [q]
  exact le_trans (Nat.add_le_add_left (sum_le_sum_of_subset_of_nonneg v'
    (fun _ _ _ => Nat.zero_le _)) _) u

lemma Layout.mark_deg (r : Layout N A e σ v w D c)
    (m : Mark A e v D p) : deg A e (site v w p) ≤ 1 := by
  cases p with
  | inl i => exact Nat.le_of_eq m
  | inr i =>
    change i ∉ D at m
    have t := r.slotBound (x := w i) (W := {i}) (by simp [m])
    change deg A e (w i) ≤ 1
    rw [card_singleton] at t
    omega

lemma Layout.collide (r : Layout N A e σ v w D c)
    (mp : Mark A e v D p) (mq : Mark A e v D q)
    (ne : p ≠ q) (eq : site v w p = site v w q) :
    deg A e (site v w p) = 0 := by
  cases p with
  | inl i =>
    cases q with
    | inl j => exact (ne (congrArg Sum.inl (r.inj eq))).elim
    | inr j => exact (r.sep i j eq).elim
  | inr i =>
    cases q with
    | inl j => exact (r.sep j i eq.symm).elim
    | inr j =>
      have ij : i ≠ j := fun h => ne (congrArg Sum.inr h)
      change i ∉ D at mp
      change j ∉ D at mq
      change w i = w j at eq
      have g := r.slotBound (x := w i) (W := {i,j}) (by
        intro z hz
        simp only [mem_insert,mem_singleton] at hz
        rcases hz with rfl|rfl
        · exact ⟨mp,rfl⟩
        · exact ⟨mq,eq⟩)
      have two : ({i,j} : Finset ι).card = 2 := by simp [ij]
      change deg A e (w i) = 0
      omega

lemma Layout.unique (r : Layout N A e σ v w D c)
    (u : Match A e v w D p q) (z : Match A e v w D p t) : q = t := by
  by_contra qt
  obtain ⟨pq,mp,mq,h⟩ := u
  obtain ⟨pt,_,mt,k⟩ := z
  have zero : deg A e (site v w p) = 0 := by
    by_cases a : site v w p = site v w q
    · exact r.collide mp mq pq a
    by_cases b : site v w p = site v w t
    · exact r.collide mp mt pt b
    have e' := r.forest.mate (r.mark_deg mp) (r.mark_deg mq) (r.mark_deg mt) a b h k
    exact (a (isolated (r.collide mq mt qt e') h.symm).symm).elim
  have eq := isolated zero h
  have et := isolated zero k
  have right (s : ι ⊕ ι) (m : Mark A e v D s)
      (e' : site v w p = site v w s) : ∃ i, s = Sum.inr i := by
    cases s with
    | inl i =>
      rw [e'] at zero
      change deg A e (v i) = 1 at m
      exact (Nat.zero_ne_one (zero.symm.trans m)).elim
    | inr i => exact ⟨i,rfl⟩
  obtain ⟨i,ei⟩ := right p mp rfl
  obtain ⟨j,ej⟩ := right q mq eq
  obtain ⟨k',ek⟩ := right t mt et
  subst p q t
  have ij : i ≠ j := fun a => pq (congrArg Sum.inr a)
  have ik : i ≠ k' := fun a => pt (congrArg Sum.inr a)
  have jk : j ≠ k' := fun a => qt (congrArg Sum.inr a)
  have v3 := r.slotBound (x := w i) (W := {i,j,k'}) (by
    intro s hs
    simp only [mem_insert,mem_singleton] at hs
    rcases hs with rfl|rfl|rfl
    · exact ⟨mp,rfl⟩
    · exact ⟨mq,eq⟩
    · exact ⟨mt,et⟩)
  have three : ({i,j,k'} : Finset ι).card = 3 := by simp [ij,ik,jk]
  omega

end

section

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {σ : Equiv.Perm ι}
variable {v w : ι → X} {D T J : Finset ι} {a b i j k : ι} {c : X → ℕ}

/-- A forward move uses a terminal which is isolated before insertion. -/
structure Shift (A : Finset Y) (e : Y → X × X)
    (σ : Equiv.Perm ι) (v : ι → X) (D T : Finset ι) : Prop where
  apart : Disjoint T D
  fresh : ∀ i ∈ T ∪ D, deg A e (v (σ i)) = 0
  enough : ∀ i ∈ T, deg A e (v i) ≠ 0 ∨ σ.symm i ∈ T ∪ D
  full : ∀ i, deg A e (v i) = 2 → i ∈ T

lemma Layout.safe (r : Layout N A e σ v w D c)
    (u : Shift A e σ v D T)
    (ok : ∀ J : Finset ι, J.Nonempty → ¬ Closed A e J (front σ v T) (rear σ v w D)) :
    Replace A e σ v w c := by
  refine ⟨front σ v T,rear σ v w D,?_,?_,ok⟩
  · intro i
    constructor
    · unfold front
      split <;> simp
    · unfold rear
      split <;> simp
  intro x
  by_cases h : ∃ i, x = v i
  swap
  · exact r.countW T _ (not_exists.mp h)
  obtain ⟨i,rfl⟩ := h
  rw [r.target,add_assoc,r.countV]
  by_cases z : σ.symm i ∈ T ∪ D
  · have t := u.fresh _ z
    rw [Equiv.apply_symm_apply] at t
    rcases mem_union.mp z with m|m
    · have f := disjoint_left.mp u.apart m
      rw [t,ite_eq_left m,ite_eq_right f]
      split <;> decide
    · have f := disjoint_right.mp u.apart m
      rw [t,ite_eq_left m,ite_eq_right f]
      split <;> decide
  · rw [mem_union,not_or] at z
    rw [ite_eq_right z.1,ite_eq_right z.2]
    have cap := r.forest.thin (v i)
    split
    next m =>
      have h := u.enough _ m
      rw [mem_union] at h
      have : deg A e (v i) ≠ 0 := h.resolve_right (not_or.mpr z)
      omega
    next m =>
      have : deg A e (v i) ≠ 2 := fun t => m (u.full i t)
      omega

/-- Marks used by a specified subcollection J of the new links. -/
def Live (A : Finset Y) (e : Y → X × X) (v : ι → X) (D T J : Finset ι) :
    ι ⊕ ι → Prop
  | .inl i => i ∈ J ∧ i ∉ T ∧ deg A e (v i) = 1
  | .inr i => i ∈ J ∧ i ∉ D

omit [Fintype ι] [DecidableEq ι] [DecidableEq Y] in
lemma Live.mark {s : ι ⊕ ι} (u : Live A e v D T J s) : Mark A e v D s := by
  cases s with
  | inl i => exact u.2.2
  | inr i => exact u.2

/-- Necessary conditions on a collection of new links closing into cycles. -/
structure Jam (A : Finset Y) (e : Y → X × X) (σ : Equiv.Perm ι)
    (v w : ι → X) (D T J : Finset ι) : Prop where
  some : J.Nonempty
  pred : ∀ i ∈ J, i ∉ T → deg A e (v i) = 0 → σ.symm i ∈ J ∧ σ.symm i ∈ T ∪ D
  succ : ∀ i ∈ J, i ∈ T ∪ D → σ i ∈ J ∧ σ i ∉ T
  mate : ∀ p, Live A e v D T J p → ∃ q, Live A e v D T J q ∧ Match A e v w D p q

lemma Layout.activeV (r : Layout N A e σ v w D c) {s : ι ⊕ ι}
    (h : Mark A e v D s) (lk : Link A e (site v w s) (v i)) : deg A e (v i) ≠ 0 := by
  intro d
  have eq := isolated d lk.symm
  cases s with
  | inl j =>
    change v i = v j at eq
    change deg A e (v j) = 1 at h
    rw [eq,h] at d
    contradiction
  | inr j => exact r.sep _ _ eq

lemma Layout.activeF (r : Layout N A e σ v w D c) (u : Shift A e σ v D T)
    {s : ι ⊕ ι} (h : Mark A e v D s) (m : i ∈ J)
    (lk : Link A e (site v w s) (front σ v T i)) :
    Live A e v D T J (.inl i) ∧ Link A e (site v w s) (v i) := by
  unfold front at lk
  split at lk
  next t => exact (r.activeV h lk (u.fresh _ (mem_union_left _ t))).elim
  next t =>
    have n := r.activeV h lk
    have g : deg A e (v i) ≠ 2 := fun a => t (u.full _ a)
    have := r.forest.thin (v i)
    exact ⟨⟨m,t,by omega⟩,lk⟩

lemma Layout.activeR (r : Layout N A e σ v w D c) (u : Shift A e σ v D T)
    {s : ι ⊕ ι} (h : Mark A e v D s) (m : i ∈ J)
    (lk : Link A e (site v w s) (rear σ v w D i)) :
    Live A e v D T J (.inr i) ∧ Link A e (site v w s) (w i) := by
  unfold rear at lk
  split at lk
  next t => exact (r.activeV h lk (u.fresh _ (mem_union_right _ t))).elim
  next t => exact ⟨⟨m,t⟩,lk⟩

lemma Layout.active (r : Layout N A e σ v w D c) (u : Shift A e σ v D T)
    (f : Closed A e J (front σ v T) (rear σ v w D))
    (s : ι ⊕ ι) (h : Live A e v D T J s) :
    ∃ t, Live A e v D T J t ∧ Match A e v w D s t := by
  have a := h.mark
  have fromF (j) (m : j ∈ J) (ne : s ≠ Sum.inl j)
      (t : Link A e (site v w s) (front σ v T j)) :
      ∃ t, Live A e v D T J t ∧ Match A e v w D s t := by
    obtain ⟨p,l⟩ := r.activeF u a m t
    exact ⟨_,p,ne,a,p.mark,l⟩
  have fromR (j) (m : j ∈ J) (ne : s ≠ Sum.inr j)
      (t : Link A e (site v w s) (rear σ v w D j)) :
      ∃ t, Live A e v D T J t ∧ Match A e v w D s t := by
    obtain ⟨p,l⟩ := r.activeR u a m t
    exact ⟨_,p,ne,a,p.mark,l⟩
  cases s with
  | inl i =>
    have k := (f i h.1).1
    rw [show front σ v T i = v i from ite_eq_right h.2.1] at k
    rcases k with k|⟨j,m,d,k|k⟩
    · exact fromR i h.1 (by simp) k
    · exact fromF j m (by simp [Ne.symm d]) k
    · exact fromR j m (by simp) k
  | inr i =>
    have k := (f i h.1).2
    rw [show rear σ v w D i = w i from ite_eq_right h.2] at k
    rcases k with k|⟨j,m,d,k|k⟩
    · exact fromF i h.1 (by simp) k
    · exact fromF j m (by simp) k
    · exact fromR j m (by simp [Ne.symm d]) k

end

section

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {σ : Equiv.Perm ι}
variable {v w : ι → X} {D T J : Finset ι} {a b i j k : ι} {c : X → ℕ}

lemma Layout.twice (r : Layout N A e σ v w D c) (u : Shift A e σ v D T)
    (f : Closed A e J (front σ v T) (rear σ v w D))
    (hi : i ∈ J) (d : deg A e (v k) = 0)
    (eq : v k = front σ v T i ∨ v k = rear σ v w D i) :
    ∃ j ∈ J, j ≠ i ∧ (k = j ∧ j ∉ T ∨ k = σ j ∧ j ∈ T ∪ D) := by
  have ne : front σ v T i ≠ rear σ v w D i := by
    unfold front rear
    split_ifs with t z
    · exact (disjoint_left.mp u.apart t z).elim
    · exact r.sep _ _
    · exact fun b => r.ne i (r.inj b.symm)
    · exact r.sep _ _
  have q : ∃ j ∈ J, j ≠ i ∧ (Link A e (v k) (front σ v T j) ∨
      Link A e (v k) (rear σ v w D j)) := by
    rcases eq with b|b
    · have p := (f i hi).1
      rw [← b] at p
      exact p.resolve_left (fun h => ne (b.symm.trans (isolated d h)))
    · have p := (f i hi).2
      rw [← b] at p
      exact p.resolve_left (fun h => ne ((isolated d h).symm.trans b))
  obtain ⟨j,m,ji,z⟩ := q
  refine ⟨j,m,ji,?_⟩
  rcases z with z|z
  · have g := isolated d z
    unfold front at g
    split at g
    next t => exact Or.inr ⟨r.inj g,mem_union_left _ t⟩
    next t => exact Or.inl ⟨r.inj g,t⟩
  · have g := isolated d z
    unfold rear at g
    split at g
    next t => exact Or.inr ⟨r.inj g,mem_union_right _ t⟩
    next => exact (r.sep _ _ g).elim

lemma Layout.useShift (r : Layout N A e σ v w D c) (u : Shift A e σ v D T)
    (no : ∀ J, ¬ Jam A e σ v w D T J) : Replace A e σ v w c := by
  apply r.safe u
  intro J non f
  apply no J
  refine ⟨non,?_,?_,r.active u f⟩
  · intro i hi t d
    obtain ⟨j,m,ji,k⟩ := r.twice u f hi d (Or.inl (ite_eq_right t).symm)
    rcases k with ⟨h,_⟩|⟨h,hj⟩
    · exact (ji h.symm).elim
    rw [h,Equiv.symm_apply_apply]
    exact ⟨m,hj⟩
  · intro i hi x
    have eq : v (σ i) = front σ v T i ∨ v (σ i) = rear σ v w D i := by
      rcases mem_union.mp x with y|y
      · exact Or.inl (ite_eq_left y).symm
      · exact Or.inr (ite_eq_left y).symm
    obtain ⟨j,m,ji,k⟩ := r.twice u f hi (u.fresh _ x) eq
    rcases k with ⟨h,hj⟩|⟨h,_⟩
    · rw [h]
      exact ⟨m,hj⟩
    exact (ji (σ.injective h.symm)).elim

lemma Jam.force (h : Jam A e σ v w D T J) (r : Layout N A e σ v w D c)
    {p q : ι ⊕ ι} (m : Match A e v w D p q) (g : Live A e v D T J p) :
    Live A e v D T J q := by
  obtain ⟨k,t,u⟩ := h.mate _ g
  exact r.unique u m ▸ t

end

section

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {σ : Equiv.Perm ι}
variable {v w : ι → X} {D T J : Finset ι} {a b i j k : ι} {c : X → ℕ}

lemma Layout.normal (r : Layout N A e σ v w D c)
    (deg1 : ∀ i, deg A e (v i) ≤ 1) (fr : ∀ i ∈ D, deg A e (v (σ i)) = 0) :
    Replace A e σ v w c ∨ ∃ J, Jam A e σ v w D ∅ J := by
  by_cases g : ∃ J, Jam A e σ v w D ∅ J
  · exact Or.inr g
  left
  refine r.useShift (T := ∅) ⟨by simp,?_,by simp,?_⟩ (not_exists.mp g)
  · simpa using fr
  · intro i h
    specialize deg1 i
    omega

omit [DecidableEq Y] [Fintype ι] in
lemma Jam.pair (h : Jam A e σ v w D T J) {p q : ι ⊕ ι}
    (one : Live A e v D T J p) (all : ∀ s, Live A e v D T J s → s = p ∨ s = q) :
    Match A e v w D p q := by
  obtain ⟨z,u,m⟩ := h.mate p one
  have b := (all z u).resolve_left m.1.symm
  exact b ▸ m

lemma Layout.noTip (r : Layout N A e σ v w D c)
    (nil : ∀ i, deg A e (v i) = 0) (le : D.card ≤ 2) :
    Replace A e σ v w c := by
  rcases r.normal (fun i => (nil i).le.trans (by decide)) (fun _ _ => nil _) with g|⟨J,h⟩
  · exact g
  have next (i) (hi : i ∈ J) : σ.symm i ∈ J ∧ σ.symm i ∈ D := by
    simpa using h.pred i hi (notMem_empty _) (nil i)
  obtain ⟨i,m⟩ := h.some
  obtain ⟨a,b⟩ := next i m
  obtain ⟨d,u⟩ := next _ a
  obtain ⟨_,t⟩ := next _ d
  let s := σ.symm
  have sub : ({s i,s (s i),s (s (s i))} : Finset ι) ⊆ D := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> assumption
  have c3 : ({s i,s (s i),s (s (s i))} : Finset ι).card = 3 := by
    have n1 : s i ≠ s (s i) := (r.back.ne _).symm
    have n2 : s i ≠ s (s (s i)) := (r.back.large _).symm
    have n3 : s (s i) ≠ s (s (s i)) := (r.back.ne _).symm
    simp [n1,n2,n3]
  have := card_le_card sub
  omega

lemma Layout.singleFail (r : Layout N A e σ v w D c)
    (x : deg A e (v a) = 1) (nil : ∀ i, i ≠ a → deg A e (v i) = 0)
    (le : D.card ≤ 1) (fr : ∀ i ∈ D, σ i ≠ a)
    (bad : ¬ Replace A e σ v w c) :
    Match A e v w D (.inl a) (.inr (if a ∈ D then σ a else a)) := by
  have low (i) : deg A e (v i) ≤ 1 := by
    by_cases n : i = a
    · exact n.symm ▸ x.le
    · rw [nil i n]; decide
  obtain ⟨J,h⟩ := (r.normal low fun i hi => nil _ (fr i hi)).resolve_left bad
  have whereJ (j) (hj : j ∈ J) : j = a ∨ a ∈ D ∧ j = σ a := by
    by_cases z : j = a
    · exact Or.inl z
    obtain ⟨u,d⟩ := h.pred j hj (notMem_empty _) (nil j z)
    rw [empty_union] at d
    have t : σ.symm j = a := by
      by_contra e'
      obtain ⟨_,d'⟩ := h.pred _ u (notMem_empty _) (nil _ e')
      rw [empty_union] at d'
      exact r.back.ne _ (card_le_one.mp le _ d' _ d)
    exact Or.inr ⟨t ▸ d,σ.symm_apply_eq.mp t⟩
  have hit : a ∈ J := by
    obtain ⟨j,m⟩ := h.some
    rcases whereJ j m with e'|⟨_,t⟩
    · exact e' ▸ m
    · have u := (h.pred j m (notMem_empty _) (nil j (by rw [t]; exact r.ne _))).1
      rwa [t,Equiv.symm_apply_apply] at u
  refine h.pair ⟨hit,notMem_empty _,x⟩ ?_
  intro s live
  cases s with
  | inl j =>
    left
    by_cases m : j = a
    · rw [m]
    · have t := live.2.2
      rw [nil _ m] at t
      contradiction
  | inr j =>
    right
    rcases whereJ j live.1 with g|⟨u,t⟩
    · subst j
      rw [ite_eq_right live.2]
    · rw [ite_eq_left u,t]

end

section

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {σ : Equiv.Perm ι}
variable {v w : ι → X} {D T J : Finset ι} {a b i j k : ι} {c : X → ℕ}

omit [DecidableEq Y] [Fintype ι] in
lemma Match.backV
    (m : Match A e v (w ∘ σ.symm) (D.image σ) (.inl i) (.inr j)) :
    Match A e v w D (.inl i) (.inr (σ.symm j)) := by
  refine ⟨by simp,m.2.1,?_,m.2.2.2⟩
  exact fun u => m.2.2.1 (mem_image.mpr ⟨σ.symm j,u,σ.apply_symm_apply j⟩)

lemma Layout.latched (r : Layout N A e σ v w D c)
    (x : deg A e (v a) = 1) (nil : ∀ i, i ≠ a → deg A e (v i) = 0)
    (le : D.card ≤ 1) (da : a ∈ D) : Replace A e σ v w c := by
  have eq : D = {a} := by
    ext i
    rw [mem_singleton]
    exact ⟨fun m => card_le_one.mp le _ m _ da,by rintro rfl; exact da⟩
  subst D
  by_contra bad
  have clash := r.singleFail x nil le (by simpa using r.ne a) bad
  rw [ite_eq_left da] at clash
  have n := r.ne a
  have u := r.large a
  have st : Shift A e σ v {a} {σ a} := by
    refine ⟨by simp [n],?_,?_,?_⟩
    · intro i hi
      simp only [mem_union,mem_singleton] at hi
      rcases hi with rfl|rfl
      · exact nil _ u
      · exact nil _ n
    · intro i hi
      obtain rfl := mem_singleton.mp hi
      simp
    · intro i p
      by_cases m : i = a
      · rw [m,x] at p
        contradiction
      · rw [nil _ m] at p
        contradiction
  apply bad
  apply r.useShift st
  intro J h
  have out : a ∉ J := by
    intro t
    exact (h.succ a t (by simp)).2 (mem_singleton_self _)
  have off : σ a ∉ J := by
    intro t
    have k := h.force r clash.swap (show Live A e v {a} {σ a} J (.inr (σ a)) from
      ⟨t,by simp [n]⟩)
    exact out k.1
  obtain ⟨i,m⟩ := h.some
  have ne : i ≠ a := fun l => out (l ▸ m)
  have nf : i ∉ ({σ a} : Finset ι) := by
    intro l
    exact off (mem_singleton.mp l ▸ m)
  obtain ⟨p,q⟩ := h.pred i m nf (nil i ne)
  simp only [mem_union,mem_singleton] at q
  exact q.elim (fun l => off (l ▸ p)) (fun l => out (l ▸ p))

lemma Layout.oneTip (r : Layout N A e σ v w D c)
    (x : deg A e (v a) = 1) (nil : ∀ i, i ≠ a → deg A e (v i) = 0)
    (le : D.card ≤ 1) : Replace A e σ v w c := by
  by_cases t : a ∈ D
  · exact r.latched x nil le t
  have l : (D.image σ).card ≤ 1 := le_trans card_image_le le
  by_cases u : a ∈ D.image σ
  · exact (r.back.latched x nil l u).back
  by_contra bad
  have fr : ∀ i ∈ D, σ i ≠ a := fun i m k => u (k ▸ mem_image_of_mem σ m)
  have rev : ∀ i ∈ D.image σ, σ.symm i ≠ a := by
    intro i m
    obtain ⟨j,mj,rfl⟩ := mem_image.mp m
    rw [Equiv.symm_apply_apply]
    exact fun k => t (k ▸ mj)
  have p := r.singleFail x nil le fr bad
  have q := r.back.singleFail x nil l rev (fun h => bad h.back)
  rw [ite_eq_right t] at p
  rw [ite_eq_right u] at q
  exact r.back.ne a (Sum.inr.inj (r.unique q.backV p))

end

section

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {σ : Equiv.Perm ι}
variable {v w : ι → X} {D T J : Finset ι} {a b i j k : ι} {c : X → ℕ}

omit [DecidableEq Y] [Fintype ι] in
lemma Jam.bare (_h : Jam A e σ v w ∅ T J) (m : i ∈ J) :
    Live A e v ∅ T J (.inr i) := ⟨m,notMem_empty _⟩

omit [DecidableEq Y] [Fintype ι] in
lemma Jam.prev (h : Jam A e σ v w ∅ T J) (m : i ∈ J) (out : i ∉ T)
    (nil : deg A e (v i) = 0) : σ.symm i ∈ J ∧ σ.symm i ∈ T := by
  simpa using h.pred i m out nil

omit [DecidableEq Y] [Fintype ι] in
lemma Jam.next (h : Jam A e σ v w ∅ T J) (m : i ∈ J) (t : i ∈ T) :
    σ i ∈ J ∧ σ i ∉ T := h.succ i m (mem_union_left _ t)

lemma Layout.fullTip (r : Layout N A e σ v w ∅ c)
    (x : deg A e (v a) = 2) (nil : ∀ i, i ≠ a → deg A e (v i) = 0) :
    Replace A e σ v w c := by
  have n := r.ne a
  have q := r.ne (σ a)
  have z := r.large a
  have eq (i) (d : deg A e (v i) = 2) : i = a := by
    by_contra t
    rw [nil i t] at d
    contradiction
  have get (T : Finset ι) (h : Shift A e σ v ∅ T) (b : ι)
      (uni : ∀ J, Jam A e σ v w ∅ T J → ∀ i ∈ J, i = b ∨ i = σ b)
      (bad : ¬ Replace A e σ v w c) : Match A e v w ∅ (.inr b) (.inr (σ b)) := by
    obtain ⟨J,g⟩ : ∃ J, Jam A e σ v w ∅ T J := by
      by_contra u
      exact bad (r.useShift h (not_exists.mp u))
    have either (p) (l : Live A e v ∅ T J p) :
        p = Sum.inr b ∨ p = Sum.inr (σ b) := by
      cases p with
      | inl j =>
        have d := l.2.2
        by_cases m : j = a
        · rw [m,x] at d
          contradiction
        · rw [nil _ m] at d
          contradiction
      | inr j => exact (uni J g j l.1).imp (congrArg _) (congrArg _)
    obtain ⟨i,t⟩ := g.some
    rcases uni J g i t with k|k
    · exact g.pair (g.bare (k ▸ t)) either
    · exact (g.pair (g.bare (k ▸ t)) (fun p v => (either p v).symm)).swap
  by_contra bad
  have m : Shift A e σ v ∅ {a} := by
    refine ⟨by simp,?_,?_,fun i d => mem_singleton.mpr (eq i d)⟩
    · simpa using nil _ n
    · intro i hi
      obtain rfl := mem_singleton.mp hi
      left
      omega
  have left := get {a} m a (by
    intro J g i hi
    by_cases u : i = a
    · exact Or.inl u
    · have p := (g.prev hi (by simpa using u) (nil _ u)).2
      exact Or.inr (σ.symm_apply_eq.mp (mem_singleton.mp p))) bad
  have t : Shift A e σ v ∅ {a,σ a} := by
    refine ⟨by simp,?_,?_,fun i d => by simp [eq i d]⟩
    · intro i hi
      simp only [union_empty,mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl
      · exact nil _ n
      · exact nil _ z
    · intro i hi
      rcases mem_insert.mp hi with s|s
      · rw [s,x]; simp
      · rw [mem_singleton.mp s]; simp
  have right := get {a,σ a} t (σ a) (by
    intro J g i hi
    have u : a ∉ J := fun e' =>
      (g.next e' (mem_insert_self _ _)).2 (by simp)
    by_cases mem : i ∈ ({a,σ a} : Finset ι)
    · rw [mem_insert,mem_singleton] at mem
      exact Or.inl (mem.resolve_left (fun eq => u (eq ▸ hi)))
    have d : i ≠ a := by rintro rfl; simp at mem
    obtain ⟨s,y⟩ := g.prev hi mem (nil _ d)
    rw [mem_insert,mem_singleton] at y
    exact Or.inr (σ.symm_apply_eq.mp (y.resolve_left (fun eq => u (eq ▸ s))))) bad
  exact z (Sum.inr.inj (r.unique right left.swap))

end

section

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {σ : Equiv.Perm ι}
variable {v w : ι → X} {D T J : Finset ι} {a b i j k : ι} {c : X → ℕ}

/-- Two distinct once-used terminals. -/
structure Two (A : Finset Y) (e : Y → X × X) (v : ι → X) (a b : ι) : Prop where
  ne : a ≠ b
  first : deg A e (v a) = 1
  second : deg A e (v b) = 1
  nil : ∀ i, i ≠ a → i ≠ b → deg A e (v i) = 0

omit [DecidableEq Y] [Fintype ι] [DecidableEq ι] in
lemma Two.swap (d : Two A e v a b) : Two A e v b a :=
  ⟨d.ne.symm,d.second,d.first,fun i u t => d.nil i t u⟩

omit [DecidableEq Y] [Fintype ι] [DecidableEq ι] in
lemma Two.small (d : Two A e v a b) (i) : deg A e (v i) ≤ 1 := by
  by_cases m : i = a
  · rw [m,d.first]
  by_cases n : i = b
  · rw [n,d.second]
  rw [d.nil _ m n]; decide

def Clashes (A : Finset Y) (e : Y → X × X) (v w : ι → X) (a b : ι) : Prop :=
  let R := Match A e v w ∅
  R (.inl a) (.inr a) ∨ R (.inl b) (.inr b) ∨
    R (.inl a) (.inl b) ∧ R (.inr a) (.inr b) ∨
    R (.inl a) (.inr b) ∧ R (.inl b) (.inr a)

lemma Layout.clashes (r : Layout N A e σ v w ∅ c) (d : Two A e v a b)
    (bad : ¬ Replace A e σ v w c) : Clashes A e v w a b := by
  obtain ⟨J,h⟩ := (r.normal d.small (by simp)).resolve_left bad
  have sub (i) (hi : i ∈ J) : i = a ∨ i = b := by
    by_contra! k
    exact (notMem_empty _) (h.prev hi (notMem_empty _) (d.nil i k.1 k.2)).2
  let R := Match A e v w ∅
  have key {s} (t : Live A e v ∅ ∅ J s) :
      R s (.inl a) ∨ R s (.inr a) ∨ R s (.inl b) ∨ R s (.inr b) := by
    obtain ⟨q,g,m⟩ := h.mate _ t
    cases q with
    | inl i =>
      rcases sub _ g.1 with rfl|rfl
      · exact .inl m
      · exact .inr (.inr (.inl m))
    | inr i =>
      rcases sub _ g.1 with rfl|rfl
      · exact .inr (.inl m)
      · exact .inr (.inr (.inr m))
  change R (.inl a) (.inr a) ∨ R (.inl b) (.inr b) ∨ _
  by_cases l : R (.inl a) (.inr a)
  · exact .inl l
  by_cases k : R (.inl b) (.inr b)
  · exact .inr (.inl k)
  have both : a ∈ J ∧ b ∈ J := by
    obtain ⟨i,m⟩ := h.some
    rcases sub _ m with rfl|rfl
    · refine ⟨m,?_⟩
      rcases key (h.bare m) with g|g|g|g
      · exact (l g.swap).elim
      · exact (g.1 rfl).elim
      · exact (h.force r g (h.bare m)).1
      · exact (h.force r g (h.bare m)).1
    · refine ⟨?_,m⟩
      rcases key (h.bare m) with g|g|g|g
      · exact (h.force r g (h.bare m)).1
      · exact (h.force r g (h.bare m)).1
      · exact (k g.swap).elim
      · exact (g.1 rfl).elim
  have av : Live A e v ∅ ∅ J (.inl a) := ⟨both.1,notMem_empty _,d.first⟩
  have bv : Live A e v ∅ ∅ J (.inl b) := ⟨both.2,notMem_empty _,d.second⟩
  right; right
  rcases key av with g|g|g|g
  · exact (g.1 rfl).elim
  · contradiction
  · left
    refine ⟨g,?_⟩
    rcases key (h.bare both.1) with m|m|m|m
    · exact (l m.swap).elim
    · exact (m.1 rfl).elim
    · cases r.unique g.swap m.swap
    · exact m
  · right
    refine ⟨g,?_⟩
    rcases key bv with m|m|m|m
    · cases r.unique g m.swap
    · exact m
    · exact (m.1 rfl).elim
    · contradiction

lemma Layout.breakAt (r : Layout N A e σ v w ∅ c) (d : Two A e v a b)
    (gap : σ a ≠ b) (bad : ¬ Replace A e σ v w c) :
    ∃ J, Jam A e σ v w ∅ {a} J ∧
      (a ∈ J ∨ Match A e v w ∅ (.inl b) (.inr b)) ∧
      (a ∈ J ∨ b ∈ J) := by
  have u : Shift A e σ v ∅ {a} := by
    refine ⟨by simp,?_,?_,?_⟩
    · simpa using d.nil _ (r.ne _) gap
    · intro i hi
      left
      rw [mem_singleton.mp hi,d.first]
      decide
    · intro i k
      have := d.small i
      omega
  obtain ⟨J,h⟩ : ∃ J, Jam A e σ v w ∅ {a} J := by
    by_contra no
    exact bad (r.useShift u (not_exists.mp no))
  refine ⟨J,h,?_⟩
  by_cases m : a ∈ J
  · exact ⟨Or.inl m,Or.inl m⟩
  have only (j) (p : j ∈ J) : j = b := by
    have ne : j ≠ a := fun e' => m (e' ▸ p)
    by_contra k
    obtain ⟨t,y⟩ := h.prev p (by simpa using ne) (d.nil _ ne k)
    exact m (mem_singleton.mp y ▸ t)
  obtain ⟨j,t⟩ := h.some
  have bj := only j t
  have mb : b ∈ J := bj ▸ t
  refine ⟨Or.inr ?_,Or.inr mb⟩
  have lb : Live A e v ∅ {a} J (.inl b) := ⟨mb,by simp [d.ne.symm],d.second⟩
  apply h.pair lb
  intro s g
  cases s with
  | inl i => exact Or.inl (congrArg Sum.inl (only i g.1))
  | inr i => exact Or.inr (congrArg Sum.inr (only i g.1))

lemma Layout.parallel (r : Layout N A e σ v w ∅ c) (d : Two A e v a b)
    (p : Match A e v w ∅ (.inl a) (.inl b))
    (q : Match A e v w ∅ (.inr a) (.inr b)) : Replace A e σ v w c := by
  by_contra bad
  have step {i j} (e' : Two A e v i j)
      (m : Match A e v w ∅ (.inl i) (.inl j))
      (n : Match A e v w ∅ (.inr i) (.inr j)) (f : σ i ≠ j) : False := by
    obtain ⟨J,g,_,h⟩ := r.breakAt e' f bad
    have y : j ∈ J := h.elim (fun t => (g.force r n (g.bare t)).1) id
    have u : Live A e v ∅ {i} J (.inl j) := ⟨y,by simp [e'.ne.symm],e'.second⟩
    exact (g.force r m.swap u).2.1 (mem_singleton_self _)
  by_cases eq : σ a = b
  · exact step d.swap p.swap q.swap (by rw [← eq]; exact r.large _)
  · exact step d p q eq

end

section

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {σ : Equiv.Perm ι}
variable {v w : ι → X} {D T J : Finset ι} {a b i j k : ι} {c : X → ℕ}

omit [DecidableEq Y] [Fintype ι] [DecidableEq ι] in
lemma Match.revW (g : Match A e v (w ∘ σ.symm) ∅ (.inl i) (.inr j)) :
    Match A e v w ∅ (.inl i) (.inr (σ.symm j)) :=
  ⟨by simp,g.2.1,notMem_empty _,g.2.2.2⟩

lemma Layout.direct (r : Layout N A e σ v w ∅ c) (d : Two A e v a b)
    (p : Match A e v w ∅ (.inl a) (.inr a)) : Replace A e σ v w c := by
  by_contra bad
  have r' : Layout N A e σ.symm v (w ∘ σ.symm) ∅ c := by simpa using r.back
  have bad' : ¬ Replace A e σ.symm v (w ∘ σ.symm) c := fun l => bad l.back
  have t := r'.clashes d bad'
  rcases t with q|q|⟨u,z⟩|⟨u,z⟩
  · exact r'.ne a (Sum.inr.inj (r.unique q.revW p))
  · have gap : σ a ≠ b := by
      intro f
      have s := q.revW
      have eq : σ.symm b = a := by rw [← f,Equiv.symm_apply_apply]
      rw [eq] at s
      exact d.ne (Sum.inl.inj (r.unique p.swap s.swap))
    obtain ⟨J,g,h,_⟩ := r.breakAt d gap bad
    rcases h with m|m
    · exact (g.force r p.swap (g.bare m)).2.1 (mem_singleton_self _)
    · exact r'.ne b (Sum.inr.inj (r.unique q.revW m))
  · exact bad' (r'.parallel d u z)
  · have gap : σ.symm a ≠ b := by
      intro f
      have e' : σ.symm b = a := Sum.inr.inj (r.unique u.revW p)
      exact r'.large a (by rw [f,e'])
    obtain ⟨J,g,_,h⟩ := r'.breakAt d gap bad'
    have cut : b ∉ J := fun k => (g.force r' u.swap (g.bare k)).2.1 (mem_singleton_self _)
    exact cut (g.force r' z.swap (g.bare (h.resolve_right cut))).1

lemma Layout.twoTips (r : Layout N A e σ v w ∅ c) (d : Two A e v a b) :
    Replace A e σ v w c := by
  by_contra bad
  rcases r.clashes d bad with l|l|⟨p,q⟩|⟨p,_⟩
  · exact bad (r.direct d l)
  · exact bad (r.direct d.swap l)
  · exact bad (r.parallel d p q)
  have r' : Layout N A e σ.symm v (w ∘ σ.symm) ∅ c := by simpa using r.back
  have bad' : ¬ Replace A e σ.symm v (w ∘ σ.symm) c := fun g => bad g.back
  rcases r'.clashes d bad' with k|k|⟨s,t⟩|⟨u,_⟩
  · exact bad' (r'.direct d k)
  · exact bad' (r'.direct d.swap k)
  · exact bad' (r'.parallel d s t)
  · exact r'.ne b (Sum.inr.inj (r.unique u.revW p))

end

section

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {σ : Equiv.Perm ι}
variable {v w : ι → X} {D T J : Finset ι} {a b i j k : ι} {c : X → ℕ}

lemma Layout.solve (r : Layout N A e σ v w D c)
    (bound : D.card + ∑ i, deg A e (v i) ≤ 2) : Replace A e σ v w c := by
  have pay (I : Finset ι) : D.card + ∑ i ∈ I, deg A e (v i) ≤ 2 := by
    exact le_trans (Nat.add_le_add_left (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => Nat.zero_le _)) _) bound
  by_cases some : ∃ i, deg A e (v i) ≠ 0
  swap
  · exact r.noTip (fun i => not_not.mp (not_exists.mp some i)) (by omega)
  obtain ⟨a,m⟩ := some
  have k := r.forest.thin (v a)
  have pair (b) (ba : b ≠ a) : D.card + (deg A e (v b) + deg A e (v a)) ≤ 2 := by
    simpa [ba] using pay {b,a}
  by_cases twice : deg A e (v a) = 2
  · have n := pay {a}
    rw [sum_singleton,twice] at n
    have nil := card_eq_zero.mp (show D.card = 0 by omega)
    subst D
    exact r.fullTip twice (fun b h => by have := pair b h; omega)
  have one : deg A e (v a) = 1 := by omega
  by_cases second : ∃ b, b ≠ a ∧ deg A e (v b) ≠ 0
  swap
  · have n := pay {a}
    rw [sum_singleton,one] at n
    exact r.oneTip one (fun j h => by by_contra p; exact second ⟨j,h,p⟩) (by omega)
  obtain ⟨b,ne,x⟩ := second
  have n := pair b ne
  have nil := card_eq_zero.mp (show D.card = 0 by omega)
  subst D
  refine r.twoTips (a := a) (b := b) ⟨ne.symm,one,by omega,?_⟩
  intro j ja jb
  have t := pay {j,b,a}
  rw [sum_insert (by simp [ja,jb]),sum_insert (by simp [ne]),sum_singleton] at t
  omega

/-- Allocate a minimal set of available inner slots meeting the old
lower bounds. Repetitions among the w's are allowed. -/
lemma reserve_slots (c p : X → ℕ) (bound : ∀ x, c x ≤ 2) (bound' : ∀ x, p x ≤ 2)
    (low : ∀ x, (∀ i, x ≠ v i) → c x ≤ p x + count w x) :
    ∃ D : Finset ι, ∀ x, (∀ i, x ≠ v i) →
      c x ≤ p x + ∑ i ∈ univ \ D, tick x (w i) ∧ p x + ∑ i ∈ univ \ D, tick x (w i) ≤ 2 := by
  classical
  let good := fun S : Finset ι => ∀ x, (∀ i, x ≠ v i) → c x ≤ p x + ∑ i ∈ S, tick x (w i)
  let C := univ.filter good
  obtain ⟨S,h,m⟩ := exists_min_image C card ⟨univ,mem_filter.mpr ⟨mem_univ _,low⟩⟩
  have ok := (mem_filter.mp h).2
  refine ⟨univ \ S,fun x hx => ?_⟩
  rw [Finset.sdiff_sdiff_eq_self (subset_univ _)]
  refine ⟨ok x hx,?_⟩
  by_contra! fail
  have hit : ∃ i ∈ S, w i = x := by
    by_contra! bad
    have z : ∑ i ∈ S, tick x (w i) = 0 :=
      sum_eq_zero fun i hi => tick_diff (bad i hi).symm
    have := bound' x
    omega
  obtain ⟨i,hi,e'⟩ := hit
  have small : good (S.erase i) := by
    intro y hy
    have e := add_sum_erase S (fun i => tick y (w i)) hi
    rw [e'] at e
    by_cases a : y = x
    · subst y
      rw [tick_same] at e
      have := bound x
      omega
    rw [tick_diff a] at e
    have := ok y hy
    omega
  exact (not_le_of_gt (card_lt_card (erase_ssubset hi))) (m _ (mem_filter.mpr ⟨mem_univ _,small⟩))

end

section

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {σ : Equiv.Perm ι}
variable {v w : ι → X} {D T J : Finset ι} {a b i j k : ι} {c : X → ℕ}

omit [DecidableEq Y] [DecidableEq ι] [Fintype ι] in
lemma sum_marks [Fintype X] (D : Finset ι) (w : ι → X) :
    (∑ x, ∑ i ∈ D, tick x (w i)) = D.card := by
  rw [sum_comm]
  have one (y : X) : ∑ x, tick x y = 1 := by
    rw [sum_eq_single_of_mem y (mem_univ _) (fun _ _ h => tick_diff h),tick_same]
  simp [one]

lemma Layout.bound [Fintype X] (r : Layout N A e σ v w D c)
    (base : X → ℕ) (eq : ∀ x, c x = base x + (count v x + count w x))
    (total : (∑ x, deg A e x) = (∑ x, base x) + 2) :
    D.card + ∑ i, deg A e (v i) ≤ 2 := by
  have atV (i) : base (v i) = 0 := by
    have t := eq (v i)
    rw [r.target,count_at r.inj] at t
    omega
  let pay := fun (x : X) (i : ι) => if x = v i then deg A e (v i) else 0
  have low (x : X) : base x + (∑ i ∈ D, tick x (w i)) + ∑ i, pay x i ≤ deg A e x := by
    by_cases hit : ∃ i, x = v i
    · obtain ⟨i,rfl⟩ := hit
      have z : ∑ j ∈ D, tick (v i) (w j) = 0 :=
        sum_eq_zero fun j _ => tick_diff (r.sep _ _)
      have u : (∑ j, pay (v i) j) = pay (v i) i := by
        exact sum_eq_single_of_mem i (mem_univ _) (fun j _ ne => ite_eq_right (fun g => ne (r.inj g.symm)))
      rw [atV,z,u]
      simp [pay]
    have miss := not_exists.mp hit
    have nil : (∑ i, pay x i) = 0 := sum_eq_zero fun i _ => ite_eq_right (miss i)
    have q := (r.fill _ miss).1
    have s := eq x
    have split : (∑ i ∈ univ \ D, tick x (w i)) + ∑ i ∈ D, tick x (w i) = count w x :=
      sum_sdiff (subset_univ D)
    omega
  have s := sum_le_sum (s := univ) (fun x _ => low x)
  have sum : (∑ x, ∑ i, pay x i) = ∑ i, deg A e (v i) := by
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_eq_single_of_mem (v i) (mem_univ _) (fun j _ ne => ite_eq_right ne)]
    simp
  rw [sum_add_distrib,sum_add_distrib,sum_marks,sum,total] at s
  omega

lemma lift_cycles [Fintype X] (g : Run N A e) (r : ∀ i, σ (σ i) ≠ i)
    (inj : Function.Injective v) (sep : ∀ i j, v i ≠ w j)
    (target : ∀ i, c (v i) = 1) (cap : ∀ x, c x ≤ 2)
    (base : X → ℕ) (eq : ∀ x, c x = base x + (count v x + count w x))
    (total : (∑ x, deg A e x) = (∑ x, base x) + 2)
    (low : ∀ t, base t ≤ deg A e t) :
    Replace A e σ v w c := by
  have min (x) (h : ∀ i, x ≠ v i) : c x ≤ deg A e x + count w x := by
    rw [eq,count_zero h]
    have := low x
    omega
  obtain ⟨D,fill⟩ := reserve_slots c _ cap g.thin min
  have data : Layout N A e σ v w D c := ⟨g,r,inj,sep,target,fill⟩
  exact data.solve (data.bound base eq total)

end

lemma cycle_peel [Fintype X] (N : Y → Finset X) : CanPeel N := by
  classical
  intro B A e stuck path ds ι ft positive σ v w l h
  let L := univ.image l
  let J := A \ L
  have sub : L ⊆ A := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact h.active j
  have small : J ⊂ A := by
    refine ⟨sdiff_subset,?_⟩
    intro g
    obtain ⟨t⟩ := positive
    exact (mem_sdiff.mp (g (h.active t))).2 (mem_image_of_mem l (mem_univ t))
  have eq : J ∪ L = A := sdiff_union_of_subset sub
  have sum (x) : deg A e x = deg J e x + (count v x + count w x) := by
    calc
      deg A e x = deg (J ∪ L) e x := by rw [eq]
      _ = _ := by rw [deg_union sdiff_disjoint,add_degree l v w h.mono h.used]
  refine ⟨J,small,?_⟩
  intro i hi f hr low
  have out := disjoint_left.mp ds hi
  have rem : i ∉ J := notMem_mono small.1 out
  have tot : (∑ x, deg (insert i J) f x) = (∑ x, deg J e x) + 2 := by
    rw [deg_total,deg_total,card_insert_of_notMem rem]
    omega
  have sep (j k) : v j ≠ w k := by
    intro same
    have z := h.endpoint j
    rw [same,h.inner] at z
    contradiction
  obtain ⟨p,q,used,cap,ok⟩ := lift_cycles hr h.large h.inj sep h.endpoint path.thin
    (deg J e) sum tot low
  have allowed (j) : ({v j,v (σ j),w j} : Finset X) ⊆ N (l j) := by
    have a := path.view (h.active j) (h.used j)
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl
    · exact a.1
    · exact h.extra _
    · exact a.2.1
  have free (j) : l j ∉ insert i J := by
    intro k
    rcases mem_insert.mp k with u|u
    · exact out (u ▸ h.active j)
    · exact (mem_sdiff.mp u).2 (mem_image_of_mem l (mem_univ _))
  obtain ⟨g,r,cost⟩ := hr.grow l p q h.mono free
    (fun j => ⟨allowed _ (used j).1,allowed _ (used j).2⟩)
    (fun x => (cap x).2) ok
  change Run N (insert i J ∪ L) g at r
  change ∀ t, deg (insert i J ∪ L) g t = _ at cost
  rw [insert_union,eq] at r cost
  exact stuck i hi g r (fun t => by rw [cost]; exact (cap t).1)

/-- Maximize the number of labels in a prescribed allowed family. -/
lemma maximum_in [Fintype Y] [Nonempty X] (N : Y → Finset X) (U : Finset Y) :
    ∃ (A : Finset Y) (e : Y → X × X), A ⊆ U ∧ Run N A e ∧ Stuck N (U \ A) A e := by
  classical
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  let C := U.powerset.filter fun A => ∃ e, Run N A e
  have some : C.Nonempty := by
    refine ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),fun _ => (x,x),?_,?_,?_⟩⟩
    · simp
    · simp [deg]
    · simp [Forest]
  obtain ⟨A,m,mx⟩ := exists_max_image C card some
  obtain ⟨e,r⟩ := (mem_filter.mp m).2
  have sub := mem_powerset.mp (mem_filter.mp m).1
  refine ⟨A,e,sub,r,?_⟩
  intro i hi f p _
  have ins := insert_subset (mem_sdiff.mp hi).1 sub
  have impossible := mx (insert i A) (mem_filter.mpr ⟨mem_powerset.mpr ins,f,p⟩)
  rw [card_insert_of_notMem (mem_sdiff.mp hi).2] at impossible
  omega

/-- Each new label can reduce a fixed set's deficiency by at most one. -/
lemma doubles_extra [Fintype Y] (N : Y → Finset X) (U : Finset Y) (S : Finset X) :
    (doubles N univ S).card ≤ (doubles N U S).card + (univ \ U).card := by
  have sub : doubles N univ S ⊆ doubles N U S ∪ (univ \ U) := by
    intro i hi
    by_cases h : i ∈ U
    · exact mem_union_left _ (mem_filter.mpr ⟨h,(mem_filter.mp hi).2⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _,h⟩)
  exact (card_le_card sub).trans (card_union_le _ _)

/-- An augmentation, when needed, pays for one exceptional label. -/
theorem optimal_extra [Fintype X] [Fintype Y] [Nonempty X] (N : Y → Finset X)
    (U : Finset Y) (sz : ∀ i ∈ U, (N i).card ≤ 3) :
    ∃ (A : Finset Y) (e : Y → X × X) (S : Finset X), Run N A e ∧
      Fintype.card X + (doubles N univ S).card ≤ S.card + A.card + ((univ \ U).card - 1) := by
  classical
  obtain ⟨A,e,sub,r,b⟩ := maximum_in N U
  have small : ∀ i ∈ A, (N i).card ≤ 3 := fun i hi => sz i (sub hi)
  by_cases all : Stuck N (univ \ A) A e
  · obtain ⟨S,s⟩ := all.score r sdiff_disjoint small (cycle_peel N)
    rw [union_sdiff_of_subset (subset_univ _)] at s
    exact ⟨A,e,S,r,by omega⟩
  unfold Stuck at all
  push Not at all
  obtain ⟨i,hi,f,p,_⟩ := all
  obtain ⟨S,s⟩ := b.score r sdiff_disjoint small (cycle_peel N)
  rw [union_sdiff_of_subset sub] at s
  have := doubles_extra N U S
  refine ⟨insert i A,f,S,p,?_⟩
  rw [card_insert_of_notMem (mem_sdiff.mp hi).2]
  omega

/-- The exact bound when at most one label is unrestricted. -/
theorem optimal [Fintype X] [Fintype Y] [Nonempty X] (N : Y → Finset X)
    (U : Finset Y) (sz : ∀ i ∈ U, (N i).card ≤ 3) (one : (univ \ U).card ≤ 1) :
    ∃ (A : Finset Y) (e : Y → X × X) (S : Finset X), Run N A e ∧
      Fintype.card X + (doubles N univ S).card ≤ S.card + A.card := by
  simpa [Nat.sub_eq_zero_of_le one] using optimal_extra N U sz

omit [DecidableEq Y] in
/-- Choose one representative of each component. -/
lemma reps [Fintype X] (A : Finset Y) (e : Y → X × X) :
    ∃ Z : Finset X, (∀ x, ∃ a ∈ Z, Link A e a x) ∧
      ∀ a ∈ Z, ∀ b ∈ Z, Link A e a b → a = b := by
  classical
  let cover := fun Z : Finset X => ∀ x, ∃ a ∈ Z, Link A e a x
  let C := univ.filter cover
  have some : C.Nonempty :=
    ⟨univ,mem_filter.mpr ⟨mem_univ _,fun x => ⟨x,mem_univ _,.refl _ _ _⟩⟩⟩
  obtain ⟨Z,m,k⟩ := exists_min_image C card some
  have h := (mem_filter.mp m).2
  refine ⟨Z,h,fun a ha b hb p => ?_⟩
  by_contra ne
  have sub : cover (Z.erase b) := by
    intro x
    obtain ⟨t,ht,z⟩ := h x
    by_cases eq : t = b
    · subst t
      exact ⟨a,mem_erase.mpr ⟨ne,ha⟩,p.trans z⟩
    exact ⟨t,mem_erase.mpr ⟨eq,ht⟩,z⟩
  exact (not_le_of_gt (card_lt_card (erase_ssubset hb))) (k _ (mem_filter.mpr ⟨mem_univ _,sub⟩))

lemma Run.partition [Fintype X] (r : Run N A e) :
    ∃ (k : ℕ) (a b : Fin k → X) (V : Fin k → Finset X) (L : Fin k → Finset Y),
      k + A.card = Fintype.card X ∧
      (∀ i, BergeEnds.Chain N (a i) (b i) (V i) (L i)) ∧
      (∀ i j, i ≠ j → Disjoint (V i) (V j) ∧ Disjoint (L i) (L j)) ∧
      ∀ x, ∃ i, x ∈ V i := by
  classical
  obtain ⟨Z,full,one⟩ := reps A e
  let g : Fin Z.card ≃ ↥Z := (Fintype.equivFinOfCardEq (Fintype.card_coe Z)).symm
  have cover (x) : ∃ i, Link A e (g i).val x := by
    obtain ⟨a,m,q⟩ := full x
    obtain ⟨i,h⟩ := g.surjective ⟨a,m⟩
    exact ⟨i,by rw [h]; exact q⟩
  choose a b V L h using fun i => r.track (g i).val
  have dis (i j) (ne : i ≠ j) : Disjoint (V i) (V j) ∧ Disjoint (L i) (L j) :=
    (h i).separated (h j) (fun p =>
      ne (g.injective (Subtype.ext (one _ (g i).property _ (g j).property p))))
  have doneX (x) : ∃ i, x ∈ V i := by
    obtain ⟨i,m⟩ := cover x
    exact ⟨i,((h i).pts x).mpr m⟩
  refine ⟨Z.card,a,b,V,L,?_,fun i => (h i).path,dis,doneX⟩
  have nv : ∑ i, (V i).card = Fintype.card X := by
    have all : univ.biUnion V = univ := by
      ext x
      obtain ⟨i,m⟩ := doneX x
      exact iff_of_true (mem_biUnion.mpr ⟨i,mem_univ _,m⟩) (mem_univ _)
    have u := card_biUnion (s := univ) (t := V) (fun i _ j _ ne => (dis i j ne).1)
    rwa [all,card_univ,eq_comm] at u
  have nl : ∑ i, (L i).card = A.card := by
    have all : univ.biUnion L = A := by
      ext y
      constructor
      · intro hy
        obtain ⟨i,_,t⟩ := mem_biUnion.mp hy
        exact (((h i).ids _).mp t).1
      · intro hy
        obtain ⟨i,u⟩ := cover (e y).1
        exact mem_biUnion.mpr ⟨i,mem_univ _,((h i).ids _).mpr ⟨hy,u⟩⟩
    have u := card_biUnion (s := univ) (t := L) (fun i _ j _ ne => (dis i j ne).2)
    rwa [all,eq_comm] at u
  have size : ∑ i, (V i).card = ∑ i, ((L i).card + 1) :=
    sum_congr rfl fun i _ => (h i).path.size
  rw [nv,sum_add_distrib,nl] at size
  simpa [add_comm] using size.symm

variable {G : SimpleGraph (X ⊕ Y)}

/-- Cover with an additive loss of at most one less than the number of labels outside U. -/
theorem cover_bound [Fintype X] [Fintype Y] (N : Y → Finset X)
    (U : Finset Y) (sz : ∀ i ∈ U, (N i).card ≤ 3)
    (adj : ∀ y x, x ∈ N y ↔ G.Adj (Sum.inl x) (Sum.inr y)) :
    ∃ (k : ℕ) (start finish : Fin k → X ⊕ Y)
      (paths : ∀ i, G.Path (start i) (finish i)),
      (∀ i j, i ≠ j → List.Disjoint (paths i).val.support (paths j).val.support) ∧
      (∀ x : X, ∃ i, Sum.inl x ∈ (paths i).val.support) ∧
      ∃ S, k + (doubles N univ S).card ≤ S.card + ((univ \ U).card - 1) := by
  classical
  cases isEmpty_or_nonempty X with
  | inl h =>
    refine ⟨0,Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,
      fun x => isEmptyElim x,∅,?_⟩
    simp [doubles]
  | inr h =>
    obtain ⟨A,e,S,r,q⟩ := optimal_extra N U sz
    obtain ⟨k,a,b,V,L,m,links,dis,cov⟩ := r.partition
    choose p u using fun i => BergeEnds.Chain.path (links i) adj
    refine ⟨k,fun i => Sum.inl (a i),fun i => Sum.inl (b i),p,?_,?_,S,by omega⟩
    · intro i j ne t v w
      cases t with
      | inl x => exact disjoint_left.mp (dis i j ne).1 (((u i).1 x).mp v) (((u j).1 x).mp w)
      | inr y => exact disjoint_left.mp (dis i j ne).2 (((u i).2 y).mp v) (((u j).2 y).mp w)
    · intro x
      obtain ⟨i,t⟩ := cov x
      exact ⟨i,((u i).1 x).mpr t⟩

/-- At most one label may have arbitrarily many neighbours. -/
theorem one_exception [Fintype X] [Fintype Y] (N : Y → Finset X)
    (U : Finset Y) (sz : ∀ i ∈ U, (N i).card ≤ 3)
    (one : (univ \ U).card ≤ 1)
    (adj : ∀ y x, x ∈ N y ↔ G.Adj (Sum.inl x) (Sum.inr y)) :
    ∃ (k : ℕ) (start finish : Fin k → X ⊕ Y)
      (paths : ∀ i, G.Path (start i) (finish i)),
      (∀ i j, i ≠ j → List.Disjoint (paths i).val.support (paths j).val.support) ∧
      (∀ x : X, ∃ i, Sum.inl x ∈ (paths i).val.support) ∧
      ∃ S, k + (doubles N univ S).card ≤ S.card := by
  simpa [Nat.sub_eq_zero_of_le one] using cover_bound N U sz adj

/-- Right degrees are at most three, with no condition on left degrees. -/
theorem rank_three_cover [Fintype X] [Fintype Y] (N : Y → Finset X)
    (sz : ∀ y, (N y).card ≤ 3)
    (adj : ∀ y x, x ∈ N y ↔ G.Adj (Sum.inl x) (Sum.inr y)) :
    ∃ (k : ℕ) (start finish : Fin k → X ⊕ Y)
      (paths : ∀ i, G.Path (start i) (finish i)),
      (∀ i j, i ≠ j → List.Disjoint (paths i).val.support (paths j).val.support) ∧
      (∀ x : X, ∃ i, Sum.inl x ∈ (paths i).val.support) ∧
      ∃ S, k + (doubles N univ S).card ≤ S.card := by
  exact one_exception N univ (fun i _ => sz i) (by simp) adj

end ForestLinks
