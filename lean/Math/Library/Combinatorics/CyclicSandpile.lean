module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.Fintype.Parity
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.GroupTheory.Torsion
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Cyclic critical groups and graph symmetry

For a finite connected simple graph that is vertex-transitive or
edge-transitive, the torsion subgroup of the integral Laplacian cokernel is
cyclic exactly when the graph has at most one cycle. The edge-count form
follows as well. For an arbitrary connected graph whose nontrivial cuts
have size at least three, cyclicity forces all automorphisms to commute.

Definitions adapted from @cenyejinxi (Left to Solve PR 346428).
Conjecture by Luc Gillibert, see
https://github.com/Gillibert/ConjecturesGillibert/blob/ddd759dae9f9b0e5099379d0f908c3173588f404/cyclic_sandpile_conjecture.tex
Compare Estélyi, Karabáš, Mednykh and Nedela, arXiv:2206.01469, on faithfulness.
Proof by Chen Yanxi with OpenAI Codex. See board note 3048327.
A separate formal proof of the original conjecture was submitted by
@Hiphex in Left to Solve PR 348040.
-/

noncomputable section
open SimpleGraph Finset
open scoped Classical

namespace Sandpile

/-- The Laplacian `L = D - A` of `G` (Mathlib's `lapMatrix`), as a `ℤ`-linear map `ℤ^V → ℤ^V`. -/
def laplacian {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (V → ℤ) →ₗ[ℤ] (V → ℤ) :=
  (G.lapMatrix ℤ).mulVecLin

/-- The cokernel `ℤ^V / L(ℤ^V)` of the Laplacian. -/
abbrev Cokernel {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Type :=
  (V → ℤ) ⧸ LinearMap.range (laplacian G)

/-- The critical group `K(G)`: the torsion subgroup of the cokernel of the Laplacian. -/
def criticalGroup {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : AddSubgroup (Cokernel G) :=
  AddCommGroup.torsion (Cokernel G)

/-- `G` is vertex-transitive: its automorphism group acts transitively on its vertices. -/
def IsVertexTransitive {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ u v : V, ∃ φ : G ≃g G, φ u = v

/-- `G` is edge-transitive: its automorphism group acts transitively on its edges. -/
def IsEdgeTransitive {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ e ∈ G.edgeSet, ∀ f ∈ G.edgeSet, ∃ φ : G ≃g G, Sym2.map φ e = f

/-- `G` has at most one cycle: any two cycles of `G` have the same set of edges. -/
def AtMostOneCycle {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ (u v : V) (c : G.Walk u u) (d : G.Walk v v), c.IsCycle → d.IsCycle →
    ∀ e : Sym2 V, e ∈ c.edges ↔ e ∈ d.edges

variable {V : Type} {G : SimpleGraph V} {u v w x y z : V}

lemma spread {P : V → Prop} (hc : G.Connected)
    (step : ∀ a b, G.Adj a b → P a → P b) (hx : P u) (x : V) : P x := by
  obtain ⟨p⟩ := hc u x
  induction p with
  | nil => exact hx
  | cons h _ ih => exact ih (step _ _ h hx)

lemma across (hc : G.Connected) {S : Finset V} (hu : u ∈ S) (hv : v ∉ S) :
    ∃ a ∈ S, ∃ b ∉ S, G.Adj a b := by
  by_contra! hn
  exact hv (spread (P := (· ∈ S)) hc (fun a b h ha => by
    by_contra hb
    exact hn a ha b hb h) hu v)

lemma sendEdge (h : IsEdgeTransitive G) (hu : G.Adj u v) (hx : G.Adj x y) :
    ∃ f : G ≃g G, (f u = x ∧ f v = y) ∨ (f u = y ∧ f v = x) := by
  obtain ⟨f,hf⟩ := h _ (G.mem_edgeSet.mpr hu) _ (G.mem_edgeSet.mpr hx)
  exact ⟨f, Sym2.eq_iff.mp hf⟩

-- A smallest cut of size at most two would give a block for every automorphism.
section Cuts

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

def out (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (u v : V) : ℕ :=
  if G.Adj u v ∧ u ∈ S ∧ v ∉ S then 1 else 0

def boundary (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℕ :=
  ∑ u, ∑ v, out G S u v

lemma boundary_eq (S : Finset V) :
    boundary G S = ∑ u ∈ S, (G.neighborFinset u \ S).card := by
  rw [boundary, ← sum_filter_of_ne (s := univ) (p := fun u => u ∈ S)]
  · simp only [filter_mem_eq_inter, univ_inter]
    apply sum_congr rfl
    intro a ha
    simp only [out,ha,true_and,← sum_filter]
    rw [sum_const, smul_eq_mul,mul_one]
    congr 1
    ext
    simp
  · intro x _ hx
    by_contra h
    simp [out,h] at hx

omit [Fintype V] in
lemma couple (A B : Finset V) (u v : V) :
    out G (A \ B) u v + out G (B \ A) v u ≤ out G A u v + out G B v u := by
  by_cases e : G.Adj u v
  · have f := e.symm
    by_cases a : u ∈ A <;> by_cases b : v ∈ A <;>
      by_cases c : u ∈ B <;> by_cases d : v ∈ B <;>
      simp [out,a,b,c,d,e,f]
  · have f : ¬ G.Adj v u := fun h => e h.symm
    simp [out,e,f]

lemma flipSum (S : Finset V) :
    (∑ u, ∑ v, out G S v u) = boundary G S := sum_comm

lemma twoCuts (A B : Finset V) :
    boundary G (A \ B) + boundary G (B \ A) ≤ boundary G A + boundary G B := by
  rw [← flipSum (G := G) (B \ A),← flipSum (G := G) B]
  simp only [boundary, ← sum_add_distrib]
  exact sum_le_sum fun u _ => sum_le_sum fun v _ => couple (G := G) A B u v

lemma transport (f : G ≃g G) (S : Finset V) :
    boundary G (S.image f) = boundary G S := by
  unfold boundary
  rw [← Equiv.sum_comp f.toEquiv]
  apply sum_congr rfl
  intro x _
  rw [← Equiv.sum_comp f.toEquiv]
  apply sum_congr rfl
  intro y _
  change out G _ (f x) (f y) = out G S x y
  simp only [out, Iso.map_adj_iff, mem_image,
    f.injective.eq_iff, exists_eq_right]

def SmallCut (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Prop :=
  S.Nonempty ∧ (∃ y, y ∉ S) ∧ boundary G S ≤ 2

lemma small_atom {S : Finset V} (hs : SmallCut G S)
    (hm : ∀ T, SmallCut G T → S.card ≤ T.card)
    (f : G ≃g G) {a : V} (ha : a ∈ S) (hb : f a ∈ S) :
    ∀ b, b ∈ S ↔ f b ∈ S := by
  let T := S.image f
  have tc : T.card = S.card := card_image_of_injective _ f.injective
  have bd : boundary G T = boundary G S := transport f S
  have ha' : f a ∈ T := mem_image_of_mem f ha
  have eq : S = T := by
    by_contra ne
    have diff : (S \ T).Nonempty := by
      obtain ⟨x,hx,hy⟩ := not_subset.mp (show ¬ S ⊆ T from
        fun h => ne (eq_of_subset_of_card_le h tc.le))
      exact ⟨x,mem_sdiff.mpr ⟨hx,hy⟩⟩
    have diff' : (T \ S).Nonempty := by
      obtain ⟨x,hx,hy⟩ := not_subset.mp (show ¬ T ⊆ S from
        fun h => ne (eq_of_subset_of_card_le h tc.ge).symm)
      exact ⟨x,mem_sdiff.mpr ⟨hx,hy⟩⟩
    have pos := card_pos.mpr (show (S ∩ T).Nonempty from
      ⟨f a,mem_inter.mpr ⟨hb,ha'⟩⟩)
    have ia := card_sdiff_add_card_inter S T
    have ib := card_sdiff_add_card_inter T S
    rw [inter_comm T S] at ib
    have p := twoCuts (G := G) S T
    have q := hs.2.2
    by_cases h : boundary G (S \ T) ≤ 2
    · have := hm _ ⟨diff, ⟨f a,fun hx => (mem_sdiff.mp hx).2 ha'⟩,h⟩
      omega
    · have := hm _ ⟨diff',⟨f a,fun hx => (mem_sdiff.mp hx).2 hb⟩,by omega⟩
      omega
  intro b
  have ht : f b ∈ T ↔ b ∈ S := by simp [T,f.injective.eq_iff]
  rw [← eq] at ht
  exact ht.symm

lemma inside {S : Finset V} (hs : SmallCut G S) (hd : ∀ u, 3 ≤ G.degree u) :
    ∃ x ∈ S, ∀ y, G.Adj x y → y ∈ S := by
  by_contra! hn
  have lo : ∀ x ∈ S, 1 ≤ (G.neighborFinset x \ S).card := by
    intro x hx
    obtain ⟨y,hy,hny⟩ := hn x hx
    exact card_pos.mpr ⟨y, mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr hy,hny⟩⟩
  have strong : ∀ x ∈ S, 4 - S.card ≤ (G.neighborFinset x \ S).card := by
    intro x hx
    have hm : G.neighborFinset x ∩ S ⊆ S.erase x := by
      intro y hy
      obtain ⟨g,t⟩ := mem_inter.mp hy
      exact mem_erase.mpr ⟨((G.mem_neighborFinset x y).mp g).ne.symm,t⟩
    have a := card_le_card hm
    rw [card_erase_of_mem hx] at a
    have b := card_sdiff_add_card_inter (G.neighborFinset x) S
    rw [G.card_neighborFinset_eq_degree] at b
    have := hd x
    have := card_pos.mpr hs.1
    omega
  have b := hs.2.2
  rw [boundary_eq] at b
  have s1 := (sum_le_sum lo).trans b
  have s2 := (sum_le_sum strong).trans b
  simp only [sum_const,smul_eq_mul,mul_one] at s1 s2
  have sc := card_pos.mpr hs.1
  rcases (show S.card = 1 ∨ S.card = 2 by omega) with h|h <;> rw [h] at s2 <;> omega

omit [DecidableEq V] in
lemma three_neighbors (hd : 3 ≤ G.degree x) :
    ∃ a b c, G.Adj x a ∧ G.Adj x b ∧ G.Adj x c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  rw [← G.card_neighborFinset_eq_degree] at hd
  simpa only [G.mem_neighborFinset] using
    (two_lt_card_iff.mp (show 2 < (G.neighborFinset x).card from hd))

lemma boundary_ge (hc : G.Connected)
    (ht : IsVertexTransitive G ∨ IsEdgeTransitive G) (hd : ∀ u, 3 ≤ G.degree u)
    {S : Finset V} (hu : u ∈ S) (hv : v ∉ S) : 3 ≤ boundary G S := by
  by_contra! hl
  let F := (univ : Finset (Finset V)).filter (SmallCut G)
  have hF : F.Nonempty := ⟨S,mem_filter.mpr ⟨mem_univ _,⟨u,hu⟩,⟨v,hv⟩,by omega⟩⟩
  obtain ⟨A,hA,hm⟩ := exists_min_image F card hF
  have ha := (mem_filter.mp hA).2
  have minA : ∀ B, SmallCut G B → A.card ≤ B.card :=
    fun B hb => hm B (mem_filter.mpr ⟨mem_univ _, hb⟩)
  obtain ⟨w,hw⟩ := ha.2.1
  obtain ⟨x,hx,hN⟩ := inside ha hd
  obtain ⟨a,ha',b,hb,hab⟩ := across hc hx hw
  rcases ht with ht|ht
  · obtain ⟨f,hf⟩ := ht a x
    have hin : f a ∈ A := hf.symm ▸ hx
    exact hb ((small_atom ha minA f ha' hin b).mpr (hN _
      (hf ▸ f.map_adj_iff.mpr hab)))
  · obtain ⟨y,_,_,hy,_⟩ := three_neighbors (hd x)
    obtain ⟨f,⟨e,g⟩|⟨e,g⟩⟩ := sendEdge ht hy hab
    · have hh := (small_atom ha minA f hx (by rwa [e]) y).mp (hN _ hy)
      exact hb (g ▸ hh)
    · have hh := (small_atom ha minA f (hN _ hy) (by rwa [g]) x).mp hx
      exact hb (e ▸ hh)

end Cuts

def Abelian (G : SimpleGraph V) : Prop :=
  ∀ (f g : G ≃g G) v, f (g v) = g (f v)

def Moves (G : SimpleGraph V) (x y : V) : Prop := ∃ f : G ≃g G, f x = y

lemma Moves.refl (G : SimpleGraph V) (x : V) : Moves G x x := ⟨Iso.refl, rfl⟩

lemma Moves.flip (h : Moves G x y) : Moves G y x := by
  obtain ⟨f,rfl⟩ := h
  exact ⟨f.symm, RelIso.symm_apply_apply f x⟩

lemma Moves.next (h : Moves G x y) (k : Moves G y z) : Moves G x z := by
  obtain ⟨f,rfl⟩ := h
  obtain ⟨g,rfl⟩ := k
  exact ⟨RelIso.trans f g,rfl⟩

lemma fixes (ha : Abelian G) (f : G ≃g G) (hf : f u = u) (hm : Moves G u v) : f v = v := by
  obtain ⟨g,rfl⟩ := hm
  rw [ha f g,hf]

lemma twin_swap [DecidableEq V] (h : ∀ z, z ≠ x → z ≠ y → (G.Adj x z ↔ G.Adj y z)) :
    ∃ f : G ≃g G, ∀ v, f v = Equiv.swap x y v := by
  refine ⟨⟨Equiv.swap x y,?_⟩,fun _ => rfl⟩
  intro a b
  by_cases ax : a = x
  · subst a
    rw [Equiv.swap_apply_left]
    by_cases bx : b = x
    · subst b; simp
    by_cases by' : b = y
    · subst b; rw [Equiv.swap_apply_right, G.adj_comm y x]
    rw [Equiv.swap_apply_of_ne_of_ne bx by']
    exact (h b bx by').symm
  by_cases ay : a = y
  · subst a
    rw [Equiv.swap_apply_right]
    by_cases bx : b = x
    · subst b; rw [Equiv.swap_apply_left, G.adj_comm x y]
    by_cases by' : b = y
    · subst b; simp
    rw [Equiv.swap_apply_of_ne_of_ne bx by']
    exact h b bx by'
  rw [Equiv.swap_apply_of_ne_of_ne ax ay]
  by_cases bx : b = x
  · subst b
    rw [Equiv.swap_apply_left,G.adj_comm a y,G.adj_comm a x]
    exact (h a ax ay).symm
  by_cases by' : b = y
  · subst b
    rw [Equiv.swap_apply_right,G.adj_comm a x,G.adj_comm a y]
    exact h a ax ay
  rw [Equiv.swap_apply_of_ne_of_ne bx by']

lemma singleOrbit (hc : G.Connected) (he : IsEdgeTransitive G)
    (h : G.Adj x y) (hm : Moves G x y) : IsVertexTransitive G := by
  have k : ∀ z, Moves G x z := by
    apply spread (P := Moves G x) hc _ (Moves.refl G x)
    intro a b hab _
    obtain ⟨f,⟨_,q⟩|⟨q,_⟩⟩ := sendEdge he h hab
    · exact hm.next ⟨f,q⟩
    · exact ⟨f,q⟩
  exact fun a b => (k a).flip.next (k b)

lemma nbr_send (hc : G.Connected) (he : IsEdgeTransitive G) (h : ¬ IsVertexTransitive G)
    (e : G.Adj u x) (e' : G.Adj u y) :
    ∃ f : G ≃g G, f u = u ∧ f x = y := by
  obtain ⟨f,hf|hf⟩ := sendEdge he e e'
  · exact ⟨f,hf⟩
  · exact (h (singleOrbit hc he e' ⟨f,hf.1⟩)).elim

lemma nbr_forward (hc : G.Connected) (he : IsEdgeTransitive G) (h : ¬ IsVertexTransitive G)
    (ha : Abelian G) (e : G.Adj u x) (e' : G.Adj u y) (g : G.Adj x z) :
    G.Adj y z := by
  obtain ⟨f,hf,ef⟩ := nbr_send hc he h e e'
  obtain ⟨k,_,ek⟩ := nbr_send hc he h e.symm g
  have hz := fixes ha f hf (show Moves G u z from ⟨k,ek⟩)
  rw [← ef,← hz]
  exact f.map_adj_iff.mpr g

lemma vertex_of_abelian [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hc : G.Connected) (ht : IsVertexTransitive G ∨ IsEdgeTransitive G)
    (hd : ∀ x, 3 ≤ G.degree x) (ha : Abelian G) : IsVertexTransitive G := by
  by_contra hn
  have he := ht.resolve_left hn
  obtain ⟨a⟩ := hc.nonempty
  obtain ⟨b,c,d,hb,hc',hd',p,q,r⟩ := three_neighbors (hd a)
  obtain ⟨f,hf⟩ := twin_swap (x := b) (y := c) (G := G) fun z _ _ =>
    ⟨nbr_forward hc he hn ha hb hc',nbr_forward hc he hn ha hc' hb⟩
  obtain ⟨g,hg⟩ := nbr_send hc he hn hd' hb
  have hfix : f d = d := by rw [hf,Equiv.swap_apply_of_ne_of_ne q.symm r.symm]
  have h := ha f g d
  rw [hfix,hg.2,hf,Equiv.swap_apply_left] at h
  exact p h.symm

lemma regular (ha : Abelian G) (ht : IsVertexTransitive G)
    (f g : G ≃g G) (h : f u = g u) (v : V) : f v = g v := by
  obtain ⟨j,rfl⟩ := ht u v
  rw [ha f j,ha g j,h]

lemma square (ha : Abelian G) (ht : IsVertexTransitive G)
    (f : G ≃g G) (u : V) : f (f u) = u := by
  choose t e using ht u
  let j : V → V := fun v => (t v).symm u
  have jm : ∀ (g : G ≃g G), j (g u) = g.symm u := by
    intro g
    apply g.injective
    rw [RelIso.apply_symm_apply]
    exact (regular ha ht g (t (g u)) (e _).symm _).trans (RelIso.apply_symm_apply _ _)
  have inv : Function.Involutive j := by
    intro x
    dsimp only [j] at *
    rw [jm (t x).symm]
    exact e x
  have jm2 : ∀ x, (t x) (j x) = u := fun x => RelIso.apply_symm_apply _ _
  have ji : ∀ {x y}, G.Adj (j x) (j y) ↔ G.Adj x y := by
    intro x y
    rw [← (t x).map_adj_iff, ← (t y).map_adj_iff]
    rw [ha (t y) (t x) (j y),jm2,jm2,e,e,G.adj_comm]
  let g : G ≃g G := ⟨inv.toPerm,ji⟩
  have hg : g u = u := jm Iso.refl
  have hx : j (f u) = f u := regular ha ht g Iso.refl hg (f u)
  rw [← hx, jm, RelIso.apply_symm_apply]

-- Binary harmonic functions are tested modulo constant functions.
section Binary

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

def Harmonic (G : SimpleGraph V) [DecidableRel G.Adj] (h : V → ZMod 2) : Prop :=
  ∀ x, (G.degree x : ZMod 2) * h x = ∑ y ∈ G.neighborFinset x, h y

def Flat (h : V → ZMod 2) : Prop := ∀ x y, h x = h y

def Thin (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ h k, Harmonic G h → Harmonic G k → ¬ Flat h → ¬ Flat k →
    ∀ x y, h x - h y = k x - k y

def bit (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) : ZMod 2 :=
  if G.Adj u v then 1 else 0

def col (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) : ZMod 2 :=
  bit G u v + if v = u then (G.degree u : ZMod 2) else 0

omit [DecidableEq V] in
lemma common_even (ha : Abelian G) (ht : IsVertexTransitive G) (h : x ≠ y) :
    (∑ z ∈ G.neighborFinset x, bit G y z) = 0 := by
  obtain ⟨f,hf⟩ := ht x y
  have fg : f y = x := by rw [← hf]; exact square ha ht f x
  have sw : ∀ z ∈ G.neighborFinset x, G.Adj y z →
      f z ∈ G.neighborFinset x ∧ G.Adj y (f z) := by
    intro z hz hz'
    rw [G.mem_neighborFinset] at hz ⊢
    exact ⟨fg ▸ f.map_adj_iff.mpr hz',hf ▸ f.map_adj_iff.mpr hz⟩
  simp only [bit, ← sum_filter]
  refine sum_involution (fun z _ => f z) (fun _ _ => by decide) ?_ ?_ (fun z _ => square ha ht f z)
  · intro z _ _ hz
    exact h (hf.symm.trans (fixes ha f hz (ht z x))).symm
  · intro z hz
    exact mem_filter.mpr (sw _ (mem_filter.mp hz).1 (mem_filter.mp hz).2)

lemma col_harmonic (ha : Abelian G) (ht : IsVertexTransitive G) (u : V) :
    Harmonic G (col G u) := by
  intro x
  simp only [col,sum_add_distrib,sum_ite_eq',G.mem_neighborFinset]
  by_cases h : x = u
  · subst x
    have hs : (∑ y ∈ G.neighborFinset u, bit G u y) = (G.degree u : ZMod 2) := by
      calc
        _ = ∑ _y ∈ G.neighborFinset u, (1 : ZMod 2) :=
          sum_congr rfl fun y hy => ite_eq_left ((G.mem_neighborFinset _ _).mp hy)
        _ = _ := by simp
    rw [hs]
    simp [bit]
    exact (show ∀ z : ZMod 2, z * z = z by decide) _
  obtain ⟨f,rfl⟩ := ht x u
  rw [common_even ha ht h, ite_eq_right h, add_zero, zero_add, f.degree_eq]
  simp [bit, G.adj_comm x (f x)]

lemma col_injective (ha : Abelian G) (ht : IsVertexTransitive G)
    (hd : ∀ v, 3 ≤ G.degree v) : Function.Injective (col G) := by
  intro a b h
  by_contra ne
  have twins : ∀ z, z ≠ a → z ≠ b → (G.Adj a z ↔ G.Adj b z) := by
    intro z za zb
    have hz := congrFun h z
    by_cases x : G.Adj a z <;> by_cases y : G.Adj b z <;>
      simp [col,bit,x,y,za,zb] at hz ⊢
  obtain ⟨f,hf⟩ := twin_swap twins
  obtain ⟨u,v,_,hu,hv,_,uv,_⟩ := three_neighbors (hd a)
  have aux : ∀ z, z ≠ a → z ≠ b → False := by
    intro z za zb
    have hfix : f z = z := by rw [hf,Equiv.swap_apply_of_ne_of_ne za zb]
    have r := fixes ha f hfix (ht z a)
    rw [hf,Equiv.swap_apply_left] at r
    exact ne r.symm
  by_cases ub : u = b
  · exact aux v hv.ne.symm (by rwa [← ub,ne_comm])
  · exact aux u hu.ne.symm ub

lemma col_not_flat (ha : Abelian G) (ht : IsVertexTransitive G)
    (hd : ∀ v, 3 ≤ G.degree v) (u : V) : ¬ Flat (col G u) := by
  intro hf
  obtain ⟨v,_,_,hv,_⟩ := three_neighbors (hd u)
  obtain ⟨f,rfl⟩ := ht u v
  apply hv.ne
  apply col_injective ha ht hd
  funext z
  obtain ⟨x,rfl⟩ := f.surjective z
  rw [hf (f x) x]
  simp only [col,bit,Iso.map_adj_iff,f.injective.eq_iff,f.degree_eq]

lemma large_impossible (hc : G.Connected)
    (ht : IsVertexTransitive G ∨ IsEdgeTransitive G) (hd : ∀ u, 3 ≤ G.degree u)
    (ha : Abelian G) (hs : Thin G) : False := by
  have hv := vertex_of_abelian hc ht hd ha
  obtain ⟨x⟩ := hc.nonempty
  have inj : Function.Injective (fun v => col G v x) := by
    intro a b e
    apply col_injective ha hv hd
    funext z
    have g := hs _ _ (col_harmonic ha hv a) (col_harmonic ha hv b)
      (col_not_flat ha hv hd a) (col_not_flat ha hv hd b) z x
    rw [show col G a x = col G b x from e] at g
    exact sub_left_inj.mp g
  obtain ⟨a,b,c,_,_,_,p,q,r⟩ := three_neighbors (hd x)
  have tr : ∀ i j k : ZMod 2, i = j ∨ i = k ∨ j = k := by decide
  rcases tr (col G a x) (col G b x) (col G c x) with e|e|e
  · exact p (inj e)
  · exact q (inj e)
  · exact r (inj e)

def around (p : G.Walk u u) (x : V) : Finset V :=
  (p.toSubgraph.neighborSet x).toFinite.toFinset

omit [DecidableEq V] [DecidableRel G.Adj] in
lemma mem_around {p : G.Walk u u} : y ∈ around p x ↔ p.toSubgraph.Adj x y := by
  simp only [around, Set.Finite.mem_toFinset, Subgraph.mem_neighborSet]

omit [DecidableEq V] [DecidableRel G.Adj] in
lemma around_card {p : G.Walk u u} (hp : p.IsCycle) (hx : x ∈ p.support) :
    (around p x).card = 2 := by
  have h := hp.ncard_neighborSet_toSubgraph_eq_two hx
  rwa [Set.ncard_eq_toFinset_card] at h

omit [DecidableEq V] in
lemma around_le {p : G.Walk u u} : around p x ⊆ G.neighborFinset x :=
  fun _ h => (G.mem_neighborFinset _ _).mpr (p.toSubgraph.adj_sub (mem_around.mp h))

omit [DecidableEq V] in
lemma cycle_low {p : G.Walk u u} (hp : p.IsCycle)
    (hx : x ∈ p.support) (hd : G.degree x ≤ 2) :
    G.degree x = 2 ∧ ∀ y, G.Adj x y → p.toSubgraph.Adj x y := by
  have e : around p x = G.neighborFinset x :=
    eq_of_subset_of_card_le around_le (by rwa [around_card hp hx,card_neighborFinset_eq_degree])
  exact ⟨by rw [← G.card_neighborFinset_eq_degree,← e,around_card hp hx],
    fun y h => mem_around.mp (by rwa [e,mem_neighborFinset])⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma in_walk {p : G.Walk u u} (h : p.toSubgraph.Adj x y) : x ∈ p.support :=
  (p.mem_verts_toSubgraph).mp (p.toSubgraph.edge_vert h)

omit [DecidableEq V] in
lemma cycle_fills (hc : G.Connected) (hd : ∀ x, G.degree x ≤ 2)
    {p : G.Walk u u} (hp : p.IsCycle) (h : G.Adj x y) : p.toSubgraph.Adj x y := by
  have hsup : ∀ z, z ∈ p.support := by
    apply spread (P := fun z => z ∈ p.support) hc _ p.start_mem_support
    intro v w g a
    exact in_walk (p.toSubgraph.adj_symm ((cycle_low hp a (hd _)).2 w g))
  exact (cycle_low hp (hsup x) (hd x)).2 y h

omit [DecidableEq V] in
lemma low_unique (hc : G.Connected) (hd : ∀ x, G.degree x ≤ 2) : AtMostOneCycle G := by
  intro u v p r hp hr e
  induction e using Sym2.ind with | _ x y =>
    rw [← Walk.adj_toSubgraph_iff_mem_edges, ← Walk.adj_toSubgraph_iff_mem_edges]
    exact ⟨fun h => cycle_fills hc hd hr (p.toSubgraph.adj_sub h),
      fun h => cycle_fills hc hd hp (r.toSubgraph.adj_sub h)⟩

def Mixed (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ a b, G.Adj a b → (G.degree a ≤ 2 ↔ 3 ≤ G.degree b)

def mark (p : G.Walk u u) (x : V) : ZMod 2 :=
  if x ∈ p.support ∧ G.degree x ≤ 2 then 1 else 0

lemma mark_edge {p : G.Walk u u} (hp : p.IsCycle) (e : G.Adj x y) (hd : G.degree x ≤ 2) :
    mark p x = 1 ↔ p.toSubgraph.Adj x y := by
  simp only [mark, hd, and_true, ite_eq_left_iff, zero_ne_one, imp_false, not_not]
  exact ⟨fun h => (cycle_low hp h hd).2 _ e,in_walk⟩

lemma mark_harmonic (hm : Mixed G) {p : G.Walk u u} (hp : p.IsCycle) :
    Harmonic G (mark p) := by
  intro x
  by_cases l : G.degree x ≤ 2
  · rw [sum_eq_zero]
    · by_cases h : x ∈ p.support
      · rw [(cycle_low hp h l).1]
        have : ((2 : ℕ) : ZMod 2) = 0 := by decide
        rw [this,zero_mul]
      · simp [mark,h]
    · intro y hy
      have : ¬ G.degree y ≤ 2 := Nat.not_le.mpr ((hm x y ((G.mem_neighborFinset _ _).mp hy)).mp l)
      simp [mark,this]
  · have e : ∀ y ∈ G.neighborFinset x, mark p y = if y ∈ around p x then 1 else 0 := by
      intro y hy
      have g := (G.mem_neighborFinset _ _).mp hy
      have h := (hm y x g.symm).mpr (by omega)
      by_cases a : y ∈ p.support
      · rw [ite_eq_left (mem_around.mpr (p.toSubgraph.adj_symm ((cycle_low hp a h).2 x g.symm)))]
        simp [mark,h,a]
      · rw [ite_eq_right (fun t => a (in_walk (p.toSubgraph.adj_symm (mem_around.mp t))))]
        simp [mark,a]
    rw [sum_congr rfl e, ← sum_filter, filter_mem_eq_inter,inter_eq_right.mpr around_le,
      sum_const,nsmul_eq_mul,mul_one]
    have z : mark p x = 0 := by simp [mark,l]
    rw [z,mul_zero]
    by_cases h : x ∈ p.support
    · rw [around_card hp h]
      decide
    · have t : around p x = ∅ := eq_empty_iff_forall_notMem.mpr
        fun _ hy => h (in_walk (mem_around.mp hy))
      simp [t]

lemma mark_nonflat (hm : Mixed G) {p : G.Walk u u} (hp : p.IsCycle) : ¬ Flat (mark p) := by
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (around p u).card by
    rw [around_card hp p.start_mem_support]; decide)
  have e := mem_around.mp hy
  have g := p.toSubgraph.adj_sub e
  intro h
  have h' := h u y
  have a := p.start_mem_support
  have b := in_walk (p.toSubgraph.adj_symm e)
  by_cases l : G.degree u ≤ 2
  · have nl : ¬ G.degree y ≤ 2 := Nat.not_le.mpr ((hm u y g).mp l)
    simp [mark,a,b,l,nl] at h'
  · have ll : G.degree y ≤ 2 := (hm y u g.symm).mpr (by omega)
    simp [mark,a,b,l,ll] at h'

lemma mixed_unique (hm : Mixed G) (hs : Thin G) : AtMostOneCycle G := by
  intro u v p r hp hr e
  have eq := hs _ _ (mark_harmonic hm hp) (mark_harmonic hm hr)
    (mark_nonflat hm hp) (mark_nonflat hm hr)
  have solve : ∀ a b, G.Adj a b → G.degree a ≤ 2 →
      (p.toSubgraph.Adj a b ↔ r.toSubgraph.Adj a b) := by
    intro a b g hd
    have high : ¬ G.degree b ≤ 2 := Nat.not_le.mpr ((hm _ _ g).mp hd)
    have bef : mark p b = 0 := by simp [mark,high]
    have aft : mark r b = 0 := by simp [mark,high]
    have h := eq a b
    rw [bef,aft,sub_zero,sub_zero] at h
    rw [← mark_edge hp g hd, ← mark_edge hr g hd,h]
  induction e using Sym2.ind with | _ x y =>
    rw [← Walk.adj_toSubgraph_iff_mem_edges,← Walk.adj_toSubgraph_iff_mem_edges]
    by_cases g : G.Adj x y
    · by_cases low : G.degree x ≤ 2
      · exact solve x y g low
      rw [p.toSubgraph.adj_comm x y,r.toSubgraph.adj_comm x y]
      exact solve y x g.symm ((hm y x g.symm).mpr (by omega))
    · exact iff_of_false (fun e => g (p.toSubgraph.adj_sub e)) (fun e => g (r.toSubgraph.adj_sub e))

omit [DecidableEq V] in
lemma mixed_of_range (hc : G.Connected) (ht : IsVertexTransitive G ∨ IsEdgeTransitive G)
    (hx : G.degree x ≤ 2) (hy : 3 ≤ G.degree y) : Mixed G := by
  rcases ht with ht|he
  · obtain ⟨f,rfl⟩ := ht x y
    rw [f.degree_eq] at hy
    omega
  let S := univ.filter fun a => G.degree a ≤ 2
  have mx : x ∈ S := mem_filter.mpr ⟨mem_univ _,hx⟩
  have my : y ∉ S := fun e => (Nat.not_le.mpr hy) (mem_filter.mp e).2
  obtain ⟨u,hu,v,hv,g⟩ := across hc mx my
  have du := (mem_filter.mp hu).2
  have dv : ¬ G.degree v ≤ 2 := fun t => hv (mem_filter.mpr ⟨mem_univ _,t⟩)
  intro a b h
  obtain ⟨f,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := sendEdge he g h <;>
    rw [f.degree_eq,f.degree_eq] <;> omega

lemma solve_graph (hc : G.Connected)
    (ht : IsVertexTransitive G ∨ IsEdgeTransitive G) (hs : Thin G)
    (ha : (∀ u, 3 ≤ G.degree u) → Abelian G) : AtMostOneCycle G := by
  by_cases hd : ∀ u, 3 ≤ G.degree u
  · exact (large_impossible hc ht hd (ha hd) hs).elim
  by_cases hl : ∀ u, G.degree u ≤ 2
  · exact low_unique hc hl
  push Not at hd hl
  obtain ⟨x,hx⟩ := hd
  obtain ⟨y,hy⟩ := hl
  exact mixed_unique (mixed_of_range (x := x) (y := y) hc ht (by omega) (by omega)) hs

end Binary

section Remove

lemma break_cycle (h : AtMostOneCycle G) {p : G.Walk u u}
    (hp : p.IsCycle) (he : s(x,y) ∈ p.edges) : (G.deleteEdges {s(x,y)}).IsAcyclic := by
  intro v c hc
  have hm := (h u v p (c.mapLe (deleteEdges_le _)) hp (hc.mapLe _) _).mp he
  rw [Walk.edges_mapLe_eq_edges] at hm
  exact (deleteEdges_adj.mp (c.adj_of_mem_edges hm)).2 (Set.mem_singleton _)

lemma choose_cut_edge [Fintype V] (hc : G.Connected) (h : AtMostOneCycle G) :
    ∃ a b, (G.deleteEdges {s(a,b)}).IsAcyclic := by
  by_cases ha : G.IsAcyclic
  · obtain ⟨a⟩ := hc.nonempty
    refine ⟨a,a,?_⟩
    intro v c hcy
    exact ha (c.mapLe (deleteEdges_le _)) (hcy.mapLe _)
  unfold IsAcyclic at ha
  push Not at ha
  obtain ⟨a,c,hc'⟩ := ha
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (around c a).card by
    rw [around_card hc' c.start_mem_support]; decide)
  exact ⟨a,b,break_cycle h hc' (Walk.adj_toSubgraph_iff_mem_edges.mp (mem_around.mp hb))⟩

lemma split_tree [Fintype V] {a b : V}
    (hf : (G.deleteEdges {s(a,b)}).IsAcyclic) (h : G.Adj u v)
    (he : s(u,v) ≠ s(a,b)) :
    ∃ S : Finset V, u ∈ S ∧ v ∉ S ∧
      ∀ i ∈ S, ∀ j ∉ S, G.Adj i j → (i = u ∧ j = v) ∨ s(i,j) = s(a,b) := by
  let F := (G.deleteEdges {s(a,b)}).deleteEdges {s(u,v)}
  have no : ¬ F.Reachable u v :=
    isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hf
      (deleteEdges_adj.mpr ⟨h,he⟩))
  let S := univ.filter fun i => F.Reachable u i
  have hu : u ∈ S := mem_filter.mpr ⟨mem_univ _, Reachable.rfl⟩
  have hv : v ∉ S := fun z => no (mem_filter.mp z).2
  refine ⟨S,hu,hv,?_⟩
  intro i hi j hj e
  by_cases g : s(i,j) = s(a,b)
  · exact Or.inr g
  left
  by_cases p : s(i,j) = s(u,v)
  · rcases Sym2.eq_iff.mp p with pq|pq
    · exact pq
    · exact (hv (pq.1 ▸ hi)).elim
  have t : F.Adj i j := deleteEdges_adj.mpr ⟨deleteEdges_adj.mpr ⟨e,g⟩,p⟩
  exact (hj (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.trans t.reachable⟩)).elim

end Remove

section Count
variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

lemma erase_count {a b : V} (h : G.Adj a b) :
    (G.deleteEdges {s(a,b)}).edgeFinset.card + 1 = G.edgeFinset.card := by
  have e : (G.deleteEdges {s(a,b)}).edgeFinset = G.edgeFinset.erase s(a,b) := by
    ext t
    simp [edgeSet_deleteEdges,and_comm]
  rw [e,card_erase_add_one]
  exact G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr h)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma erase_cycle_connected (hc : G.Connected) {p : G.Walk u u} (hp : p.IsCycle)
    (hx : s(x,y) ∈ p.edges) : (G.deleteEdges {s(x,y)}).Connected :=
  hc.preconnected.connected_deleteEdges_of_not_isBridge fun hb => hb.notMem_edges_of_isCycle hp hx

lemma edge_forced (hc : G.Connected) (h : G.edgeFinset.card ≤ Fintype.card V)
    {c : G.Walk x x} {d : G.Walk y y} (hx : c.IsCycle) (hy : d.IsCycle)
    {e : Sym2 V} (he : e ∈ c.edges) : e ∈ d.edges := by
  induction e using Sym2.ind with | _ u v =>
    have h' := erase_cycle_connected hc hx he
    have cnt := erase_count (c.adj_of_mem_edges he)
    have hh : (G.deleteEdges {s(u,v)}).IsTree := by
      apply isTree_iff_connected_and_card.mpr
      refine ⟨h', le_antisymm ?_ h'.card_vert_le_card_edgeSet_add_one⟩
      rw [Nat.card_eq_fintype_card,← edgeFinset_card,cnt,Nat.card_eq_fintype_card]
      exact h
    by_contra nh
    have sub : ∀ a ∈ d.edges, a ∈ (G.deleteEdges {s(u,v)}).edgeSet := by
      rw [edgeSet_deleteEdges]
      intro a ha
      exact ⟨d.edges_subset_edgeSet ha,show a ≠ s(u,v) from fun eq => nh (eq ▸ ha)⟩
    exact hh.2 (d.transfer _ sub) (hy.transfer sub)

/-- For a connected graph the cycle formulation is precisely the edge count in
the original author's Lean statement. -/
lemma atMostOne_iff_card (hc : G.Connected) :
    AtMostOneCycle G ↔ G.edgeFinset.card ≤ Fintype.card V := by
  constructor
  · intro h
    by_cases ha : G.IsAcyclic
    · have : G.IsTree := ⟨hc,ha⟩
      exact Nat.le_of_succ_le this.card_edgeFinset.le
    unfold IsAcyclic at ha
    push Not at ha
    obtain ⟨a,c,hc'⟩ := ha
    obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (around c a).card by
      rw [around_card hc' c.start_mem_support]; decide)
    have e := Walk.adj_toSubgraph_iff_mem_edges.mp (mem_around.mp hb)
    have t : (G.deleteEdges {s(a,b)}).IsTree :=
      ⟨erase_cycle_connected hc hc' e,break_cycle h hc' e⟩
    exact ((erase_count (c.adj_of_mem_edges e)).symm.trans t.card_edgeFinset).le
  · intro h u v c d hc' hd _
    exact ⟨edge_forced hc h hc' hd,edge_forced hc h hd hc'⟩

end Count

section Algebra
variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

lemma lap_at (f : V → ℤ) (u : V) :
    laplacian G f u = G.degree u * f u - ∑ v ∈ G.neighborFinset u, f v :=
  G.lapMatrix_mulVec_apply u f


variable {A : Type} [AddCommGroup A]

lemma symm_neighbors (S : Finset V) (f : V → V → A) :
    (∑ x ∈ S, ∑ y ∈ S ∩ G.neighborFinset x, f x y) =
      ∑ x ∈ S, ∑ y ∈ S ∩ G.neighborFinset x, f y x := by
  simp only [← filter_mem_eq_inter,sum_filter,mem_neighborFinset]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by simp only [G.adj_comm y x]

lemma flux (f : V → A) (S : Finset V) :
    (∑ x ∈ S, ∑ y ∈ G.neighborFinset x, (f x - f y)) =
      ∑ x ∈ S, ∑ y ∈ G.neighborFinset x \ S, (f x - f y) := by
  have z : (∑ x ∈ S, ∑ y ∈ S ∩ G.neighborFinset x, (f x - f y)) = 0 := by
    simp only [sum_sub_distrib]
    exact sub_eq_zero.mpr (symm_neighbors (G := G) S (fun x _ => f x))
  conv => rhs; rw [← add_zero (∑ x ∈ S, _), ← z, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  have aux : G.neighborFinset x \ (S ∩ G.neighborFinset x) = G.neighborFinset x \ S := by
    ext y
    by_cases h : y ∈ G.neighborFinset x <;> simp [h]
  rw [← aux,sum_sdiff inter_subset_right]

lemma lap_as_sum (f : V → ℤ) (x : V) :
    laplacian G f x = ∑ y ∈ G.neighborFinset x, (f x - f y) := by
  rw [lap_at,sum_sub_distrib,sum_const,card_neighborFinset_eq_degree,nsmul_eq_mul]

lemma lap_sum (f : V → ℤ) : ∑ x, laplacian G f x = 0 := by
  simp only [lap_as_sum]
  rw [flux]
  simp [sdiff_eq_empty_iff_subset.mpr (subset_univ _)]

lemma bound_peak {S : Finset V} {f : V → ℤ} (h : ∀ x ∈ S, ∀ y ∉ S, f y < f x) :
    (boundary G S : ℤ) ≤ ∑ x ∈ S, laplacian G f x := by
  simp only [lap_as_sum]
  rw [flux,boundary_eq,Nat.cast_sum]
  apply sum_le_sum
  intro x hx
  calc
    _ = ∑ _y ∈ G.neighborFinset x \ S, (1 : ℤ) := by simp
    _ ≤ _ := sum_le_sum fun y hy => by have := h x hx y (mem_sdiff.mp hy).2; omega

lemma peak (f : V → ℤ) (h : ¬ ∀ x y, f x = f y) :
    ∃ S : Finset V, (∃ u, u ∈ S) ∧ (∃ v, v ∉ S) ∧ ∀ x ∈ S, ∀ y ∉ S, f y < f x := by
  push Not at h
  obtain ⟨x,y,h⟩ := h
  obtain ⟨a,_,ha⟩ := exists_max_image univ f ⟨x,mem_univ _⟩
  let S := univ.filter (fun z => f z = f a)
  refine ⟨S, ⟨a,by simp [S]⟩,?_,?_⟩
  · by_contra! hc
    exact h ((mem_filter.mp (hc x)).2.trans (mem_filter.mp (hc y)).2.symm)
  · intro i hi j hj
    rw [(mem_filter.mp hi).2]
    exact lt_of_le_of_ne (ha _ (mem_univ _)) fun z => hj (mem_filter.mpr ⟨mem_univ _,z⟩)

lemma connected_ker (hc : G.Connected) (f : V → ℤ) (h : laplacian G f = 0) :
    ∀ x y, f x = f y := by
  by_contra ne
  obtain ⟨S,⟨x,hx⟩,⟨y,hy⟩,p⟩ := peak f ne
  obtain ⟨i,hi,j,hj,e⟩ := across hc hx hy
  have z := bound_peak (G := G) p
  have m : 0 < boundary G S := by
    rw [boundary_eq]
    exact sum_pos' (fun _ _ => Nat.zero_le _)
      ⟨i,hi,card_pos.mpr ⟨j,mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr e,hj⟩⟩⟩
  simp [h] at z
  omega

-- Adding the all-ones matrix makes the Laplacian nonsingular.
def regLap (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℤ :=
  G.lapMatrix ℤ + Matrix.of fun _ _ => (1 : ℤ)

lemma regLap_at (f : V → ℤ) (x : V) :
    ((regLap G).mulVec f) x = laplacian G f x + ∑ y, f y := by
  rw [regLap,Matrix.add_mulVec,Pi.add_apply]
  change laplacian G f x + _ = _
  simp [Matrix.mulVec,dotProduct]

lemma regLap_recover (hc : G.Connected) {f : V → ℤ}
    (h : ∑ x, ((regLap G).mulVec f) x = 0) :
    (∑ x, f x) = 0 ∧ laplacian G f = (regLap G).mulVec f := by
  let _ : Nonempty V := hc.nonempty
  simp only [regLap_at,sum_add_distrib,lap_sum,zero_add,sum_const,card_univ,nsmul_eq_mul] at h
  have z := (mul_eq_zero.mp h).resolve_left (by exact_mod_cast Fintype.card_ne_zero)
  exact ⟨z, by funext i; rw [regLap_at,z,add_zero]⟩

lemma det_ne (hc : G.Connected) : (regLap G).det ≠ 0 := by
  intro e
  obtain ⟨f,ne,h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr e
  have ⟨s,g⟩ := regLap_recover (f := f) hc (by simp [h])
  apply ne
  let _ : Nonempty V := hc.nonempty
  funext i
  have he := sum_congr (s₁ := univ) (s₂ := univ) rfl
    (fun x _ => connected_ker hc f (g.trans h) x i)
  rw [s,sum_const,card_univ,nsmul_eq_mul] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (by exact_mod_cast Fintype.card_ne_zero)

abbrev qmap (G : SimpleGraph V) [DecidableRel G.Adj] :
    (V → ℤ) →ₗ[ℤ] Cokernel G := (LinearMap.range (laplacian G)).mkQ

lemma qzero {f : V → ℤ} : qmap G f = 0 ↔ ∃ z, laplacian G z = f :=
  Submodule.Quotient.mk_eq_zero _

lemma classify (hc : G.Connected) (f : V → ℤ) :
    qmap G f ∈ criticalGroup G ↔ ∑ x, f x = 0 := by
  change IsOfFinAddOrder _ ↔ _
  rw [isOfFinAddOrder_iff_zsmul_eq_zero]
  constructor
  · rintro ⟨k,hk,he⟩
    rw [← map_zsmul,qzero] at he
    obtain ⟨z,hz⟩ := he
    have a := lap_sum (G := G) z
    rw [hz] at a
    simp only [Pi.smul_apply, zsmul_eq_mul, ← mul_sum] at a
    exact (mul_eq_zero.mp a).resolve_left hk
  · intro h
    refine ⟨(regLap G).det,det_ne hc,?_⟩
    rw [← map_zsmul,qzero]
    let y := (regLap G).adjugate.mulVec f
    have r : (regLap G).mulVec y = (regLap G).det • f := by
      dsimp only [y]
      rw [Matrix.mulVec_mulVec,Matrix.mul_adjugate,Matrix.smul_mulVec,Matrix.one_mulVec]
    have g : ∑ x, (regLap G).mulVec y x = 0 := by
      rw [r]
      simp only [Pi.smul_apply, zsmul_eq_mul, ← mul_sum, h, mul_zero]
    exact ⟨y,(regLap_recover hc g).2.trans r⟩

def coin (u v : V) : ℤ := if u = v then 1 else 0

lemma coins (f : V → ℤ) : ∑ u, f u • coin u = f := by
  funext x
  rw [Finset.sum_apply]
  simp [coin]

lemma coin_sum (u : V) : ∑ x, coin u x = 1 := by simp [coin]

def point (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) : Cokernel G :=
  qmap G (coin x)

lemma point_diff (hc : G.Connected) (x y : V) :
    point G x - point G y ∈ criticalGroup G := by
  unfold point
  rw [← map_sub,classify hc]
  simp only [Pi.sub_apply,sum_sub_distrib,coin_sum,sub_self]

lemma lap_coin (x : V) :
    laplacian G (coin x) = ∑ y ∈ G.neighborFinset x, (coin x - coin y) := by
  funext i
  rw [lap_at,Finset.sum_apply]
  simp only [Pi.sub_apply, sum_sub_distrib, sum_const, nsmul_eq_mul, card_neighborFinset_eq_degree]
  simp only [coin, sum_ite_eq, sum_ite_eq', mem_neighborFinset, G.adj_comm i x]
  by_cases h : x = i
  · subst i; rfl
  · simp [h]

def Balanced (G : SimpleGraph V) [DecidableRel G.Adj] (h : V → A) : Prop :=
  ∀ x, ∑ y ∈ G.neighborFinset x, (h x - h y) = 0

lemma points_balanced : Balanced G (point G) := by
  intro x
  have h := (qzero (G := G)).mpr (show ∃ z, laplacian G z = laplacian G (coin x) from
    ⟨coin x,rfl⟩)
  rwa [lap_coin,map_sum] at h

def evalH (h : V → A) : (V → ℤ) →ₗ[ℤ] A where
  toFun f := ∑ x, f x • h x
  map_add' f g := by simp only [Pi.add_apply,add_smul,sum_add_distrib]
  map_smul' k f := by simp only [Pi.smul_apply,RingHom.id_apply, smul_sum,
      zsmul_eq_mul, Int.cast_id, mul_smul]

lemma eval_coin (h : V → A) (x : V) : evalH h (coin x) = h x := by
  change (∑ y, coin x y • h y) = h x
  simp [coin,ite_smul]

lemma lift_harmonic {h : V → A} (hh : Balanced G h) :
    ∃ F : Cokernel G →ₗ[ℤ] A, ∀ x, F (point G x) = h x := by
  have kills : LinearMap.range (laplacian G) ≤ LinearMap.ker (evalH h) := by
    rintro _ ⟨f,rfl⟩
    rw [LinearMap.mem_ker,← coins f,map_sum,map_sum]
    apply sum_eq_zero
    intro i _
    rw [map_smul, map_smul,lap_coin,map_sum]
    simp only [map_sub,eval_coin,hh i,smul_zero]
  exact ⟨(LinearMap.range (laplacian G)).liftQ (evalH h) kills,eval_coin h⟩

lemma transport_h (f : G ≃g G) : Balanced G (fun x => point G (f x)) := by
  intro x
  rw [← points_balanced (G := G) (f x)]
  refine sum_bij' (fun y _ => f y) (fun z _ => f.symm z) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro y hy
    rwa [mem_neighborFinset,f.map_adj_iff,← mem_neighborFinset]
  · intro y hy
    rw [mem_neighborFinset,← f.map_adj_iff, RelIso.apply_symm_apply]
    exact (G.mem_neighborFinset _ _).mp hy
  · exact fun y _ => RelIso.symm_apply_apply _ y
  · exact fun y _ => RelIso.apply_symm_apply _ y

lemma gen (h : IsAddCyclic (criticalGroup G)) :
    ∃ g : Cokernel G, g ∈ criticalGroup G ∧
      ∀ a ∈ criticalGroup G, ∃ n : ℤ, n • g = a := by
  obtain ⟨g,hg⟩ := h.exists_zsmul_surjective
  refine ⟨g.1,g.2,?_⟩
  intro a ha
  obtain ⟨k,hk⟩ := hg ⟨a,ha⟩
  exact ⟨k,congrArg Subtype.val hk⟩

lemma map_torsion (F : Cokernel G →ₗ[ℤ] Cokernel G) {a : Cokernel G}
    (ha : a ∈ criticalGroup G) : F a ∈ criticalGroup G := by
  change IsOfFinAddOrder _ at ha ⊢
  obtain ⟨k,hk,he⟩ := isOfFinAddOrder_iff_zsmul_eq_zero.mp ha
  exact isOfFinAddOrder_iff_zsmul_eq_zero.mpr ⟨k,hk,by rw [← map_zsmul,he,map_zero]⟩

lemma commute_critical (h : IsAddCyclic (criticalGroup G))
    (F H : Cokernel G →ₗ[ℤ] Cokernel G) {a : Cokernel G} (ha : a ∈ criticalGroup G) :
    F (H a) = H (F a) := by
  obtain ⟨g,hg,all⟩ := gen h
  obtain ⟨i,hi⟩ := all _ (map_torsion F hg)
  obtain ⟨j,hj⟩ := all _ (map_torsion H hg)
  obtain ⟨k,rfl⟩ := all a ha
  simp only [map_zsmul, ← hi, ← hj]
  rw [smul_comm j i]

omit [DecidableEq V] in
lemma balanced_mod {v : V → ZMod 2} (hm : Harmonic G v) : Balanced G v := by
  intro x
  rw [sum_sub_distrib,sum_const,card_neighborFinset_eq_degree,nsmul_eq_mul,hm x,sub_self]

lemma thin (hc : G.Connected) (h : IsAddCyclic (criticalGroup G)) : Thin G := by
  obtain ⟨g,_,all⟩ := gen h
  have nonzero : ∀ (u : V → ZMod 2) (F : Cokernel G →ₗ[ℤ] ZMod 2),
      (∀ x, F (point G x) = u x) → ¬ Flat u → F g ≠ 0 := by
    intro u F fe hu hz
    apply hu
    intro x y
    obtain ⟨k,hk⟩ := all _ (point_diff hc x y)
    rw [← fe,← fe, ← sub_eq_zero,← map_sub,← hk,map_zsmul,hz,smul_zero]
  intro u v hu hv h1 h2 x y
  obtain ⟨F,fe⟩ := lift_harmonic (balanced_mod hu)
  obtain ⟨H,he⟩ := lift_harmonic (balanced_mod hv)
  have tr : ∀ i j : ZMod 2, i ≠ 0 → j ≠ 0 → i = j := by decide
  have e := tr _ _ (nonzero u F fe h1) (nonzero v H he h2)
  obtain ⟨k,hk⟩ := all _ (point_diff hc x y)
  rw [← fe,← fe,← he,← he,← map_sub,← map_sub,← hk,map_zsmul,map_zsmul,e]

omit [Fintype V] in
lemma sub_coin (S : Finset V) (x : V) :
    (∑ y ∈ S, coin x y) = if x ∈ S then 1 else 0 := by simp [coin]

-- On a graph without small cuts a principal divisor cannot move just two chips.
/-- Every nonempty proper vertex set has at least three edges leaving it. -/
def CutBound (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ ⦃S : Finset V⦄ ⦃a b : V⦄, a ∈ S → b ∉ S → 3 ≤ boundary G S

lemma distinct_of_cut (cut : CutBound G) (e : x ≠ y)
    (h : point G x - point G y = point G u - point G v) : x = u := by
  unfold point at h
  rw [← map_sub, ← map_sub, ← sub_eq_zero, ← map_sub, qzero] at h
  obtain ⟨f,hf⟩ := h
  have co : ∀ a b, f a = f b := by
    by_contra hn
    obtain ⟨S,⟨a,ha⟩,⟨b,hb⟩,p⟩ := peak f hn
    have le := bound_peak (G := G) p
    rw [hf] at le
    simp only [Pi.sub_apply,sum_sub_distrib,sub_coin] at le
    have ge := cut ha hb
    split_ifs at le <;> omega
  have z : laplacian G f x = 0 := by
    rw [lap_as_sum]
    exact sum_eq_zero (fun a _ => sub_eq_zero.mpr (co x a))
  rw [hf] at z
  by_contra ne
  have nx : u ≠ x := Ne.symm ne
  simp [coin,e.symm,nx] at z
  split_ifs at z <;> omega

/-- The divisor class of an ordered pair of distinct vertices determines both vertices. -/
lemma ordered_pair (cut : CutBound G) (e : x ≠ y)
    (h : point G x - point G y = point G u - point G v) : x = u ∧ y = v :=
  ⟨distinct_of_cut cut e h, distinct_of_cut cut e.symm
    (by simpa only [neg_sub] using congrArg Neg.neg h)⟩

/-- Two automorphisms with the same action on point differences coincide. -/
lemma faithful (cut : CutBound G) (f g : G ≃g G)
    (h : ∀ a b : V, point G (f a) - point G (f b) = point G (g a) - point G (g b))
    (x : V) : f x = g x := by
  by_cases hx : ∀ y, x = y
  · exact (hx (f x)).symm.trans (hx (g x))
  push Not at hx
  obtain ⟨y,hy⟩ := hx
  exact distinct_of_cut cut (fun e => hy (f.injective e)) (h x y)

/-- In a connected graph with no small cut, a cyclic critical group forces
the whole automorphism group to be abelian. No transitivity is assumed. -/
lemma abelian_of_cut (hc : G.Connected) (cut : CutBound G)
    (h : IsAddCyclic (criticalGroup G)) : Abelian G := by
  intro f g x
  by_cases hx : ∀ y, x = y
  · exact (hx (f (g x))).symm.trans (hx (g (f x)))
  push Not at hx
  obtain ⟨y,e⟩ := hx
  obtain ⟨F,fe⟩ := lift_harmonic (transport_h f)
  obtain ⟨H,he⟩ := lift_harmonic (transport_h g)
  have t := commute_critical h F H (point_diff hc x y)
  simp only [map_sub,fe,he] at t
  exact distinct_of_cut cut (fun eq => e (g.injective (f.injective eq))) t

lemma abelian (hc : G.Connected) (ht : IsVertexTransitive G ∨ IsEdgeTransitive G)
    (h : IsAddCyclic (criticalGroup G)) (hd : ∀ a, 3 ≤ G.degree a) : Abelian G :=
  abelian_of_cut hc (fun {_ _ _} ha hb => boundary_ge hc ht hd ha hb) h

omit [DecidableEq V] in
lemma balanced_image {h : V → A} (hh : Balanced G h) {B : Type} [AddCommGroup B]
    (F : A →+ B) : Balanced G (fun x => F (h x)) := by
  intro x
  simpa only [map_sum,map_sub,map_zero] using congrArg F (hh x)

lemma equal_across {a b : V} (hf : (G.deleteEdges {s(a,b)}).IsAcyclic)
    {h : V → A} (hh : Balanced G h) (he : h a = h b) (g : G.Adj u v) :
    h u = h v := by
  have aux : ∀ i j, s(i,j) = s(a,b) → h i = h j := by
    intro i j e
    rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact he
    · exact he.symm
  by_cases e : s(u,v) = s(a,b)
  · exact aux u v e
  obtain ⟨S,hu,hv,spec⟩ := split_tree hf g e
  have total : (∑ i ∈ S, ∑ j ∈ G.neighborFinset i \ S, (h i - h j)) = 0 := by
    rw [← flux]
    exact sum_eq_zero fun x _ => hh x
  have inner : ∀ i ∈ S, ∀ j ∈ G.neighborFinset i \ S, (i = u ∧ j = v) ∨ h i = h j := by
    intro i hi j hj
    exact (spec i hi j (mem_sdiff.mp hj).2
      ((G.mem_neighborFinset _ _).mp (mem_sdiff.mp hj).1)).imp_right (aux i j)
  rw [sum_eq_single_of_mem u hu] at total
  · rw [sum_eq_single_of_mem v (mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr g,hv⟩)] at total
    · exact sub_eq_zero.mp total
    · intro j hj ne
      exact sub_eq_zero.mpr ((inner u hu j hj).resolve_left (fun z => ne z.2))
  · intro i hi ne
    exact sum_eq_zero fun j hj => sub_eq_zero.mpr
      ((inner i hi j hj).resolve_left (fun z => ne z.1))

lemma kill_all (hc : G.Connected) {a b : V} (hf : (G.deleteEdges {s(a,b)}).IsAcyclic)
    (F : Cokernel G →+ A) (he : F (point G a) = F (point G b))
    {z : Cokernel G} (hz : z ∈ criticalGroup G) : F z = 0 := by
  have bal := balanced_image (points_balanced (G := G)) F
  have co : ∀ x, F (point G x) = F (point G a) := by
    apply spread (P := fun v => F (point G v) = F (point G a)) hc _ (rfl : F (point G a) = _)
    exact fun x y g h => (equal_across hf bal he g.symm).trans h
  obtain ⟨f,hf⟩ := (LinearMap.range (laplacian G)).mkQ_surjective z
  change qmap G f = z at hf
  subst z
  have zero := (classify hc f).mp hz
  rw [← coins f,map_sum,map_sum]
  simp only [map_zsmul]
  change (∑ x, f x • F (point G x)) = 0
  simp only [co,← sum_smul,zero,zero_smul]

lemma cyclic_of_one (hc : G.Connected) (h : AtMostOneCycle G) :
    IsAddCyclic (criticalGroup G) := by
  obtain ⟨a,b,hf⟩ := choose_cut_edge hc h
  let z := point G a - point G b
  let H := AddSubgroup.zmultiples z
  let F := QuotientAddGroup.mk' H
  have he : F (point G a) = F (point G b) := by
    rw [← sub_eq_zero, ← map_sub]
    exact (QuotientAddGroup.eq_zero_iff (N := H) z).mpr
      (AddSubgroup.mem_zmultiples_iff.mpr ⟨1,one_zsmul z⟩)
  refine ⟨⟨⟨z,point_diff hc a b⟩,?_⟩⟩
  intro x
  have hm := (QuotientAddGroup.eq_zero_iff (N := H) x.val).mp (kill_all hc hf F he x.property)
  obtain ⟨k,hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hm
  exact ⟨k,Subtype.ext hk⟩

theorem critical_iff (hc : G.Connected) (ht : IsVertexTransitive G ∨ IsEdgeTransitive G) :
    IsAddCyclic (criticalGroup G) ↔ AtMostOneCycle G :=
  ⟨fun h => solve_graph hc ht (thin hc h) (abelian hc ht h),cyclic_of_one hc⟩

theorem critical_iff_card (hc : G.Connected)
    (ht : IsVertexTransitive G ∨ IsEdgeTransitive G) :
    IsAddCyclic (criticalGroup G) ↔ G.edgeFinset.card ≤ Fintype.card V :=
  (critical_iff hc ht).trans (atMostOne_iff_card hc)

end Algebra
end Sandpile
end
