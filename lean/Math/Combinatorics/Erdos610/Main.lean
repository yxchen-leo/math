/-
Copyright 2025, 2026 The Formal Conjectures Authors.
Portions adapted from the two source revisions listed below.
This file contains modifications and an independent proof.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# A uniform bound for clique transversals (Erdős 610, part i)

For every integer q ≥ 1, every simple graph on n ≥ 2^(256 q^4) vertices
satisfies τ ≤ n - q √n. The final theorems give a single diverging
multiplier, uniform in all graphs. No clique coloring conjecture is used.

The first three definitions are from Google DeepMind's Formal Conjectures,
revision 9097e2f90e66d2f6244209cb1c07f7120d17ec53, file
FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Clique.lean.
The two set-based definitions are adapted from PR 7140, revision
1584447424bec3db6589383ce59a2798c2010ce7 (the predicate is renamed to
avoid a name collision). Both sources are licensed under Apache-2.0.
The equivalence, counting argument and asymptotic proof are included here.
-/

@[expose] public section

namespace SimpleGraph
variable {V : Type*}

/-- `s` is a maximal clique of `G` with at least two vertices. -/
def IsBigMaximalClique (G : SimpleGraph V) (s : Finset V) : Prop :=
  Maximal (fun t : Finset V ↦ G.IsClique (t : Set V)) s ∧ 2 ≤ s.card

/-- `T` meets every maximal clique of `G` with at least two vertices. -/
def IsCliqueTransversal (G : SimpleGraph V) (T : Finset V) : Prop :=
  ∀ s, G.IsBigMaximalClique s → ∃ v ∈ s, v ∈ T

/-- The clique transversal number $\tau(G)$: the minimal number of vertices that meet every
maximal clique of `G` with at least two vertices, so isolated vertices are not counted. -/
noncomputable def cliqueTransversalNumber (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ T : Finset V, G.IsCliqueTransversal T ∧ T.card = k}

end SimpleGraph

namespace SimpleGraph
variable {V : Type*}

/-- A set meeting every nontrivial maximal clique of a graph. -/
def IsCliqueTransversalSet (G : SimpleGraph V) (s : Set V) : Prop :=
  ∀ t : Set V, Maximal G.IsClique t → t.Nontrivial → (s ∩ t).Nonempty

/-- The least size of a clique transversal, ignoring isolated vertices. -/
noncomputable def cliqueTransversalNum (G : SimpleGraph V) [Fintype V] : ℕ :=
  sInf {k | ∃ s : Finset V, G.IsCliqueTransversalSet (s : Set V) ∧ s.card = k}

end SimpleGraph

namespace SimpleGraph
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

open Finset

/-- A clique maximal among finite subgraphs is maximal among all subsets
of the finite vertex type, and conversely. -/
theorem big_iff_nontrivial (U : Finset V) :
    G.IsBigMaximalClique U ↔ Maximal G.IsClique (U : Set V) ∧ (U : Set V).Nontrivial := by
  classical
  constructor
  · intro hu
    refine ⟨⟨hu.1.1,?_⟩, one_lt_card.mp hu.2⟩
    intro C hC hsub x hx
    have hh : G.IsClique (↑C.toFinset : Set V) := by simpa using hC
    exact hu.1.2 hh
      (fun z hz => Set.mem_toFinset.mpr (hsub hz)) (Set.mem_toFinset.mpr hx)
  · rintro ⟨hc,hn⟩
    refine ⟨⟨hc.1,?_⟩, one_lt_card.mpr hn⟩
    intro T ht hUT x hx
    exact hc.2 ht (fun _ ha => hUT ha) hx

/-- The finite-set and set formulations coincide, including the empty graph. -/
theorem set_iff_finset (S : Finset V) :
    G.IsCliqueTransversalSet S ↔ G.IsCliqueTransversal S := by
  classical
  constructor
  · intro h U hu
    obtain ⟨hc, hn⟩ := (big_iff_nontrivial U).mp hu
    obtain ⟨v, hs, hv⟩ := h U hc hn
    exact ⟨v, hv, hs⟩
  · intro h C hc hn
    have he : G.IsBigMaximalClique C.toFinset := by
      rw [big_iff_nontrivial,Set.coe_toFinset]
      exact ⟨hc,hn⟩
    obtain ⟨v,hv,hs⟩ := h C.toFinset he
    exact ⟨v,hs,Set.mem_toFinset.mp hv⟩

theorem num_eq_number (G : SimpleGraph V) :
    G.cliqueTransversalNum = G.cliqueTransversalNumber := by
  simp only [cliqueTransversalNum,cliqueTransversalNumber,set_iff_finset]

end SimpleGraph

open Finset
open scoped Classical

namespace CliqueAvoiding
variable {V : Type*} {G : SimpleGraph V} {S T : Finset V} {x y : V}

/-- No inclusion-maximal clique with at least two vertices lies in the set. -/
def Free (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ C : Set V, Maximal G.IsClique C → C.Nontrivial → ¬ C ⊆ (S : Set V)

/-- Maximality prevents a clique from lying inside a single open neighborhood. -/
theorem not_all_adj {C : Set V} (hC : Maximal G.IsClique C) (y : V)
    (h : ∀ a ∈ C, G.Adj y a) : False := by
  have hi := hC.1.insert (a := y) fun a ha _ => h a ha
  exact (h y (hC.2 hi (Set.subset_insert y C) (Set.mem_insert y C))).ne rfl

theorem Free.mono (hS : Free G S) (h : T ⊆ S) : Free G T :=
  fun C hc hn ht => hS C hc hn (fun _ ha => h (ht ha))

section
variable [DecidableEq V]

/-- A new obstruction contains the vertex just inserted. -/
theorem obstruction (hs : Free G S) (h : ¬Free G (insert x S)) :
    ∃ C : Set V, Maximal G.IsClique C ∧ C.Nontrivial ∧
      x ∈ C ∧ ∀ w ∈ C, w ≠ x → w ∈ S ∧ G.Adj x w := by
  unfold Free at h
  push Not at h
  obtain ⟨C, hc, hn, hi⟩ := h
  have hx : x ∈ C := Classical.byContradiction fun hx =>
    hs C hc hn (fun w hw => (mem_insert.mp (hi hw)).resolve_left (fun e => hx (e ▸ hw)))
  exact ⟨C, hc, hn, hx, fun w hw e =>
    ⟨(mem_insert.mp (hi hw)).resolve_left e, hc.1 hx hw e.symm⟩⟩

end

/-- All contacts with a specified part of the vertex set. -/
noncomputable def contacts (G : SimpleGraph V) (S : Finset V) (x : V) : Finset V :=
  S.filter (G.Adj x)

@[simp] theorem mem_contacts : y ∈ contacts G S x ↔ y ∈ S ∧ G.Adj x y := mem_filter

/-- Count ordered edges across two sets in either order. -/
theorem sum_contacts (G : SimpleGraph V) (S T : Finset V) :
    ∑ x ∈ S, (contacts G T x).card = ∑ y ∈ T, (contacts G S y).card := by
  simp only [contacts, card_filter]
  exact (sum_comm).trans (sum_congr rfl fun y _ => sum_congr rfl fun x _ =>
    if_congr (show G.Adj x y ↔ G.Adj y x from ⟨fun h => h.symm,fun h => h.symm⟩) rfl rfl)

end CliqueAvoiding

namespace CliqueAvoiding
namespace Trace

variable {V : Type*} [DecidableEq V]

/-- Subsets of bounded cardinality, including the empty set. -/
def small (U : Finset V) (t : ℕ) := U.powerset.filter (fun S => #S ≤ t)

omit [DecidableEq V] in
@[simp] theorem mem_small {S U : Finset V} {t : ℕ} :
    S ∈ small U t ↔ S ⊆ U ∧ #S ≤ t := by simp [small]

/-- An upper bound convenient for short lists. -/
theorem small_card (U : Finset V) (t : ℕ) : #(small U t) ≤ (#U + 1)^t := by
  induction t with
  | zero =>
    have he : small U 0 ⊆ {∅} := fun S hs => by
      simpa using card_eq_zero.mp (Nat.eq_zero_of_le_zero (mem_small.mp hs).2)
    simpa using card_le_card he
  | succ t ih =>
    let E (x : V) := (small U t).image (insert x)
    have hs : small U (t+1) ⊆ (U.biUnion E) ∪ small U t := by
      intro S hS
      obtain ⟨h,ht⟩ := mem_small.mp hS
      rcases S.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
      · exact mem_union_right _ (mem_small.mpr ⟨h,by simp⟩)
      have hc := card_erase_add_one hx
      exact mem_union_left _ (mem_biUnion.mpr ⟨x,h hx,
        mem_image.mpr ⟨S.erase x,mem_small.mpr
          ⟨Subset.trans (erase_subset x S) h,by omega⟩,insert_erase hx⟩⟩)
    have hE : #(U.biUnion E) ≤ #U * (#U + 1)^t :=
      card_biUnion_le.trans (by
        simpa using sum_le_card_nsmul U (fun x => #(E x)) ((#U+1)^t)
          (fun _ _ => card_image_le.trans ih))
    exact (card_le_card hs).trans ((card_union_le _ _).trans
      ((Nat.add_le_add hE ih).trans (by rw [pow_succ]; exact le_of_eq (by ring))))

variable [Fintype V]

noncomputable def neigh (G : SimpleGraph V) (v : V) := contacts G univ v

omit [DecidableEq V] in
@[simp] theorem mem_neigh {v x : V} {G : SimpleGraph V} :
    x ∈ neigh G v ↔ G.Adj v x := by simp [neigh]

noncomputable def absent (G : SimpleGraph V) (v : V) : Finset (Finset V) :=
  univ.filter fun S => Free G S ∧ v ∉ S

noncomputable def atOutside (G : SimpleGraph V) (v : V) (W : Finset V) : Finset (Finset V) :=
  (absent G v).filter fun S => S \ neigh G v = W

variable {G : SimpleGraph V} {v x y : V} {W S J Q : Finset V}

@[simp] theorem mem_atOutside :
    S ∈ atOutside G v W ↔ Free G S ∧ v ∉ S ∧ S \ neigh G v = W := by
  simp [atOutside, absent, and_assoc]

theorem outside (hs : S ∈ atOutside G v W) :
    W ⊆ S ∧ Free G (insert v W) ∧ v ∉ W ∧ ∀ x ∈ W, ¬G.Adj v x := by
  obtain ⟨hf,hv,rfl⟩ := mem_atOutside.mp hs
  have hsub : S \ neigh G v ⊆ S := sdiff_subset
  have hnon : ∀ x ∈ S \ neigh G v, ¬G.Adj v x :=
    fun x hx ha => (mem_sdiff.mp hx).2 (mem_neigh.mpr ha)
  refine ⟨hsub, ?_, fun h => hv (hsub h), hnon⟩
  by_contra hn
  obtain ⟨C,_,hc,_,hh⟩ := obstruction (hf.mono hsub) hn
  obtain ⟨a,ha,hav⟩ := hc.exists_ne v
  exact hnon a (hh a ha hav).1 (hh a ha hav).2

theorem in_slice (hs : S ∈ atOutside G v W) (hsj : W ⊆ J) (hj : J ⊆ S) :
    J ∈ atOutside G v W := by
  obtain ⟨hf,hv,hw⟩ := mem_atOutside.mp hs
  refine mem_atOutside.mpr ⟨hf.mono hj,fun h => hv (hj h),?_⟩
  rw [← hw] at hsj ⊢
  exact Subset.antisymm (sdiff_subset_sdiff hj Subset.rfl)
    (fun _ h => mem_sdiff.mpr ⟨hsj h,(mem_sdiff.mp h).2⟩)

/-- Possible deletions in reconstructing a state. -/
noncomputable def extra (G : SimpleGraph V) (v : V) (J : Finset V) :=
  (neigh G v).filter fun x =>
    x ∉ J ∧ Free G (insert x J) ∧ ¬Free G (insert x (insert v J))

@[simp] theorem mem_extra : x ∈ extra G v J ↔
    G.Adj v x ∧ x ∉ J ∧ Free G (insert x J) ∧ ¬Free G (insert x (insert v J)) := by
  simp [extra]

/-- Within one trace class even an ordered inclusion of traces prevents adjacency. -/
theorem incomparable (hf : Free G (insert v J)) (hx : x ∈ extra G v J)
    (hy : y ∈ extra G v J)
    (hsub : contacts G (J ∩ neigh G v) x ⊆ contacts G (J ∩ neigh G v) y) :
    ¬G.Adj x y := by
  obtain ⟨_,_,hxf,hxb⟩ := mem_extra.mp hx
  have hvy := (mem_extra.mp hy).1
  obtain ⟨C,hc,hn,hs⟩ : ∃ C : Set V, Maximal G.IsClique C ∧ C.Nontrivial ∧
      C ⊆ (↑(insert x (insert v J)) : Set V) := by
    unfold Free at hxb
    push Not at hxb
    exact hxb
  have hxc : x ∈ C := by
    by_contra h
    exact hf C hc hn (fun a ha => (mem_insert.mp (hs ha)).resolve_left fun e => h (e ▸ ha))
  have hvc : v ∈ C := by
    by_contra h
    apply hxf C hc hn
    intro a ha
    rcases mem_insert.mp (hs ha) with e | hi
    · exact mem_insert.mpr (Or.inl e)
    exact mem_insert_of_mem ((mem_insert.mp hi).resolve_left fun e => h (e ▸ ha))
  intro hxy
  apply not_all_adj hc y
  intro a ha
  by_cases eax : a = x
  · exact eax.symm ▸ hxy.symm
  by_cases eav : a = v
  · exact eav.symm ▸ hvy.symm
  have hj : a ∈ J :=
    (mem_insert.mp ((mem_insert.mp (hs ha)).resolve_left eax)).resolve_left eav
  exact (mem_contacts.mp (hsub (mem_contacts.mpr
    ⟨mem_inter.mpr ⟨hj,mem_neigh.mpr (hc.1 hvc ha (Ne.symm eav))⟩,
      hc.1 hxc ha (Ne.symm eax)⟩))).2

omit [Fintype V] in
/-- A whole independent class can be adjoined to the fixed state. -/
theorem join_independent (hf : Free G J) {U : Finset V}
    (h : ∀ x ∈ U, Free G (insert x J)) (hi : ∀ x ∈ U, ∀ y ∈ U, ¬G.Adj x y) :
    Free G (U ∪ J) := by
  intro C hc hn hs
  obtain ⟨x,hxc,hxj⟩ := Set.not_subset.mp (hf C hc hn)
  have hx : x ∈ U := (mem_union.mp (hs hxc)).resolve_right hxj
  apply h x hx C hc hn
  intro y hy
  rcases mem_union.mp (hs hy) with hu|hj
  · exact mem_insert.mpr (Or.inl (Classical.byContradiction
      fun e => hi y hu x hx (hc.1 hy hxc e)))
  exact mem_insert_of_mem hj

theorem independent_extras {B : Finset V} (hj : J ∈ atOutside G v W)
    (he : ∀ x ∈ B, x ∈ extra G v J) (hi : ∀ x ∈ B, ∀ y ∈ B, ¬G.Adj x y) :
    2^ #B ≤ #(atOutside G v W) := by
  rw [← card_powerset]
  apply card_le_card_of_injOn (fun T => T ∪ J)
  · intro T hT
    have ht : T ⊆ B := mem_powerset.mp hT
    obtain ⟨hfJ,hv,hw⟩ := mem_atOutside.mp hj
    have htN : T ⊆ neigh G v := fun x h => mem_neigh.mpr (mem_extra.mp (he _ (ht h))).1
    apply mem_atOutside.mpr
    refine ⟨join_independent hfJ (fun _ h => (mem_extra.mp (he _ (ht h))).2.2.1)
      (fun a ha b hb => hi a (ht ha) b (ht hb)), ?_,?_⟩
    · intro h
      exact (mem_neigh.mp (htN ((mem_union.mp h).resolve_right hv))).ne rfl
    · rw [← hw]
      ext x
      simp only [mem_sdiff, mem_union]
      exact ⟨fun h => ⟨h.1.resolve_left (fun a => h.2 (htN a)),h.2⟩,
        fun h => ⟨Or.inr h.1,h.2⟩⟩
  · have restore (T : Finset V) (hT : T ∈ B.powerset) : (T ∪ J) \ J = T := by
      ext x
      simp only [mem_sdiff, mem_union]
      exact ⟨fun h => h.1.resolve_right h.2, fun h =>
        ⟨Or.inl h,(mem_extra.mp (he _ (mem_powerset.mp hT h))).2.1⟩⟩
    intro T hT U hU e
    exact (restore T hT).symm.trans ((congrArg (fun X => X \ J) e).trans (restore U hU))

theorem class_bound (hj : J ∈ atOutside G v W) (hf : Free G (insert v J))
    (Q : Finset V) :
    2 ^ #((extra G v J).filter (fun x => contacts G (J ∩ neigh G v) x = Q)) ≤
      #(atOutside G v W) := by
  let B := (extra G v J).filter fun x => contacts G (J ∩ neigh G v) x = Q
  have he : ∀ x ∈ B, x ∈ extra G v J := fun _ h => (mem_filter.mp h).1
  have hi : ∀ x ∈ B, ∀ y ∈ B, ¬G.Adj x y := by
    intro x hx y hy
    apply incomparable hf (he _ hx) (he _ hy)
    rw [(mem_filter.mp hx).2, (mem_filter.mp hy).2]
  exact independent_extras hj he hi

/-- A small fiber forces every class of identical traces to be small. -/
theorem extra_bound {t L : ℕ} (hj : J ∈ atOutside G v W) (hf : Free G (insert v J))
    (ht : #(J ∩ neigh G v) ≤ t) (hL : #(atOutside G v W) < 2^L) :
    #(extra G v J) ≤ 2^t * L := by
  let T := J ∩ neigh G v
  let U := extra G v J
  let f (x : V) := contacts G T x
  have h : ∀ x ∈ U, f x ∈ T.powerset := fun x _ =>
    mem_powerset.mpr (fun _ hx => (mem_contacts.mp hx).1)
  have hc (Q : Finset V) (_ : Q ∈ T.powerset) : #(U.filter (fun x => f x = Q)) ≤ L := by
    by_contra! hn
    exact (not_le.mpr hL) ((Nat.pow_le_pow_right (by decide : 0 < 2) hn.le).trans
      (class_bound hj hf Q))
  have ha := sum_le_card_nsmul T.powerset (fun Q => #(U.filter fun x => f x = Q)) L hc
  have he : ∑ Q ∈ T.powerset, #(U.filter fun x => f x = Q) = #U := by
    simpa using sum_fiberwise_of_maps_to h (fun _ => (1 : ℕ))
  rw [he, smul_eq_mul, card_powerset] at ha
  exact ha.trans (Nat.mul_le_mul_right L (Nat.pow_le_pow_right (by decide) ht))

/-- Every configuration has an encoding obtained by deleting neighbors
until the center can be adjoined. -/
theorem encode (hs : S ∈ atOutside G v W) :
    ∃ J ∈ atOutside G v W, Free G (insert v J) ∧ J ⊆ S ∧ S \ J ⊆ extra G v J := by
  have ho := outside hs
  let D := S.powerset.filter fun J => W ⊆ J ∧ Free G (insert v J)
  have hw : W ∈ D := mem_filter.mpr ⟨mem_powerset.mpr ho.1, Subset.rfl, ho.2.1⟩
  obtain ⟨J,hj,hmax⟩ := exists_max_image D Finset.card ⟨W,hw⟩
  obtain ⟨hjS,hwJ,hf⟩ := mem_filter.mp hj
  have hjs := mem_powerset.mp hjS
  have hslice := in_slice hs hwJ hjs
  refine ⟨J,hslice,hf,hjs,?_⟩
  intro x hx
  obtain ⟨hx,hxj⟩ := mem_sdiff.mp hx
  have hN : x ∈ neigh G v := by
    by_contra h
    exact hxj (hwJ ((mem_atOutside.mp hs).2.2 ▸ mem_sdiff.mpr ⟨hx,h⟩))
  have hsx : insert x J ⊆ S := insert_subset hx hjs
  refine mem_extra.mpr ⟨mem_neigh.mp hN,hxj,(mem_atOutside.mp hs).1.mono hsx,?_⟩
  intro h
  rw [insert_comm] at h
  have hle := hmax (insert x J)
    (mem_filter.mpr ⟨mem_powerset.mpr hsx,Subset.trans hwJ (subset_insert _ _),h⟩)
  rw [card_insert_of_notMem hxj] at hle
  omega

noncomputable def low (G : SimpleGraph V) (v : V) (W : Finset V) (t : ℕ) :=
  (atOutside G v W).filter fun S => #(S ∩ neigh G v) ≤ t

/-- Unconditional bound in a fixed outside fiber. -/
theorem low_card (G : SimpleGraph V) (v : V) (W : Finset V) (t : ℕ) :
    #(low G v W t) ≤ (#(neigh G v) + 1)^t := by
  apply le_trans _ (small_card (neigh G v) t)
  apply card_le_card_of_injOn (fun S => S ∩ neigh G v)
  · exact fun _ h => mem_small.mpr ⟨inter_subset_right,(mem_filter.mp h).2⟩
  · have restore (S : Finset V) (h : S ∈ low G v W t) : W ∪ (S ∩ neigh G v) = S := by
      rw [← (mem_atOutside.mp (mem_filter.mp h).1).2.2,sdiff_union_inter]
    intro S hS T hT he
    exact (restore S hS).symm.trans ((congrArg (fun X => W ∪ X) he).trans (restore T hT))

theorem low_by_good {L : ℕ} (t : ℕ) (hL : #(atOutside G v W) < 2^L) :
    #(low G v W t) ≤
      #((atOutside G v W).filter fun J => Free G (insert v J)) * (2^t * L + 1)^t := by
  let D := (low G v W t).filter fun J => Free G (insert v J)
  let A (J : Finset V) := (small (extra G v J) t).image (fun U => U ∪ J)
  have hs : low G v W t ⊆ D.biUnion A := by
    intro S h
    obtain ⟨hs,ht⟩ := mem_filter.mp h
    obtain ⟨J,hj,hf,hjs,he⟩ := encode hs
    have hjt : #(J ∩ neigh G v) ≤ t :=
      (card_le_card (inter_subset_inter hjs Subset.rfl)).trans ht
    have hct : #(S \ J) ≤ t := by
      apply le_trans _ ht
      apply card_le_card
      exact fun x hx => mem_inter.mpr
        ⟨(mem_sdiff.mp hx).1,mem_neigh.mpr (mem_extra.mp (he hx)).1⟩
    exact mem_biUnion.mpr ⟨J,mem_filter.mpr ⟨mem_filter.mpr ⟨hj,hjt⟩,hf⟩,
      mem_image.mpr ⟨S \ J,mem_small.mpr ⟨he,hct⟩,sdiff_union_of_subset hjs⟩⟩
  have hcard (J : Finset V) (hj : J ∈ D) : #(A J) ≤ (2^t * L + 1)^t := by
    obtain ⟨hl,hf⟩ := mem_filter.mp hj
    obtain ⟨hj,ht⟩ := mem_filter.mp hl
    exact card_image_le.trans ((small_card _ _).trans (Nat.pow_le_pow_left
      (Nat.add_le_add_right (extra_bound hj hf ht hL) _) _))
  have hd : D ⊆ (atOutside G v W).filter (fun J => Free G (insert v J)) := by
    intro J h
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
  have hsum := sum_le_card_nsmul D (fun J => #(A J)) _ hcard
  rw [smul_eq_mul] at hsum
  exact (card_le_card hs).trans (card_biUnion_le.trans
    (hsum.trans (Nat.mul_le_mul_right _ (card_le_card hd))))

/-- The factor paid when passing from any short choice to a choice
compatible with the center. -/
def cost (m L : ℕ) := (2^(2*m) * L + 1)^(2*m)

/-- An upper bound for the number of short configurations per good configuration. -/
def FiberCost (G : SimpleGraph V) (m L C : ℕ) : Prop :=
  ∀ v W, #(atOutside G v W) < 2^L →
    #(low G v W (2*m)) ≤ #((atOutside G v W).filter fun J => Free G (insert v J)) * C

theorem fiber_inequality {m L C : ℕ} (hr : FiberCost G m L C)
    (hL : 2 * (#(neigh G v)+1)^(2*m) ≤ 2^L) (W : Finset V) :
    (∑ _S ∈ atOutside G v W, m) ≤
    ∑ S ∈ atOutside G v W, (#(S ∩ neigh G v) +
      if Free G (insert v S) then m * C else 0) := by
  let A := atOutside G v W
  let p (S : Finset V) := #(S ∩ neigh G v) ≤ 2*m
  let B := A.filter fun S => ¬p S
  have hc : #(low G v W (2*m)) + #B = #A :=
    card_filter_add_card_filter_not (s := A) p
  have he : #B * (2*m) ≤ ∑ S ∈ A, #(S ∩ neigh G v) := by
    rw [← smul_eq_mul, ← sum_const]
    apply le_trans (b := ∑ S ∈ B, #(S ∩ neigh G v))
    · exact sum_le_sum fun _ h => (lt_of_not_ge (mem_filter.mp h).2).le
    exact sum_le_sum_of_subset (filter_subset _ _)
  rw [sum_const,smul_eq_mul,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul]
  by_cases h : 2^L ≤ #A
  · have hl := (Nat.mul_le_mul_left 2 (low_card G v W (2*m))).trans (hL.trans h)
    have hi : #A ≤ 2 * #B := by omega
    exact le_add_right ((Nat.mul_le_mul_right m hi).trans
      (le_trans (le_of_eq (by ring : 2 * #B * m = #B * (2*m))) he))
  · have hs := hr _ _ (lt_of_not_ge h)
    rw [← hc, Nat.add_mul, add_comm]
    apply Nat.add_le_add
    · exact le_trans (Nat.mul_le_mul_left #B (show m ≤ 2*m by omega)) he
    exact (Nat.mul_le_mul_right m hs).trans (le_of_eq (by ring))

noncomputable def family (G : SimpleGraph V) : Finset (Finset V) :=
  univ.filter (Free G)

theorem local_inequality {m L C : ℕ} (hr : FiberCost G m L C)
    (hL : 2 * (#(neigh G v)+1)^(2*m) ≤ 2^L) :
    (∑ _S ∈ family G, m) ≤
      ∑ S ∈ family G, (#(S ∩ neigh G v) +
        if v ∈ S then m * (C + 1) else 0) := by
  let p (S : Finset V) := v ∈ S
  let P := (family G).filter p
  let A := (family G).filter (fun S => ¬p S)
  have ae : absent G v = A := by ext; simp [A,p,absent,family]
  have hfib := sum_le_sum (s := (univ : Finset (Finset V)))
    (fun W _ => fiber_inequality hr hL W)
  unfold atOutside at hfib
  rw [sum_fiberwise, sum_fiberwise,ae] at hfib
  let B := A.filter fun S => Free G (insert v S)
  have hp : #B ≤ #P := by
    apply card_le_card_of_injOn (insert v)
    · intro S h
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩,
        mem_insert_self _ _⟩
    · intro S h T k he
      have hs : v ∉ S := (mem_filter.mp (mem_filter.mp h).1).2
      have ht : v ∉ T := (mem_filter.mp (mem_filter.mp k).1).2
      simpa [hs,ht] using congrArg (fun U => erase U v) he
  have haux : (∑ S ∈ A, #(S ∩ neigh G v)) ≤
      ∑ S ∈ family G, #(S ∩ neigh G v) := sum_le_sum_of_subset (filter_subset _ _)
  rw [sum_const,smul_eq_mul,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul] at hfib ⊢
  have hc : #P + #A = #(family G) := card_filter_add_card_filter_not p
  have hb : #A * m ≤ (∑ S ∈ family G, #(S ∩ neigh G v)) + #P * (m * C) :=
    hfib.trans (Nat.add_le_add haux (Nat.mul_le_mul_right _ hp))
  change #(family G) * m ≤ _ + #P * _
  rw [← hc, Nat.add_mul]
  exact (Nat.add_le_add_left hb (#P*m)).trans (le_of_eq (by ring))

/-- A finite uniform estimate with separate degree and size caps. -/
theorem degree_count {m L D s C : ℕ} (hr : FiberCost G m L C)
    (hL : 2 * (D+1)^(2*m) ≤ 2^L) (hd : ∀ v, #(neigh G v) ≤ D)
    (hcap : ∀ S, Free G S → #S ≤ s) :
    Fintype.card V * m ≤ s * (D + m * (C + 1)) := by
  have hloc (v : V) : (∑ _S ∈ family G, m) ≤
      ∑ S ∈ family G, (#(S ∩ neigh G v) +
        if v ∈ S then m * (C + 1) else 0) :=
    local_inequality hr ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.add_le_add_right (hd v) _) _)).trans hL)
  have ht := sum_le_sum (s := univ) (fun v _ => hloc v)
  rw [sum_comm,sum_comm (s := univ) (t := family G)] at ht
  have hpoint (S : Finset V) (hs : S ∈ family G) :
      (∑ v : V, (#(S ∩ neigh G v) + if v ∈ S then m * (C + 1) else 0)) ≤
        s * (D + m * (C + 1)) := by
    have hsum : ∑ v : V, #(S ∩ neigh G v) = ∑ x ∈ S, #(neigh G x) := by
      have h (v : V) : S ∩ neigh G v = contacts G S v := by ext; simp
      simp_rw [h]
      exact sum_contacts G univ S
    rw [sum_add_distrib, hsum, ← sum_filter, sum_const, smul_eq_mul,
      show univ.filter (fun v => v ∈ S) = S from by ext; simp]
    have hl := sum_le_card_nsmul S (fun x => #(neigh G x)) D (fun v _ => hd v)
    rw [smul_eq_mul] at hl
    exact (Nat.add_le_add_right hl _).trans (by
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_right _ (hcap S (mem_filter.mp hs).2))
  have hf : 0 < #(family G) := by
    apply card_pos.mpr
    refine ⟨∅,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    intro C _ hn hs
    obtain ⟨x,hx⟩ := hn.nonempty
    exact notMem_empty x (hs hx)
  have hm := ht.trans (sum_le_card_nsmul _ _ _ hpoint)
  simp only [sum_const, smul_eq_mul, card_univ] at hm
  exact Nat.le_of_mul_le_mul_left hm hf

theorem degree_estimate {m L D s : ℕ}
    (hL : 2 * (D+1)^(2*m) ≤ 2^L) (hd : ∀ v, #(neigh G v) ≤ D)
    (hcap : ∀ S, Free G S → #S ≤ s) :
    Fintype.card V * m ≤ s * (D + m * (cost m L + 1)) :=
  degree_count (C := cost m L) (fun _ _ h => low_by_good (2*m) h) hL hd hcap

/-- A choice of the class-size threshold in one range of degrees. -/
def threshold (m : ℕ) := 32 * (m+1)^2 * (2*m) + 1

theorem threshold_le {m : ℕ} (hm : 0 < m) : threshold m ≤ 2^(10*m) := by
  calc
    threshold m ≤ 2^7 * (m+1)^3 := by unfold threshold; nlinarith [Nat.zero_le (m^3)]
    _ ≤ 2^7 * (2^m)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self _)
    _ = 2^(7+m*3) := by rw [pow_add,pow_mul]
    _ ≤ 2^(10*m) := Nat.pow_le_pow_right (by decide) (by omega)

theorem cost_le {m : ℕ} (hm : 0 < m) :
    m * (cost m (threshold m) + 1) ≤ 2^(32*m^2) := by
  have hb : 2^(2*m) * threshold m + 1 ≤ 2^(13*m) := by
    have h : 0 < 2^(2*m) * 2^(10*m) := by positivity
    calc
      _ ≤ 2^(2*m) * 2^(10*m) + 1 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ (threshold_le hm)) _
      _ ≤ 2^(2*m) * 2^(10*m) * 2 := by omega
      _ = 2^(2*m+10*m+1) := by rw [pow_succ,pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have hc : cost m (threshold m) ≤ 2^(26*m^2) := by
    unfold cost
    apply (Nat.pow_le_pow_left hb _).trans
    rw [← pow_mul,show 13*m*(2*m) = 26*m^2 by ring]
  calc
    _ ≤ 2^m * (2^(26*m^2) * 2) := by
      have : 0 < 2^(26*m^2) := by positivity
      exact Nat.mul_le_mul (Nat.lt_two_pow_self.le) (by omega)
    _ = 2^(m+(26*m^2+1)) := by rw [pow_add,pow_succ 2 (26*m^2)]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by nlinarith)

/-- Logarithmic gain with an integer degree parameter. -/
theorem logarithmic_band {m D s : ℕ} (hm : 0 < m)
    (hlo : 2^(32*m^2) ≤ D) (hhi : D < 2^(32*(m+1)^2))
    (hd : ∀ v, #(neigh G v) ≤ D) (hcap : ∀ S, Free G S → #S ≤ s) :
    Fintype.card V * m ≤ 2 * s * D := by
  have hL : 2 * (D + 1)^(2*m) ≤ 2^(threshold m) := by
    unfold threshold
    rw [pow_succ 2 (32*(m+1)^2 * (2*m)), Nat.mul_comm (2^_) 2,
      pow_mul 2 (32*(m+1)^2) (2*m)]
    exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (Nat.succ_le_of_lt hhi) (2*m))
  exact (degree_estimate hL hd hcap).trans
    ((Nat.mul_le_mul_left s (Nat.add_le_add_left ((cost_le hm).trans hlo) D)).trans
      (le_of_eq (by ring)))

/-- The bound holds throughout the upper tail, with no condition on
the clique number. -/
theorem logarithmic_degree {m D s : ℕ} (hm : 0 < m)
    (hlo : 2^(32*m^2) ≤ D)
    (hd : ∀ v, #(neigh G v) ≤ D) (hcap : ∀ S, Free G S → #S ≤ s) :
    Fintype.card V * m ≤ 2 * s * D := by
  let P (i : ℕ) := 2^(32*i^2) ≤ D
  have hlt (i : ℕ) (h : P i) : i < D := by
    have hi : i ≤ 32*i^2 := by nlinarith
    exact Nat.lt_of_lt_of_le (Nat.lt_two_pow_self) ((Nat.pow_le_pow_right (by decide) hi).trans h)
  have hmD : m ≤ D := (hlt m hlo).le
  let k := Nat.findGreatest P D
  have hk : P k := Nat.findGreatest_spec hmD hlo
  have hmk : m ≤ k := le_of_not_gt fun h => Nat.findGreatest_is_greatest h hmD hlo
  have hnext : D < 2^(32*(k+1)^2) := by
    apply lt_of_not_ge
    exact Nat.findGreatest_is_greatest (P := P) (show k < k+1 by omega) (hlt k hk)
  exact (Nat.mul_le_mul_left _ hmk).trans (logarithmic_band (hm.trans_le hmk) hk hnext hd hcap)

end Trace
end CliqueAvoiding

namespace CliqueAvoiding
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset V}

theorem Free.transversal_bound (hs : Free G S) :
    G.cliqueTransversalNumber ≤ Fintype.card V - #S := by
  classical
  refine Nat.sInf_le ⟨Sᶜ,?_,S.card_compl⟩
  intro U hu
  obtain ⟨hc, hn⟩ := (SimpleGraph.big_iff_nontrivial U).mp hu
  obtain ⟨x,hx,hxs⟩ := Set.not_subset.mp (hs _ hc hn)
  exact ⟨x,hx,mem_compl.mpr hxs⟩

end CliqueAvoiding

namespace CliqueAvoiding

open Finset

/-- If the deficit is s, both the largest free set and the maximum degree are
bounded by s. Starting the degree estimate at an artificial value D ≥ s
avoids using any preliminary Ramsey or transversal estimate. -/
theorem uniform_multiple {n q : ℕ} (G : SimpleGraph (Fin n))
    (hq : 0 < q) (hn : 2^(256*q^4) ≤ n) :
    q^2 * n ≤ (n - G.cliqueTransversalNumber)^2 := by
  classical
  let s := n - G.cliqueTransversalNumber
  let m := 2*q^2
  let B := 2^(32*m^2)
  let D := max B s
  have hcap (S : Finset (Fin n)) (hf : Free G S) : #S ≤ s := by
    have ht := hf.transversal_bound
    have hs := S.card_le_univ
    rw [Fintype.card_fin] at ht hs
    dsimp [s]
    omega
  have hd (v : Fin n) : #(Trace.neigh G v) ≤ D := by
    refine (hcap _ ?_).trans (le_max_right B s)
    exact fun _ hc _ hs => not_all_adj hc v fun _ h => Trace.mem_neigh.mp (hs h)
  have h := Trace.logarithmic_degree (m := m) (by unfold m; positivity)
    (le_max_left B s) hd hcap
  rw [Fintype.card_fin] at h
  have hb : B^2 ≤ n := by
    dsimp [B,m]
    rw [← pow_mul,show 32*(2*q^2)^2*2 = 256*q^4 by ring]
    exact hn
  have hq' : 1 ≤ q^2 := Nat.one_le_pow _ q hq
  have hs : B ≤ s := by
    by_contra! hsmall
    rw [max_eq_left hsmall.le] at h
    have ht := Nat.mul_lt_mul_of_pos_right hsmall (show 0 < B by unfold B; positivity)
    unfold m at h
    nlinarith [Nat.mul_le_mul_left n hq']
  rw [max_eq_right hs] at h
  unfold m at h
  change q^2 * n ≤ s^2
  nlinarith

end CliqueAvoiding

namespace Erdos610

open Filter Real

/-- The largest admissible integer multiple found within a finite range. -/
def multiple (n : ℕ) : ℕ :=
  Nat.findGreatest (fun q => 2^(256*q^4) ≤ n) n

theorem multiple_ge {q n : ℕ} (hqn : q ≤ n) (h : 2^(256*q^4) ≤ n) :
    q ≤ multiple n :=
  Nat.le_findGreatest hqn h

theorem multiple_tendsto :
    Tendsto (fun n => (multiple n : ℝ)) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  obtain ⟨q,hq⟩ := exists_nat_gt b
  filter_upwards [eventually_ge_atTop q, eventually_ge_atTop (2^(256*q^4))] with n hn hn'
  exact hq.le.trans (Nat.cast_le.mpr (multiple_ge hn hn'))

/-- Squaring the deficit gives an equivalent bound when the transversal
number is at most the order. -/
theorem real_bound {n a q : ℕ} (ha : a ≤ n)
    (h : q^2 * n ≤ (n-a)^2) : (a : ℝ) ≤ n - (q : ℝ) * √n := by
  rw [le_sub_comm, ← Nat.cast_sub ha]
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  exact_mod_cast h

/-- The uniform real-valued form of the first inequality of Erdős 610. -/
theorem erdos_610.parts.i :
    ∃ ω : ℕ → ℝ, Tendsto ω atTop atTop ∧ ∀ᶠ n : ℕ in atTop,
      ∀ G : SimpleGraph (Fin n), (G.cliqueTransversalNumber : ℝ) ≤ n - ω n * √n := by
  refine ⟨fun n => (multiple n : ℝ), multiple_tendsto, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_ge_atTop (2^(256*1^4) : ℕ)]
    with n hn hn'
  intro G
  have hq : 0 < multiple n := multiple_ge hn hn'
  have ht : 2^(256*(multiple n)^4) ≤ n :=
    Nat.findGreatest_spec (P := fun q => 2^(256*q^4) ≤ n) hn hn'
  have h := CliqueAvoiding.uniform_multiple G hq ht
  have hp : 0 < (n - G.cliqueTransversalNumber)^2 :=
    lt_of_lt_of_le (by positivity) h
  apply real_bound _ h
  by_contra! hc
  rw [Nat.sub_eq_zero_of_le hc.le] at hp
  simp at hp

end Erdos610

namespace Erdos610
open Filter Real

/-- The same inequality, with the transversal number defined via sets. -/
theorem uniform_set :
    ∃ ω : ℕ → ℝ, Tendsto ω atTop atTop ∧ ∀ᶠ n : ℕ in atTop,
      ∀ G : SimpleGraph (Fin n), (G.cliqueTransversalNum : ℝ) ≤ n - ω n * √n := by
  simpa only [SimpleGraph.num_eq_number] using erdos_610.parts.i

/-- A positive, nondecreasing multiplier, with a strict bound for every
positive order. This also covers the strict form of the question. -/
theorem strict_all :
    ∃ ω : ℕ → ℝ, (∀ n, 0 < ω n) ∧ Monotone ω ∧ Tendsto ω atTop atTop ∧
      ∀ n : ℕ, 0 < n → ∀ G : SimpleGraph (Fin n),
        (G.cliqueTransversalNumber : ℝ) < n - ω n * √n := by
  let B : ℕ := 2^(256*1^4)
  have hB : 1 ≤ B := Nat.one_le_pow _ _ (by decide)
  have hBr : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hmin (n : ℕ) (hn : B ≤ n) : (1 : ℝ) ≤ multiple n :=
    by exact_mod_cast (multiple_ge (q := 1) (hB.trans hn) hn)
  let ω : ℕ → ℝ := fun n => if B ≤ n then (multiple n : ℝ) / 2 else 1 / ((B : ℝ) + 1)
  refine ⟨ω,?_,?_,?_,?_⟩
  · intro n
    unfold ω
    split
    · next h => linarith [hmin n h]
    · positivity
  · intro m n hmn
    unfold ω
    by_cases hm : B ≤ m
    · rw [ite_eq_left hm, ite_eq_left (hm.trans hmn)]
      have h : multiple m ≤ multiple n :=
        Nat.findGreatest_mono (fun _ h => h.trans hmn) hmn
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num)
    rw [ite_eq_right hm]
    split
    · next h =>
        exact (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2)
          (by linarith : 2 ≤ (B : ℝ) + 1)).trans (by linarith [hmin n h])
    · exact le_rfl
  · apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop B, tendsto_atTop.mp multiple_tendsto (2*b)]
      with n hn hq
    dsimp [ω]
    rw [ite_eq_left hn]
    linarith
  · intro n hn G
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    unfold ω
    by_cases hN : B ≤ n
    · rw [ite_eq_left hN]
      have hq : 0 < multiple n := multiple_ge hn hN
      have ht : 2^(256*(multiple n)^4) ≤ n :=
        Nat.findGreatest_spec (P := fun q => 2^(256*q^4) ≤ n) hn hN
      have h := CliqueAvoiding.uniform_multiple G hq ht
      have hp : 0 < (n - G.cliqueTransversalNumber)^2 :=
        lt_of_lt_of_le (by positivity) h
      have hle : G.cliqueTransversalNumber ≤ n := by
        by_contra! hc
        simp [Nat.sub_eq_zero_of_le hc.le] at hp
      refine lt_of_le_of_lt (real_bound hle h) (sub_lt_sub_left ?_ _)
      exact mul_lt_mul_of_pos_right (by linarith [hmin n hN]) (sqrt_pos.mpr hn')
    rw [ite_eq_right hN]
    let v : Fin n := ⟨0,hn⟩
    have hf : CliqueAvoiding.Free G {v} := by
      intro C _ hc hs
      obtain ⟨x,hx,hxv⟩ := hc.exists_ne v
      exact hxv (Finset.mem_singleton.mp (hs hx))
    have hu := hf.transversal_bound
    rw [Fintype.card_fin,Finset.card_singleton] at hu
    refine lt_of_le_of_lt (Nat.cast_le (α := ℝ) |>.mpr hu) ?_
    rw [Nat.cast_sub hn, Nat.cast_one]
    apply sub_lt_sub_left
    have hs : √(n:ℝ) ≤ n := by
      apply sqrt_le_iff.mpr
      have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      exact ⟨hn'.le,by nlinarith⟩
    have hlt : (n : ℝ) < B := by exact_mod_cast (lt_of_not_ge hN)
    rw [one_div, inv_mul_lt_iff₀ (by positivity), mul_one]
    linarith

end Erdos610
