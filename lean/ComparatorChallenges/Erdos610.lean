/-
Copyright 2025, 2026 The Formal Conjectures Authors.
Portions adapted from the two source revisions listed below.
This file adapts the definitions for independent statement comparison.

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
The five statements below are obligations for Comparator. The proof module
is Math.Combinatorics.Erdos610.Main and does not import this file.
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

open Filter Real

theorem Erdos610.erdos_610.parts.i :
    ∃ ω : ℕ → ℝ, Tendsto ω atTop atTop ∧ ∀ᶠ n : ℕ in atTop,
      ∀ G : SimpleGraph (Fin n), (G.cliqueTransversalNumber : ℝ) ≤ n - ω n * √n := by
  sorry

theorem Erdos610.strict_all :
    ∃ ω : ℕ → ℝ, (∀ n, 0 < ω n) ∧ Monotone ω ∧ Tendsto ω atTop atTop ∧
      ∀ n : ℕ, 0 < n → ∀ G : SimpleGraph (Fin n),
        (G.cliqueTransversalNumber : ℝ) < n - ω n * √n := by
  sorry

theorem Erdos610.uniform_set :
    ∃ ω : ℕ → ℝ, Tendsto ω atTop atTop ∧ ∀ᶠ n : ℕ in atTop,
      ∀ G : SimpleGraph (Fin n), (G.cliqueTransversalNum : ℝ) ≤ n - ω n * √n := by
  sorry

theorem CliqueAvoiding.uniform_multiple {n q : ℕ} (G : SimpleGraph (Fin n))
    (hq : 0 < q) (hn : 2^(256*q^4) ≤ n) :
    q^2 * n ≤ (n - G.cliqueTransversalNumber)^2 := by
  sorry

theorem SimpleGraph.num_eq_number {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.cliqueTransversalNum = G.cliqueTransversalNumber := by
  sorry
