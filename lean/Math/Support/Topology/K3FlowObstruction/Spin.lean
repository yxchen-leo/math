module

public import Math.Support.Topology.K3FlowObstruction.Definite
public import Math.Library.Analysis.FrameDivergence

@[expose] public section

/-!
# Index and phase motion on a circle product

The chart and operator data are hypotheses. The conclusion negates the
exact approximation statement in MO 239470 under these hypotheses and
the smoothability of a particular topological product.
-/

open Set Filter Topology Module MeasureTheory
noncomputable section
namespace RelativeSphere
namespace Energy

/-! ## An implication for the original flow problem -/

section
attribute [local instance] holder63 six_ge three_ge dual3_ge conjugate3 holder632 holder62 holder33
open PhaseObstruction PhaseObstruction.Cubical PhaseObstruction.Cubical.Definite
open scoped Manifold ContDiff
universe u
variable {Y : Type u} [TopologicalSpace Y]

/-- External geometric construction, in orientation opposite to the
positive form. This includes an index identity over the reals. -/
def SpinInput : Prop :=
  ∀ (F : Type u) [TopologicalSpace F] [T2Space F] [CompactSpace F]
    [SecondCountableTopology F] [SimplyConnectedSpace F]
    [ChartedSpace (Coord 4) F] [IsManifold (𝓡 4) 1 F]
    (c : Cubical.Cycle F), Basic (intersect c) → (∀ x, Even (intersect c x x)) →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsFiniteMeasure μ)
      (V W : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V)
      (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W)
      (G : V →L[ℝ] Fields μ) (B : W ≃L[ℝ] Curv μ)
      (i : V →L[ℝ] Six μ) (j : W →L[ℝ] Six μ) (s : Lp ℝ 3 μ)
      (S : Submodule ℝ V) (T : Set W), Core G B i j s S T ∧
      4 * finrank ℝ (diracMap G).ker =
        4 * finrank ℝ (Three μ ⧸ (diracMap G).range) + finrank ℤ (H2 F)

theorem SpinInput.vanishing (g : SpinInput.{u}) :
    ∀ (F : Type u) [TopologicalSpace F] [T2Space F] [CompactSpace F]
    [SecondCountableTopology F] [SimplyConnectedSpace F]
    [ChartedSpace (Coord 4) F] [IsManifold (𝓡 4) 1 F]
    (c : Cubical.Cycle F), Basic (intersect c) → (∀ x, Even (intersect c x x)) →
    finrank ℤ (H2 F) = 0 := by
  intro F t k h b a m n c p e
  obtain ⟨Ω,meas,μ,vol,V,W,tV,lV,tW,lW,G,B,i,j,s,S,T,core,ind⟩ := g F c p e
  have d := core.index
  omega

theorem no_return_by_spin [SimplyConnectedSpace Y] (g : SpinInput.{u})
    (c : Cubical.Cycle Y) (m : H2 Y ≃ₗ[ℤ] Root × Root)
    (mark : ∀ a b, intersect c a b = sumForm rootForm (m a) (m b))
    (r : C(Y,Y)) : NoCOneReturn 4 r := by
  intro F t k d i s reg h
  obtain ⟨e,_⟩ := of_related (r := r) (s := (s : C(F,F))) h
  let _ : SimplyConnectedSpace F := e.symm.simplyConnectedSpace
  obtain ⟨chart,man,_⟩ := reg
  let a := (pullEquiv e).trans m
  have b (u v : H2 F) : intersect (c.push e.toFun) u v = sumForm rootForm (a u) (a v) := by
    rw [intersect_push]
    exact mark _ _
  have ev (x : H2 F) : Even (intersect (c.push e.toFun) x x) := by
    rw [b]
    exact (show Even (rootForm (a x).1 (a x).1) from ⟨_,rfl⟩).add
      (show Even (rootForm (a x).2 (a x).2) from ⟨_,rfl⟩)
  have z := g.vanishing F _ (basic_pull (basic even_positive) a b) ev
  rw [a.finrank_eq,Module.finrank_prod] at z
  simp [Root] at z

theorem spin_refutation (realize : ProductRealization.{u} rootForm) (g : SpinInput.{u}) :
    ¬ (∀ (n : ℕ) (M : Type u) [MetricSpace M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (Φ : Flow ℝ M) (ε : ℝ), 0 < ε →
    ∃ Ψ : Flow ℝ M,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) 1
        (fun p : ℝ × M => Ψ p.1 p.2) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : M, dist (Φ t x) (Ψ t x) < ε) := by
  obtain ⟨X,t,k,g₀,i,s,c,m,b,atlas,man⟩ := realize
  let _ : Fact (0 < (200:ℝ)) := period_pos
  let _ := @TopologicalSpace.metrizableSpaceMetric (X × Circle200) _
    (TopologicalSpace.metrizableSpace_of_t3_secondCountable _)
  apply Definite.refutation (d := 4) (rotation X)
  intro Y tY hY cY iY f hf h
  have o := no_return_by_spin g c m b (ContinuousMap.id X)
  exact o Y f hf (h.conjugate sectionEquiv section_id)

end

namespace Charts

/-! ## Application to the spinor estimate -/

section
attribute [local instance] holder63 six_ge three_ge dual3_ge conjugate3 holder632 holder62 holder33
open PhaseObstruction PhaseObstruction.Cubical PhaseObstruction.Cubical.Definite
open scoped Manifold ContDiff
universe u

/-- A sufficient input with local differential identities only. The
construction on arbitrary four-manifolds and the index formula are external. -/
def ChartInput : Prop :=
  ∀ (F : Type u) [TopologicalSpace F] [T2Space F] [CompactSpace F]
    [SecondCountableTopology F] [SimplyConnectedSpace F]
    [ChartedSpace (Coord 4) F] [IsManifold (𝓡 4) 1 F]
    (c : Cubical.Cycle F), Basic (intersect c) → (∀ x, Even (intersect c x x)) →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsFiniteMeasure μ)
      (V W : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V)
      (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W)
      (G : V →L[ℝ] Fields μ) (B : W ≃L[ℝ] Curv μ)
      (i : V →L[ℝ] Six μ) (j : W →L[ℝ] Six μ) (s : Lp ℝ 3 μ)
      (S : Submodule ℝ V) (T : Set W) (A : Cover μ) (R : Ω → Block)
      (H : V → Ω → Hess) (d : W → Ω → DJ),
      Jets G B i j s S T A.Regular R H d ∧
      4 * finrank ℝ (diracMap G).ker =
        4 * finrank ℝ (Three μ ⧸ (diracMap G).range) + finrank ℤ (H2 F)

theorem ChartInput.spin (a : ChartInput.{u}) : SpinInput.{u} := by
  intro F t k h b m o p c pos ev
  obtain ⟨Ω,meas,μ,vol,V,W,tV,lV,tW,lW,G,B,i,j,s,S,T,A,R,H,d,jets,ind⟩ := a F c pos ev
  exact ⟨Ω,meas,μ,vol,V,W,tV,lV,tW,lW,G,B,i,j,s,S,T,jets.core A.stokes,ind⟩

theorem chart_refutation (realize : ProductRealization.{u} rootForm) (a : ChartInput.{u}) :
    ¬ (∀ (n : ℕ) (M : Type u) [MetricSpace M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (Φ : Flow ℝ M) (ε : ℝ), 0 < ε →
    ∃ Ψ : Flow ℝ M,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) 1
        (fun p : ℝ × M => Ψ p.1 p.2) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : M, dist (Φ t x) (Ψ t x) < ε) := by
  exact spin_refutation realize a.spin

end

end Charts
end Energy
end RelativeSphere
end
