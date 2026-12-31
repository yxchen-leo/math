module

public import Math.Library.Analysis.HeatDiagonal
public import Math.Support.Topology.K3FlowObstruction.HeatApplication

@[expose] public section

/-!
# Local geometric hypotheses for the obstruction to flow approximation

Both the product realization and the construction of analytic data on an
arbitrary positive definite even four-manifold remain assumptions. In the
new analytic input we require local transport and mass bounds, weak column
identities, spectral data and three coefficient identifications in place
of the previous approximate-kernel conditions.

Chen Yanxi (@yxchen-leo) and OpenAI Codex (gpt-6.3-astra).
-/

open Set Filter Topology Module MeasureTheory
open scoped Manifold ContDiff
noncomputable section
namespace RelativeSphere
namespace Energy
namespace Charts
attribute [local instance] holder63 six_ge three_ge dual3_ge conjugate3 holder632 holder62 holder33
open PhaseObstruction PhaseObstruction.SmoothSection PhaseObstruction.Cubical PhaseObstruction.Cubical.Definite
universe u
variable {Y : Type u} [TopologicalSpace Y]

def ChartHeatInput : Prop :=
  ∀ (F : Type u) [TopologicalSpace F] [T2Space F] [CompactSpace F]
    [SecondCountableTopology F] [SimplyConnectedSpace F]
    [ChartedSpace (Coord 4) F] [IsManifold (𝓡 4) ∞ F]
    [Nontrivial (H2 F)] (c : Cubical.Cycle F), Basic (intersect c) → (∀ x, Even (intersect c x x)) →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsFiniteMeasure μ)
      (V W : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V)
      (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W)
      (G : V →L[ℝ] Fields μ) (B : W ≃L[ℝ] Curv μ)
      (i : V →L[ℝ] Six μ) (j : W →L[ℝ] Six μ) (s : Lp ℝ 3 μ)
      (S : Submodule ℝ V) (T : Set W) (A : Cover μ) (R : Ω → Block)
      (H : V → Ω → Hess) (d : W → Ω → DJ),
      Jets G B i j s S T A.Regular R H d ∧
      TraceBalance.LocalHodge (intersect c) μ (diracMap G)

theorem ChartHeatInput.promote (g : ChartHeatInput.{u}) : HeatInput.{u} := by
  intro F t k d i s reg h ne c z ev
  obtain ⟨Ω,meas,μ,vol,V,W,tV,lV,tW,lW,G,B,i,j,s',S,T,A,R,H,d',jets,C⟩ := g F c z ev
  exact ⟨Ω,meas,μ,vol,V,W,tV,lV,tW,lW,G,B,i,j,s',S,T,A,R,H,d',jets,C.promote⟩

theorem local_heat_refutation (realize : ProductRealization.{u} rootForm)
    (g : ChartHeatInput.{u}) :
    ¬ (∀ (n : ℕ) (M : Type u) [MetricSpace M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (Φ : Flow ℝ M) (ε : ℝ), 0 < ε →
    ∃ Ψ : Flow ℝ M,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) 1
        (fun p : ℝ × M => Ψ p.1 p.2) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : M, dist (Φ t x) (Ψ t x) < ε) :=
  heat_refutation realize g.promote

end Charts
end Energy
end RelativeSphere
end
