module

public import Math.Library.Analysis.CappedEnergy
public import Math.Support.Topology.K3FlowObstruction.SmoothApplication

@[expose] public section

/-!
# A critical-exponent criterion for the obstruction to flow approximation

This implication needs a smooth total space with the marked product
topology and the construction of the specified geometric data, including moving normal coordinates, on a
smooth four-manifold. All assumptions are explicit. It does not yet
prove an unconditional counterexample in Lean.

Chen Yanxi (@yxchen-leo) and OpenAI Codex (gpt-6.3-astra).
-/

open Set Filter Topology Module MeasureTheory
open scoped Manifold ContDiff
noncomputable section
namespace RelativeSphere
namespace Energy
namespace Charts
attribute [local instance] Capped.four_ge Capped.ge43 Capped.h442 Capped.h42 Capped.h43
open PhaseObstruction PhaseObstruction.SmoothSection PhaseObstruction.Cubical PhaseObstruction.Cubical.Definite
universe u
variable {Y : Type u} [TopologicalSpace Y]

def CriticalInput : Prop :=
  ∀ (F : Type u) [TopologicalSpace F] [T2Space F] [CompactSpace F]
    [SecondCountableTopology F] [SimplyConnectedSpace F]
    [ChartedSpace (Coord 4) F] [IsManifold (𝓡 4) ∞ F]
    [Nontrivial (H2 F)] (c : Cubical.Cycle F), Basic (intersect c) → (∀ x, Even (intersect c x x)) →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsFiniteMeasure μ)
      (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V) (_ : CompleteSpace V)
      (b : V →L[ℝ] Square μ) (v : V →L[ℝ] Capped.Fourth μ) (p : V →L[ℝ] Capped.Der μ)
      (A : Capped.Pot μ →L[ℝ] Capped.Fourth μ) (s : Lp ℝ 2 μ)
      (S : Set V) (K : Set (Capped.Pot μ)) (C : Cover μ) (R : Ω → Block)
      (H : V → Ω → Hess) (d : Capped.Pot μ → Ω → DJ)
      (e : Square μ ≃L[ℝ] TraceBalance.HilbertFields μ (Fintype.card ChiralHeat.S)),
      Capped.Jets b v p A s S K C R H d ∧
      TraceBalance.DirectHodge (intersect c) μ (Capped.evaluate b e) (Capped.linear p e)

theorem no_smooth_return_by_critical [SimplyConnectedSpace Y] (g : CriticalInput.{u})
    (c : Cubical.Cycle Y) (m : H2 Y ≃ₗ[ℤ] Root × Root)
    (mark : ∀ a b, intersect c a b = sumForm rootForm (m a) (m b))
    (r : C(Y,Y)) : SmoothExclusion 4 r := by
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
  have : Nontrivial (H2 F) := a.toEquiv.surjective.nontrivial
  have P := basic_pull (basic even_positive) a b
  obtain ⟨Ω,meas,μ,vol,V,tV,lV,cV,base,v,p,A,s',S,K,C,R,H,d',E,jets,q⟩ := g F _ P ev
  exact Capped.exclusion jets q P.1

theorem critical_refutation (realize : ProductRealization.{u} rootForm) (g : CriticalInput.{u}) :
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
  apply refutation_of_smooth (d := 4) (rotation X)
  intro Y tY hY cY iY f hf h
  have o := no_smooth_return_by_critical g c m b (ContinuousMap.id X)
  exact o Y f hf (h.conjugate sectionEquiv section_id)

end Charts
end Energy
end RelativeSphere
end
