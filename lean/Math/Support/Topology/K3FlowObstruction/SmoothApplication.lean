module

public import Math.Support.Topology.K3FlowObstruction.SmoothRepresentative
public import Math.Support.Topology.K3FlowObstruction.Spin

@[expose] public section

/-!
# Conditional obstructions for smooth manifolds

The analytic input for the even definite case is now required only on
smooth manifolds. The two other applications to a marked involution use
only smooth diffeomorphisms on smooth manifolds. None of the three claims
a solution without the explicit geometric hypotheses.
Chen Yanxi (@yxchen-leo) and OpenAI Codex (gpt-6.3-astra).
-/

/-! ## Spinors on a manifold with an even definite form -/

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

/-- Analytic inputs only for smooth four-manifolds. -/
def SmoothInput : Prop :=
  ∀ (F : Type u) [TopologicalSpace F] [T2Space F] [CompactSpace F]
    [SecondCountableTopology F] [SimplyConnectedSpace F]
    [ChartedSpace (Coord 4) F] [IsManifold (𝓡 4) ∞ F]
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

theorem SmoothInput.vanishing (g : SmoothInput.{u}) :
    ∀ (F : Type u) [TopologicalSpace F] [T2Space F] [CompactSpace F]
    [SecondCountableTopology F] [SimplyConnectedSpace F]
    [ChartedSpace (Coord 4) F] [IsManifold (𝓡 4) ∞ F]
    (c : Cubical.Cycle F), Basic (intersect c) → (∀ x, Even (intersect c x x)) →
    finrank ℤ (H2 F) = 0 := by
  intro F t k h b a m n c p e
  obtain ⟨Ω,meas,μ,vol,V,W,tV,lV,tW,lW,G,B,i,j,s,S,T,A,R,H,d,jets,ind⟩ := g F c p e
  have idx := (jets.core A.stokes).index
  omega

theorem no_smooth_return_by_spin [SimplyConnectedSpace Y] (g : SmoothInput.{u})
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
  have z := g.vanishing F _ (basic_pull (basic even_positive) a b) ev
  rw [a.finrank_eq,Module.finrank_prod] at z
  simp [Root] at z

theorem smooth_spin_refutation (realize : ProductRealization.{u} rootForm) (g : SmoothInput.{u}) :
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
  have o := no_smooth_return_by_spin g c m b (ContinuousMap.id X)
  exact o Y f hf (h.conjugate sectionEquiv section_id)

end Charts
end Energy
end RelativeSphere
end

/-! ## A signed count for a smooth representative -/

open Set Filter Topology
open scoped Manifold ContDiff
noncomputable section
namespace PhaseObstruction
open SmoothSection
namespace Cubical
namespace Gauge
universe u
variable {X : Type u} [TopologicalSpace X]

def SmoothGaugeInput : Prop :=
  ∀ (F : Type u) [TopologicalSpace F] [T2Space F] [CompactSpace F]
    [SecondCountableTopology F] [SimplyConnectedSpace F]
    (s : F ≃ₜ F), SmoothDiffeo 4 s → ∀ (c : Cycle F) (m : Mark F),
      (∀ a b, intersect c a b = lattice (m a) (m b)) →
      (∀ a b, intersect c (pull (s : C(F,F)) a) (pull (s : C(F,F)) b) = intersect c a b) →
        Comparison (s : C(F,F)) c m

theorem no_smooth_return_by_counts [SimplyConnectedSpace X] (g : SmoothGaugeInput.{u})
    (J : Involution X) (mark : Carries ⟨J.flip,J.cont⟩ (@lattice 3) switch) :
    SmoothExclusion 4 J.flip := by
  intro Y tY hY cY iY s reg h
  obtain ⟨e,_⟩ := of_related (r := (⟨J.flip,J.cont⟩ : C(X,X))) (s := (s : C(Y,Y))) h
  let _ : SimplyConnectedSpace Y := e.symm.simplyConnectedSpace
  obtain ⟨c,m,b,t⟩ := mark.transfer (s := (s : C(Y,Y))) h
  apply impossible b t
  apply g Y s reg c m b
  intro a v
  rw [b,b,t,t,lattice_isometry]

theorem smooth_refutation_by_counts (construct : Realization.{u}) (g : SmoothGaugeInput.{u}) :
    ¬ (∀ (n : ℕ) (M : Type u) [MetricSpace M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (Φ : Flow ℝ M) (ε : ℝ), 0 < ε →
    ∃ Ψ : Flow ℝ M,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) 1
        (fun p : ℝ × M => Ψ p.1 p.2) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : M, dist (Φ t x) (Ψ t x) < ε) := by
  obtain ⟨X,T,K,H,B,S,J,mark,A,M⟩ := construct
  let _ : Fact (0 < (200:ℝ)) := period_pos
  let _ := @TopologicalSpace.metrizableSpaceMetric J.Torus _ J.metrizable
  apply refutation_of_smooth (d := 4) J.normalized
  intro Y tY hY cY iY f hf h
  exact no_smooth_return_by_counts g J mark Y f hf (h.conjugate J.sectionHomeomorph J.section_return)

end Gauge
end Cubical
end PhaseObstruction
end

/-! ## A families bound for a smooth representative -/

open Set Filter Topology
open scoped Manifold ContDiff
noncomputable section
namespace PhaseObstruction
open SmoothSection
namespace Cubical
universe u
variable {X : Type u} [TopologicalSpace X]

def SmoothBound : Prop :=
  ∀ (F : Type u) [TopologicalSpace F] [T2Space F] [CompactSpace F]
    [SecondCountableTopology F] [SimplyConnectedSpace F]
    (s : F ≃ₜ F), SmoothDiffeo 4 s → ∀ {p : ℕ} {Q : Lat p → Lat p → ℤ} {τ : Lat p → Lat p},
      Carries (s : C(F,F)) Q τ → OddAction Q τ → 4 ≤ p

theorem smooth_families_refutation (construct : Realization.{u}) (estimate : SmoothBound.{u}) :
    ¬ (∀ (n : ℕ) (M : Type u) [MetricSpace M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (Φ : Flow ℝ M) (ε : ℝ), 0 < ε →
    ∃ Ψ : Flow ℝ M,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) 1
        (fun p : ℝ × M => Ψ p.1 p.2) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : M, dist (Φ t x) (Ψ t x) < ε) := by
  obtain ⟨X,T,K,H,B,S,J,mark,A,M⟩ := construct
  let _ : Fact (0 < (200:ℝ)) := period_pos
  let _ := @TopologicalSpace.metrizableSpaceMetric J.Torus _ J.metrizable
  apply refutation_of_smooth (d := 4) J.normalized
  intro Y tY hY cY iY f hf h
  have rel := h.conjugate J.sectionHomeomorph J.section_return
  obtain ⟨e,_⟩ := of_related (r := (⟨J.flip,J.cont⟩ : C(X,X))) (s := (f : C(Y,Y))) rel
  let _ : SimplyConnectedSpace Y := e.symm.simplyConnectedSpace
  have w := estimate Y f hf (mark.transfer (s := (f : C(Y,Y))) rel) (lattice_odd_action (by decide))
  exact (by decide : ¬4 ≤ (3:ℕ)) w

end Cubical
end PhaseObstruction
end
