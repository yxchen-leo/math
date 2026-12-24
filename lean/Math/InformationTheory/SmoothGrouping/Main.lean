module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.InformationTheory.SmoothGrouping.Development
public import Math.InformationTheory.SmoothGrouping.Singleton
public import Math.InformationTheory.SmoothGrouping.CapRates

@[expose] public section
open EntropyGrouping Finset Filter Topology

namespace SmoothGroupingClaim

theorem optimum (B : ℕ) (ρ ε : ℝ) (hB : 0 < B) (hr : 0 < ρ) (he : 0 ≤ ε) (he1 : ε < 1) :
    IsLeast {c : ℝ | EntropyWorks B ρ ε c} (constantOf (1+ρ) (factor B (1+ρ))) := by
  exact entropy_least hB hr he he1

theorem criterion86 (B : ℕ) (ρ ε : ℝ) (hB : 0 < B) (hr : 0 < ρ) (he : 0 ≤ ε) (he1 : ε < 1) :
    Equation86 B ρ ε ↔ 1 ≤ (B:ℝ)^(-(ρ/(1+ρ))) + (2:ℝ)^(-(ρ/(1+ρ))) := by
  exact equation_86_iff hB hr he he1

theorem nonattainment (B n : ℕ) (ρ ε : ℝ) (hB : 0 < B) (hr : 0 < ρ)
    (he : 0 ≤ ε) (he1 : ε < 1) (hn : 0 < n) (p : Cell n B → ℝ)
    (hp : ∀ x, 0 ≤ p x) (ho : Antitone p) (hm : ∑ x, p x = 1) :
    (2:ℝ)^(ρ * smoothedEntropy (1/(1+ρ)) ε (rows p)) <
      1-ε + constantOf (1+ρ) (factor B (1+ρ)) *
          (2:ℝ)^(ρ * smoothedEntropy (1/(1+ρ)) ε p) := by
  exact entropy_strict hB hr he he1 hn hp ho hm

theorem thresholdOne (B : ℕ) (ε : ℝ) (hB : 0 < B) (he : 0 ≤ ε) (he1 : ε < 1) :
    Equation86 B 1 ε ↔ B ≤ 11 := by
  exact threshold_one hB he he1

theorem fourLetters :
    (∀ i, 0 < P i) ∧ (∑ i, P i) = 1 ∧ Antitone P ∧
    Z 0 = 531443 / 531444 ∧ Z 1 = 1 / 531444 ∧
    1 - (0:ℝ) + 2 ^ (5:ℕ) * (2:ℝ) ^ (5 * renyi (1/(1+5)) P - 5 * Real.logb 2 3)
      < (2:ℝ) ^ (5 * renyi (1/(1+5)) Z) := by
  exact ⟨law.1, law.2.1, law.2.2.1, law.2.2.2.1, law.2.2.2.2, violates_86⟩

theorem extremizing (B : ℕ) (d : ℝ) (hB : 0 < B) (hd : 1 < d)
    (N : ℕ → ℕ) (q : ℕ → ℕ → Fin B → ℝ)
    (hq : ∀ i, Ordered (N i+2) (q i))
    (hs : ∀ i, 0 < ∑ j ∈ range (N i+2), ∑ l, q i j l) :
    Tendsto (fun i => retainedRatio d (N i+2) (q i)) atTop (𝓝 (constantOf d (factor B d))) ↔
    Tendsto (fun i => normalize d (N i+2) (q i) 0 ⟨0,hB⟩) atTop (𝓝 (bestFirst d (factor B d))) ∧
    Tendsto (fun i => second hB (normalize d (N i+2) (q i))) atTop (𝓝 0) := by
  exact retained_extremizing_iff hB hd N q hq hs

theorem finiteTail (B n : ℕ) (d : ℝ) (hB : 0 < B) (hd : 1 < d)
    (u : ℕ → Fin B → ℝ) (hu : Ordered (n+1) u)
    (hm : (∑ i ∈ range (n+1), ∑ j, u i j) = 1)
    (m : ℝ) (hmin : ∃ j, u 0 j = m) :
    factor B d * ((∑ j, u 0 j) - blockNorm d (u 0)) - endGain B d * m ≤
      factor B d + (1-factor B d) * blockNorm d (u 0) -
        ∑ i ∈ range (n+1), blockNorm d (u i) := by
  exact finite_tail hB hd hu hm hmin

theorem exampleFit (m N : ℕ) (hm : 0 < m) (hN : m+1 < N) :
    (1/4 : ℝ) / (N - (m + 1 : ℝ)) ≤ 3 / ((m:ℝ) * (m+4)) ↔
      (m+8)^2 ≤ 12*N + 52 := by
  exact fits_example hm hN

theorem conditional (B : ℕ) (ρ ε : ℝ) (hB : 0 < B) (hr : 0 < ρ)
    (he : 0 ≤ ε) (he1 : ε < 1) :
    IsLeast {c : ℝ | JointWorks B (1+ρ) (1-ε) c} (constantOf (1+ρ) (factor B (1+ρ))) := by
  exact joint_least hB (lt_add_of_pos_right _ hr) (sub_pos.mpr he1) (sub_le_self _ he)

end SmoothGroupingClaim
