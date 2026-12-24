module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.InformationTheory.SmoothGrouping.GroupingArrays

@[expose] public section
noncomputable section
open Finset Filter Topology
namespace EntropyGrouping

variable {B n : ℕ} {d : ℝ}

/-- The retained subprobability array can be used without taking logarithms. -/
def rootMass (d : ℝ) (n : ℕ) (q : ℕ → Fin B → ℝ) : ℝ :=
  ∑ i ∈ range n, ∑ j, q i j ^ (1/d)

def normalize (d : ℝ) (n : ℕ) (q : ℕ → Fin B → ℝ) (i : ℕ) (j : Fin B) : ℝ :=
  q i j ^ (1/d) / rootMass d n q

def retainedRatio (d : ℝ) (n : ℕ) (q : ℕ → Fin B → ℝ) : ℝ :=
  ((∑ i ∈ range n, (∑ j, q i j) ^ (1/d))^d - ∑ i ∈ range n, ∑ j, q i j) /
    rootMass d n q ^ d

theorem rootMass_pos (d : ℝ) {q : ℕ → Fin B → ℝ} (hq : ∀ i j, 0 ≤ q i j)
    (hs : 0 < ∑ i ∈ range n, ∑ j, q i j) : 0 < rootMass d n q := by
  obtain ⟨i,hi,h⟩ : ∃ i ∈ range n, 0 < ∑ j, q i j := by
    by_contra! h
    exact hs.not_ge (sum_nonpos h)
  obtain ⟨j,hj⟩ : ∃ j, 0 < q i j := by
    by_contra! h'
    exact h.not_ge (sum_nonpos fun x _ => h' x)
  have hr (k l) : 0 ≤ q k l ^ (1/d) := Real.rpow_nonneg (hq k l) _
  have h₁ : 0 < ∑ l, q i l ^ (1/d) := (Real.rpow_pos_of_pos hj _).trans_le
    (single_le_sum (f := fun l => q i l ^ (1/d)) (fun _ _ => hr _ _) (mem_univ j))
  exact h₁.trans_le (single_le_sum (f := fun k => ∑ l, q k l ^ (1/d))
    (fun _ _ => sum_nonneg fun _ _ => hr _ _) hi)

theorem normalized_order (hd : 1 < d) {q : ℕ → Fin B → ℝ} (hq : Ordered n q)
    (hs : 0 < ∑ i ∈ range n, ∑ j, q i j) :
    Ordered n (normalize d n q) ∧ (∑ i ∈ range n, ∑ j, normalize d n q i j) = 1 := by
  have hL := rootMass_pos d hq.1 hs
  have hd0 : 0 < d := by linarith
  have hp : 0 ≤ 1/d := by positivity
  refine ⟨⟨fun i j => div_nonneg (Real.rpow_nonneg (hq.1 i j) _) hL.le,?_,?_⟩,?_⟩
  · intro i j l h
    exact div_le_div_of_nonneg_right
      (Real.rpow_le_rpow (hq.1 i l) (hq.2.1 i h) hp) hL.le
  · intro i hi j l
    exact div_le_div_of_nonneg_right
      (Real.rpow_le_rpow (hq.1 _ _) (hq.2.2 i hi j l) hp) hL.le
  · simp only [normalize, ← Finset.sum_div]
    exact div_self hL.ne'

/-- Equation (2.2) for every ordered or unordered nonnegative retained array. -/
theorem ratio_eq (hd : 1 < d) {q : ℕ → Fin B → ℝ} (hq : ∀ i j, 0 ≤ q i j)
    (hs : 0 < ∑ i ∈ range n, ∑ j, q i j) :
    retainedRatio d n q =
      (∑ i ∈ range n, blockNorm d (normalize d n q i))^d -
      (∑ i ∈ range n, ∑ j, normalize d n q i j ^ d) := by
  have hL := rootMass_pos d hq hs
  have hd0 : 0 < d := by linarith
  have hw (i) : ∑ j, normalize d n q i j ^ d = (∑ j, q i j) / rootMass d n q ^ d := by
    rw [sum_div]
    refine sum_congr rfl ?_
    intro j _
    unfold normalize
    rw [Real.div_rpow (Real.rpow_nonneg (hq i j) _) hL.le,
      one_div, Real.rpow_inv_rpow (hq i j) hd0.ne']
  have hb (i) : blockNorm d (normalize d n q i) =
      (∑ j, q i j)^(1/d) / rootMass d n q := by
    unfold blockNorm
    rw [hw,Real.div_rpow (sum_nonneg fun _ _ => hq _ _)
      (Real.rpow_nonneg hL.le d),one_div,Real.rpow_rpow_inv hL.le hd0.ne']
  simp only [hb,hw,← sum_div]
  unfold retainedRatio
  rw [Real.div_rpow (sum_nonneg fun _ _ =>
    Real.rpow_nonneg (sum_nonneg fun _ _ => hq _ _) _) hL.le,sub_div]

/-- Stability for the exact ratio, allowing a different number of blocks at
every index. Zero padding permits n + 2 blocks even for a one-letter source. -/
theorem retained_extremizing_iff (hB : 0 < B) (hd : 1 < d)
    (N : ℕ → ℕ) (q : ℕ → ℕ → Fin B → ℝ)
    (hq : ∀ i, Ordered (N i+2) (q i))
    (hs : ∀ i, 0 < ∑ j ∈ range (N i+2), ∑ l, q i j l) :
    Tendsto (fun i => retainedRatio d (N i+2) (q i)) atTop (𝓝 (constantOf d (factor B d))) ↔
    Tendsto (fun i => normalize d (N i+2) (q i) 0 ⟨0,hB⟩) atTop (𝓝 (bestFirst d (factor B d))) ∧
    Tendsto (fun i => second hB (normalize d (N i+2) (q i))) atTop (𝓝 0) := by
  have eq (i) := ratio_eq hd (hq i).1 (hs i)
  simp_rw [eq]
  exact extremizing_iff hB hd N _ (fun i => (normalized_order hd (hq i) (hs i)).1)
    (fun i => (normalized_order hd (hq i) (hs i)).2)

end EntropyGrouping
