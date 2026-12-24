module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.InformationTheory.SmoothGrouping.GroupingFacts
public import Math.InformationTheory.SmoothGrouping.GroupingLoss

@[expose] public section
noncomputable section
open Finset Filter Topology
namespace EntropyGrouping

variable {B n : ℕ} {d : ℝ}

/-- Two blocks are always available after padding with zeros. -/
def stats (hB : 0 < B) (d : ℝ) (n : ℕ) (u : ℕ → Fin B → ℝ) : Fin 7 → ℝ :=
  ![u 0 ⟨0,hB⟩, second hB u, blockNorm d (u 0), ∑ j, u 0 j,
    ∑ i ∈ range (n+2), blockNorm d (u i),
    ∑ i ∈ range (n+1), ∑ j, u (i+1) j ^ d, blockNorm d (u 1)]

theorem stats_mem (hB : 0 < B) (hd : 1 < d)
    {u : ℕ → Fin B → ℝ} (hu : Ordered (n+2) u)
    (hm : (∑ i ∈ range (n+2), ∑ j, u i j) = 1) :
    stats hB d n u ∈ feasibleStats B d (factor B d) := by
  let z : Fin B := ⟨0,hB⟩
  let x := u 0 z
  let y := second hB u
  let a := blockNorm d (u 0)
  let L := ∑ j, u 0 j
  let R := ∑ i ∈ range (n+2), blockNorm d (u i)
  let T := ∑ i ∈ range (n+1), ∑ j, u (i+1) j ^ d
  let b := blockNorm d (u 1)
  let k := factor B d
  have hx : 0 ≤ x := hu.1 _ _
  have ha : 0 ≤ a := norm_nonneg (hu.1 0)
  have hb : 0 ≤ b := norm_nonneg (hu.1 1)
  obtain ⟨hy,yx,first,tail,yl⟩ := order_second hB hu hd
  have xa : x ≤ a := entry_le_norm hd (hu.1 0) z
  have aL : a ≤ L := norm_sum_le hd (hu.1 0)
  have ht : (∑ i ∈ range (n+1), ∑ j, u (i+1) j) + L = 1 := by
    rw [sum_range_succ'] at hm
    exact hm
  have hL : L ≤ 1 := by
    have hn : 0 ≤ ∑ i ∈ range (n+1), ∑ j, u (i+1) j :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => hu.1 _ _
    linarith only [ht,hn]
  have Lx : L ≤ x + B*y := by
    have h := sum_le_sum (s := univ.erase z) (f := u 0) (g := fun _ => y)
      fun j hj => first j (mem_erase.mp hj).1
    have g := sum_le_sum_of_subset_of_nonneg (erase_subset z univ)
      (f := fun _ : Fin B => y) (fun _ _ _ => hy)
    have hh := h.trans g
    rw [sum_const, card_univ, Fintype.card_fin,nsmul_eq_mul] at hh
    unfold L x
    linarith only [hh,sum_erase_add univ (u 0) (mem_univ z)]
  have pow : a^d ≤ x^(d-1)*L := by
    unfold a L
    rw [norm_power hd (hu.1 0), mul_sum]
    exact sum_le_sum fun j _ => power_upper hd (hu.1 0 j)
      (hu.2.1 _ (show z ≤ j from Fin.mk_le_mk.mpr (Nat.zero_le _)))
  have bt : b^d ≤ T := by
    unfold b T
    rw [norm_power hd (hu.1 1)]
    exact single_le_sum (f := fun i => ∑ j, u (i+1) j ^ d)
      (fun i _ => sum_nonneg fun j _ => Real.rpow_nonneg (hu.1 _ _) _)
      (mem_range.mpr (Nat.succ_pos n))
  have ty : T ≤ y^(d-1) := by
    have hh : T ≤ y^(d-1) * (∑ i ∈ range (n+1), ∑ j, u (i+1) j) := by
      rw [mul_sum]
      refine sum_le_sum ?_
      intro i hi
      rw [mul_sum]
      exact sum_le_sum fun j _ => power_upper hd (hu.1 _ _) (tail i (mem_range.mp hi) j)
    exact hh.trans (mul_le_of_le_one_right (Real.rpow_nonneg hy _) (by linarith only [ht,aL,ha]))
  have RA : R ≤ k + (1-k)*a := by
    have h := grouped_norm_linear hB hd u hu.1 (order_separates hB hu)
    rw [hm,mul_one] at h
    exact h
  have rt : R = (∑ i ∈ range (n+1), blockNorm d (u (i+1))) + a := sum_range_succ' _ _
  have mt : (∑ i ∈ range (n+1), ∑ j, u (i+1) j) = 1-L := eq_sub_of_add_eq ht
  have Rlo : a + k*(1-L) ≤ R := by
    rw [rt,add_comm,← mt, mul_sum]
    exact add_le_add (sum_le_sum fun i _ => mass_le_norm hB hd (hu.1 (i+1))) le_rfl
  have Rhi : R ≤ a + k*(1-L) + (1-k)*b := by
    have h := grouped_norm_linear hB hd (fun i => u (i+1)) (fun i => hu.1 _)
      (order_separates hB (order_drop hu))
    rw [mt] at h
    rw [rt,add_comm _ a,add_assoc]
    exact add_le_add le_rfl h
  have r0 : 0 ≤ R := sum_nonneg fun i _ => norm_nonneg (hu.1 i)
  have r1 : R ≤ 1 :=
    (sum_le_sum (s := range (n+2)) fun i _ => norm_sum_le hd (hu.1 i)).trans_eq hm
  have b1 : b ≤ 1 :=
    (single_le_sum (f := fun i => blockNorm d (u i)) (fun i _ => norm_nonneg (hu.1 i))
      (mem_range.mpr (show 1 < n+2 by omega))).trans r1
  have t0 : 0 ≤ T := (Real.rpow_nonneg hb d).trans bt
  have x1 := xa.trans (aL.trans hL)
  have y1 := yx.trans x1
  have t1 : T ≤ 1 :=
    ty.trans (Real.rpow_le_one hy y1 (by linarith))
  have unit : stats hB d n u ∈ Set.Icc (0 : Fin 7 → ℝ) 1 := by
    constructor
    · intro i
      fin_cases i
      · exact hx
      · exact hy
      · exact ha
      · exact ha.trans aL
      · exact r0
      · exact t0
      · exact hb
    · intro i
      fin_cases i
      · exact x1
      · exact y1
      · exact aL.trans hL
      · exact hL
      · exact r1
      · exact t1
      · exact b1
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨unit,xa⟩,aL⟩,Lx⟩,pow⟩,bt⟩,yl⟩,ty⟩,RA⟩,Rlo⟩,Rhi⟩

/-- Proposition 2.2 in normalized coordinates. Block counts may vary along
the sequence, including sources that need extra zero blocks. -/
theorem extremizing_iff (hB : 0 < B) (hd : 1 < d)
    (N : ℕ → ℕ) (u : ℕ → ℕ → Fin B → ℝ)
    (hu : ∀ i, Ordered (N i + 2) (u i))
    (hm : ∀ i, (∑ j ∈ range (N i + 2), ∑ l, u i j l) = 1) :
    Tendsto (fun i => (∑ j ∈ range (N i+2), blockNorm d (u i j))^d -
        ∑ j ∈ range (N i+2), ∑ l, u i j l ^ d) atTop (𝓝 (constantOf d (factor B d))) ↔
      Tendsto (fun i => u i 0 ⟨0,hB⟩) atTop (𝓝 (bestFirst d (factor B d))) ∧
      Tendsto (fun i => second hB (u i)) atTop (𝓝 0) := by
  have eq (i) : (∑ j ∈ range (N i+2), blockNorm d (u i j))^d -
      (∑ j ∈ range (N i+2), ∑ l, u i j l ^ d) =
      value d (stats hB d (N i) (u i)) := by
    change _ = (∑ j ∈ range (N i+2), blockNorm d (u i j))^d - blockNorm d (u i 0)^d -
      ∑ j ∈ range (N i+1), ∑ l, u i (j+1) l ^ d
    rw [norm_power hd ((hu i).1 0),
      sum_range_succ' (fun j => ∑ l, u i j l ^ d) (N i+1)]
    ring
  simp_rw [eq]
  obtain ⟨hk,hk'⟩ := factor_bounds hB hd
  exact stats_limit_iff hd hk hk' (constant_pos hB hd).le _
    (fun i => stats_mem hB hd (hu i) (hm i))

end EntropyGrouping
