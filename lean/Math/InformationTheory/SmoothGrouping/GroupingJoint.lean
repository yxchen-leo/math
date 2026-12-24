module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.InformationTheory.SmoothGrouping.GroupingJointSpec
public import Math.InformationTheory.SmoothGrouping.GroupingStrict

@[expose] public section
/-! The sharp coefficient survives a common smoothing budget over all rows. -/
open Finset
noncomputable section
namespace EntropyGrouping

variable {ι : Type*} [Fintype ι] {B n m : ℕ} {d s : ℝ}

theorem joint_bddBelow {p : Fin m → ι → ℝ} :
    BddBelow (jointValues d s p) := by
  refine ⟨0, ?_⟩
  rintro v ⟨q,hq,_,rfl⟩
  exact sum_nonneg fun y _ => Real.rpow_nonneg
    (sum_nonneg fun x _ => Real.rpow_nonneg (hq y x).1 _) _

/-- A single value of the side information gives ordinary smoothing. -/
theorem joint_single [LinearOrder ι] (hd : 1 < d)
    {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (ho : Antitone p) (ht : s ≤ ∑ i, p i) :
    sInf (jointValues d s (fun _ : Fin 1 => p)) = smooth d s p := by
  have H := smooth_isLeast hd hp ho s ht
  suffices IsLeast (jointValues d s (fun _ : Fin 1 => p)) (smooth d s p) from
    this.csInf_eq
  constructor
  · obtain ⟨q,hq,hqs,hv⟩ := H.1
    exact ⟨fun _ => q,fun _ => hq, by simpa using hqs,by simpa using hv⟩
  · rintro v ⟨q,hq,hqs,rfl⟩
    apply H.2
    exact ⟨q 0,hq 0,by simpa using hqs,by simp⟩

/-- For each feasible joint array use a share of its row mass, chosen so that
the shares sum to exactly s. This also works when an entire row vanishes. -/
theorem joint_compare (hB : 0 < B) (hd : 1 < d) (hn : 0 < n) (hs : 0 < s)
    {p : Fin m → Cell n B → ℝ} (hp : ∀ y x, 0 ≤ p y x) (ho : ∀ y, Antitone (p y))
    {v : ℝ} (hv : v ∈ jointValues d s p) :
    sInf (jointValues d s (fun y => rows (p y))) ≤
      s + constantOf d (factor B d) * v := by
  obtain ⟨q,hq,hqs,rfl⟩ := hv
  let M := ∑ y, ∑ x, q y x
  have hM : 0 < M := hs.trans_le hqs
  let r (y : Fin m) := (s / M) * ∑ x, q y x
  have hr (y) : 0 ≤ r y :=
    mul_nonneg (div_nonneg hs.le hM.le) (sum_nonneg fun x _ => (hq y x).1)
  have hle (y) : r y ≤ ∑ x, q y x :=
    mul_le_of_le_one_left (sum_nonneg fun x _ => (hq y x).1) ((div_le_one hM).mpr hqs)
  have ht (y) : r y ≤ ∑ x, p y x := (hle y).trans (sum_le_sum fun x _ => (hq y x).2)
  have mass : ∑ y, r y = s := by
    unfold r
    rw [← mul_sum]
    exact div_mul_cancel₀ _ hM.ne'
  let z (y : Fin m) := rows (p y)
  have hz (y) (i) : 0 ≤ z y i := sum_nonneg fun _ _ => hp _ _
  have hzt (y) : r y ≤ ∑ i, z y i := (ht y).trans_eq (sum_cells _).symm
  let w (y) := retain univ (z y) (r y)
  have wh (y) : ∑ i, w y i = r y := by
    unfold w
    rw [sum_retain univ (hz y) (rows_antitone (ho y)), max_eq_right (hr y),
      min_eq_right (hzt y)]
  have valid : (∑ y, smooth d (r y) (z y)) ∈ jointValues d s z := by
    refine ⟨w,fun y => retain_bounds univ (hz y) (r y),?_, rfl⟩
    simp only [wh, mass, le_refl]
  refine (csInf_le joint_bddBelow valid).trans ?_
  have row (y) : smooth d (r y) (z y) ≤
      r y + constantOf d (factor B d) * (∑ x, q y x ^ (1/d))^d := by
    have lower := (smooth_isLeast hd (hp y) (ho y) (r y) (ht y)).2
      (show (∑ x, q y x ^ (1/d))^d ∈ _ from ⟨q y, hq y, hle y, rfl⟩)
    exact (grouped_smooth hB hd hn (hp y) (ho y) (hr y) (ht y)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left lower (constant_pos hB hd).le))
  have H := sum_le_sum (s := univ) fun y _ => row y
  rwa [sum_add_distrib,mass,← mul_sum] at H

theorem joint_upper (hB : 0 < B) (hd : 1 < d) (hs : 0 < s) (hs' : s ≤ 1) :
    JointWorks B d s (constantOf d (factor B d)) := by
  intro m n hn p hp ho hm
  have hl : (jointValues d s p).Nonempty :=
    ⟨_, p, fun y x => ⟨hp y x, le_rfl⟩, hs'.trans_eq hm.symm, rfl⟩
  have hC := constant_pos hB hd
  rw [mul_comm, ← sub_le_iff_le_add', ← div_le_iff₀ hC]
  refine le_csInf hl ?_
  intro v hv
  rw [div_le_iff₀ hC, sub_le_iff_le_add', mul_comm]
  exact joint_compare hB hd hn hs hp ho hv

theorem joint_least (hB : 0 < B) (hd : 1 < d) (hs : 0 < s) (hs' : s ≤ 1) :
    IsLeast {c : ℝ | JointWorks B d s c} (constantOf d (factor B d)) := by
  refine ⟨joint_upper hB hd hs hs', ?_⟩
  intro c hc
  apply (smooth_least_coefficient hB hd hs hs').2
  intro n hn p hp ho hm
  have h := hc 1 n hn (fun _ => p) (fun _ => hp) (fun _ => ho) (by simpa using hm)
  have hp' (i) : 0 ≤ rows p i := sum_nonneg fun _ _ => hp _
  have ht := hs'.trans_eq hm.symm
  rwa [joint_single hd hp ho ht, joint_single hd hp' (rows_antitone ho)
    (ht.trans_eq (sum_cells p).symm)] at h

end EntropyGrouping
