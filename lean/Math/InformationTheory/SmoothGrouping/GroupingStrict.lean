module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.InformationTheory.SmoothGrouping.GroupingOptimal

@[expose] public section
/-! Strictness for finite alphabets, including a single occupied block and B = 1. -/
open Finset
noncomputable section
namespace EntropyGrouping

variable {B n : ℕ} {d s ρ ε : ℝ}

theorem constant_pos (hB : 0 < B) (hd : 1 < d) :
    0 < constantOf d (factor B d) := by
  obtain ⟨hk,hk'⟩ := factor_bounds hB hd
  have he := (Real.HolderConjugate.conjExponent hd).right_pos
  have ht : 0 < 1 - (1-factor B d)^Real.conjExponent d :=
    sub_pos.mpr (Real.rpow_lt_one (sub_nonneg.mpr hk') (by linarith) he)
  exact Real.rpow_pos_of_pos (div_pos hk (Real.rpow_pos_of_pos ht _)) _

/-- If a second block carries mass, dropping that mass is already strict.
Otherwise the power of the grouped source equals the retained mass. -/
theorem cells_strict (hB : 0 < B) (hd : 1 < d) (hn : 0 < n)
    {q : Cell n B → ℝ} (hq : ∀ x, 0 ≤ q x) (ho : Antitone q)
    (hs : 0 < ∑ x, q x) :
    (∑ i, (rows q i)^(1/d))^d <
      (∑ x, q x) + constantOf d (factor B d) * (∑ x, (q x)^(1/d))^d := by
  let z : Fin n := ⟨0,hn⟩
  have hr (i) : 0 ≤ rows q i := sum_nonneg fun j _ => hq _
  have total : (∑ i, rows q i) = ∑ x, q x := sum_cells q
  have le : rows q z ≤ ∑ x, q x :=
    (single_le_sum (f := rows q) (fun i _ => hr i) (mem_univ z)).trans_eq total
  rcases le.eq_or_lt with eq | lt
  · have hz : ∑ i ∈ univ.erase z, rows q i = 0 := by
      have h := sum_erase_add (univ : Finset (Fin n)) (rows q) (mem_univ z)
      linarith
    have rest (i : Fin n) (hi : i ∈ univ.erase z) : rows q i = 0 :=
      le_antisymm ((single_le_sum (f := rows q) (fun j _ => hr j) hi).trans_eq hz) (hr i)
    have hd0 : 0 < d := by linarith
    have hpos : 0 < 1/d := by positivity
    have empty : (∑ i ∈ univ.erase z, rows q i ^ (1/d)) = 0 :=
      sum_eq_zero fun i hi => by rw [rest i hi,Real.zero_rpow hpos.ne']
    have one : (∑ i, (rows q i)^(1/d))^d = ∑ x, q x := by
      rw [← sum_erase_add _ (fun i => (rows q i)^(1/d)) (mem_univ z), empty, zero_add,
        one_div, Real.rpow_inv_rpow (hr z) hd0.ne', eq]
    obtain ⟨x,hx⟩ : ∃ x, 0 < q x := by
      by_contra! h
      exact hs.not_ge (sum_nonpos fun i _ => h i)
    have pos : 0 < ∑ y, q y ^ (1/d) :=
      (Real.rpow_pos_of_pos hx _).trans_le (single_le_sum (f := fun y => q y ^ (1/d))
        (fun y _ => Real.rpow_nonneg (hq y) _) (mem_univ x))
    rw [one]
    exact lt_add_of_pos_right _ (mul_pos (constant_pos hB hd) (Real.rpow_pos_of_pos pos _))
  · exact (cells_first hB hd hn q hq ho).trans_lt (add_lt_add_left lt _)

theorem smooth_strict (hB : 0 < B) (hd : 1 < d) (hn : 0 < n)
    {p : Cell n B → ℝ} (hp : ∀ x, 0 ≤ p x) (ho : Antitone p)
    (hs : 0 < s) (ht : s ≤ ∑ x, p x) :
    smooth d s (rows p) < s + constantOf d (factor B d) * smooth d s p := by
  have mass : ∑ x, retain univ p s x = s := by
    rw [sum_retain univ hp ho, max_eq_right hs.le, min_eq_right ht]
  have H := cells_strict hB hd hn
    (fun x => (retain_bounds univ hp s x).1) (retain_antitone univ hp ho s)
    (hs.trans_eq mass.symm)
  rw [retain_rows hp ho, mass] at H
  exact H

theorem entropy_strict (hB : 0 < B) (hr : 0 < ρ) (he : 0 ≤ ε) (he' : ε < 1)
    (hn : 0 < n) {p : Cell n B → ℝ} (hp : ∀ x, 0 ≤ p x) (ho : Antitone p)
    (hm : ∑ x, p x = 1) :
    (2:ℝ)^(ρ * smoothedEntropy (1/(1+ρ)) ε (rows p)) <
      1-ε + constantOf (1+ρ) (factor B (1+ρ)) *
          (2:ℝ)^(ρ * smoothedEntropy (1/(1+ρ)) ε p) := by
  have hm' : (∑ i, rows p i) = 1 := (sum_cells p).trans hm
  have hp' (i) : 0 ≤ rows p i := sum_nonneg fun _ _ => hp _
  rw [exponentiate_entropy hr hp' (rows_antitone ho) hm' he he',
    exponentiate_entropy hr hp ho hm he he']
  exact smooth_strict hB (by linarith) hn hp ho (sub_pos.mpr he')
    ((sub_le_self _ he).trans_eq hm.symm)

end EntropyGrouping
