module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.InformationTheory.SmoothGrouping.Development

/-!
# Exact loss and the last block

Further estimates for smooth Rényi grouping.
-/

@[expose] public section
noncomputable section
open Finset Filter Topology
namespace EntropyGrouping

variable {B n : ℕ} {d : ℝ}

/-- Individual terms in (2.3). At the final block the following norm
is zero, even if the input has some unused rows. -/
def blockSlack (d : ℝ) (n : ℕ) (u : ℕ → Fin B → ℝ) (i : ℕ) : ℝ :=
  factor B d * ((∑ j, u i j) - blockNorm d (u i)) -
    (1-factor B d) * (if i + 1 < n then blockNorm d (u (i+1)) else 0)

theorem blockSlack_nonneg (hB : 0 < B) (hd : 1 < d)
    {u : ℕ → Fin B → ℝ} (hu : Ordered n u) (i : ℕ) (hi : i < n) :
    0 ≤ blockSlack d n u i := by
  let j : Fin B := ⟨B-1, by omega⟩
  have hj (l : Fin B) : u i j ≤ u i l :=
    hu.2.1 i (show l ≤ j from Fin.mk_le_mk.mpr (show l.val ≤ B - 1 by omega))
  have hb := two_blocks hB hd (hu.1 (i+1)) (hu.1 i j) hj (hu.2.2 i hi j)
  unfold blockSlack
  split
  · linarith only [hb]
  · have aux := mul_nonneg (sub_nonneg.mpr (factor_bounds hB hd).2)
      (norm_nonneg (d := d) (hu.1 (i+1)))
    linarith only [hb, aux]

private theorem finite_next (hn : 0 < n) (r : ℕ → ℝ) :
    (∑ i ∈ range n, if i+1 < n then r (i+1) else 0) =
      (∑ i ∈ range n, r i) - r 0 := by
  let f (i : ℕ) : ℝ := if i < n then r i else 0
  have h : ∑ i ∈ range n, f i = ∑ i ∈ range n, r i :=
    sum_congr rfl (fun i hi => ite_eq_left (mem_range.mp hi))
  have he := (sum_range_succ f n).symm.trans (sum_range_succ' f n)
  rw [h,show f n = 0 by simp [f],show f 0 = r 0 from ite_eq_left hn,add_zero] at he
  exact eq_sub_of_add_eq he.symm

/-- The telescoping identity in Lemma 2.1, including the sign of every term. -/
theorem slack_decomposition (hB : 0 < B) (hd : 1 < d) (hn : 0 < n)
    {u : ℕ → Fin B → ℝ} (hu : Ordered n u)
    (hm : (∑ i ∈ range n, ∑ j, u i j) = 1) :
    factor B d + (1-factor B d) * blockNorm d (u 0) -
        (∑ i ∈ range n, blockNorm d (u i)) =
      (∑ i ∈ range n, blockSlack d n u i) ∧
    (∀ i < n, 0 ≤ blockSlack d n u i) ∧ 0 ≤ ∑ i ∈ range n, blockSlack d n u i := by
  have h := blockSlack_nonneg hB hd hu
  refine ⟨?_,h,sum_nonneg (fun i hi => h i (mem_range.mp hi))⟩
  unfold blockSlack
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib, hm,
    finite_next hn (fun i => blockNorm d (u i))]
  ring

/-- The three terms on the right of (2.4) are independently nonnegative.
They sum to the deficit of the original retained array. -/
theorem loss_decomposition (hB : 0 < B) (hd : 1 < d)
    {q : ℕ → Fin B → ℝ} (hq : Ordered (n+1) q)
    (hs : 0 < ∑ i ∈ range (n+1), ∑ j, q i j) :
    let u := normalize d (n+1) q
    let k := factor B d
    let a := blockNorm d (u 0)
    let R := ∑ i ∈ range (n+1), blockNorm d (u i)
    let A (t : ℝ) := k + (1-k)*t
    let f (t : ℝ) := A t ^ d - t^d
    let x := f (bestFirst d k) - f a
    let y := A a ^ d - R^d
    let z := ∑ i ∈ range n, blockNorm d (u (i+1)) ^ d
    constantOf d k - retainedRatio d (n+1) q = x + y + z ∧
      0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z := by
  intro u k a R A f x y z
  obtain ⟨hu,hm⟩ := normalized_order hd hq hs
  have hk := factor_bounds hB hd
  have peak : f (bestFirst d k) = constantOf d k := (bestFirst_spec hd hk.1 hk.2).2.2
  have hn (i) : 0 ≤ blockNorm d (u i) := norm_nonneg (hu.1 i)
  have hh : R ≤ A a := by
    obtain ⟨he,_,h⟩ := slack_decomposition hB hd (Nat.succ_pos n) hu hm
    exact sub_nonneg.mp (he.symm ▸ h)
  have hR : 0 ≤ R := sum_nonneg fun i _ => hn i
  refine ⟨?_,?_,sub_nonneg.mpr (Real.rpow_le_rpow hR hh (zero_lt_one.trans hd).le),
    sum_nonneg fun i _ => Real.rpow_nonneg (hn (i+1)) _⟩
  · have ratio : retainedRatio d (n+1) q = R^d - (z + a^d) := by
      have e (i) := norm_power hd (hu.1 i)
      rw [ratio_eq hd hq.1 hs]
      simp_rw [← e]
      rw [sum_range_succ' (fun i => blockNorm d (u i) ^ d)]
    unfold x y
    rw [peak,ratio]
    dsimp only [f]
    ring
  · have v := scalar_bound hd hk.1 hk.2 (show (0:ℝ) ≤ 1 from zero_le_one) (hn 0)
    rw [mul_one, Real.one_rpow, mul_one] at v
    unfold x
    rw [peak]
    exact sub_nonneg.mpr (sub_le_iff_le_add'.mpr v)

/-- For B > 1 the gain is strictly positive and is smaller than k(B−1).
Consequently the coefficient c₀ in (3.1) is positive. -/
theorem endGain_strict (hB : 1 < B) (hd : 1 < d) :
    0 < endGain B d ∧ 0 < factor B d * ((B:ℝ)-1) - endGain B d := by
  have hB' : 1 < (B:ℝ) := by exact_mod_cast hB
  have hb := zero_lt_one.trans hB'
  have hd' := zero_lt_one.trans hd
  have hk := (factor_bounds (Nat.zero_lt_of_lt hB) hd).1
  have kp : factor B d * B = (B:ℝ)^(1/d) := div_mul_cancel₀ _ hb.ne'
  have ks : factor B d < 1 := by
    have e := Real.rpow_lt_rpow_of_exponent_lt hB' ((div_lt_one hd').mpr hd)
    unfold factor
    exact (div_lt_iff₀ hb).mpr (by simpa using e)
  have h0 : 0 < factor B d * ((B:ℝ)-1) := mul_pos hk (sub_pos.mpr hB')
  constructor
  · have le : (1:ℝ)^(1/d) - factor B d * 1 ≤ endGain B d := by
      simpa only [Nat.cast_one, endGain] using (le_sup' (s := range (B+1)) (fun i : ℕ =>
        (i:ℝ)^(1/d) - factor B d * i) (show 1 ∈ range (B+1) from mem_range.mpr (by omega)))
    rw [Real.one_rpow, mul_one] at le
    exact lt_of_lt_of_le (sub_pos.mpr ks) le
  · apply sub_pos.mpr
    unfold endGain
    refine (sup'_lt_iff _).mpr ?_
    intro i hi
    have hiB : i ≤ B := Nat.le_of_lt_succ (mem_range.mp hi)
    have hα : 0 < 1/d := one_div_pos.mpr hd'
    rcases hiB.eq_or_lt with hi'|h
    · rw [hi',kp,sub_self]
      exact h0
    by_cases h1 : i = 0
    · subst i
      simpa only [Nat.cast_zero, Real.zero_rpow hα.ne', mul_zero, sub_zero] using h0
    have hl := Real.rpow_lt_rpow (Nat.cast_nonneg i) (show (i:ℝ) < B by exact_mod_cast h) hα
    have hm := mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ i by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h1) hk.le
    linarith only [hl,hm,kp]

theorem gain_witness (hB : 1 < B) (hd : 1 < d) :
    ∃ l : ℕ, 0 < l ∧ l < B ∧
      endGain B d = (l:ℝ)^(1/d) - factor B d * l := by
  obtain ⟨l, hl, e⟩ := Finset.exists_mem_eq_sup'
    (nonempty_range_iff.mpr (Nat.succ_ne_zero B))
    (fun i : ℕ => (i:ℝ)^(1/d) - factor B d * i)
  have lg : 0 < (l:ℝ)^(1/d) - factor B d * l := by
    have t := (endGain_strict hB hd).1
    exact lt_of_lt_of_eq t e
  have hb : 0 < (B:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hB
  have hα : 0 < 1/d := one_div_pos.mpr (zero_lt_one.trans hd)
  refine ⟨l, ?_, ?_, e⟩
  · by_contra! h
    have : l = 0 := by omega
    rw [this,Nat.cast_zero,Real.zero_rpow hα.ne',mul_zero,sub_zero] at lg
    exact lt_irrefl _ lg
  · have hl' := mem_range.mp hl
    by_contra! h
    have : l = B := by omega
    rw [this, factor, div_mul_cancel₀ _ hb.ne', sub_self] at lg
    exact lt_irrefl _ lg

end EntropyGrouping
