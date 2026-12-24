module

public import Math.InformationTheory.SmoothGrouping.CapFill

/-!
# One leading coordinate and a flat tail

Only the first and last occupied blocks require separate estimates.
The mass comparison for a complete block gives the other terms, so
no assumption about the number of zero blocks is necessary.
-/

@[expose] public section
noncomputable section
open Finset Filter Topology
namespace EntropyGrouping.FiniteCap

variable {B n N : ℕ} {s d a x y : ℝ}


variable {M l r : ℕ}

def flat (B M : ℕ) (a x : ℝ) (i : ℕ) (j : Fin B) : ℝ :=
  if B*i + j.val < M then if B*i + j.val = 0 then a else x else 0

theorem flat_nonneg (ha : 0 ≤ a) (hx : 0 ≤ x) (i : ℕ) (j : Fin B) :
    0 ≤ flat B M a x i j := by
  unfold flat
  split_ifs <;> first | exact ha | exact hx | exact le_rfl

theorem flat_order (hx : 0 ≤ x) (hxa : x ≤ a) :
    Antitone (view (flat B M a x) (n := n)) := by
  intro i j hij
  have h := position_strict.monotone hij
  unfold position at h
  unfold view flat
  split_ifs
  all_goals first | exact hxa | exact hx | exact hx.trans hxa | exact le_rfl | omega

theorem flat_sum (hM : 0 < M) (hn : M ≤ n*B) (a x : ℝ) (g : ℝ → ℝ) (hg : g 0 = 0) :
    (∑ i ∈ range n, ∑ j, g (flat B M a x i j)) = g a + ((M:ℝ)-1)*g x := by
  rw [← view_sum]
  have h (i : Cell n B) : g (view (flat B M a x) i) =
      (if position i < M then g x else 0) +
      (if position i < 1 then g a-g x else 0) := by
    change g (if position i < M then if position i = 0 then a else x else 0) = _
    by_cases hi : position i = 0
    · simp [hi,hM]
    · have hl : ¬position i < 1 := by omega
      by_cases hlt : position i < M <;> simp [hi,hl,hlt,hg]
  simp only [h,sum_add_distrib,prefix_const hn,prefix_const ((Nat.succ_le_of_lt hM).trans hn),Nat.cast_one]
  ring

theorem partial_sum (hl : l ≤ B) (x : ℝ) :
    (∑ j : Fin B, if j.val < l then x else 0) = l*x := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < l then x else 0), ← sum_filter]
  have e : (range B).filter (· < l) = range l := by
    ext j
    simp only [mem_filter,mem_range]
    omega
  rw [e,sum_const,card_range,nsmul_eq_mul]

theorem partial_norm (hd : 1 < d) (hl : l ≤ B) (hx : 0 ≤ x) :
    blockNorm d (fun j : Fin B => if j.val < l then x else 0) = (l:ℝ)^(1/d)*x := by
  have hd' := zero_lt_one.trans hd
  have h (j : Fin B) : (if j.val < l then x else 0)^d =
      if j.val < l then x^d else 0 := by split <;> simp [Real.zero_rpow hd'.ne']
  simp only [blockNorm,h,partial_sum hl]
  rw [Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg hx d),
    one_div,Real.rpow_rpow_inv hx hd'.ne']

theorem flat_grouped (hB : 0 < B) (hd : 1 < d) (hr : 0 < r)
    (hl : l < B) (he : M = B*r+l) (hn : M < N)
    (hx : 0 ≤ x) (ha : 0 ≤ a)
    (hg : endGain B d = (l:ℝ)^(1/d)-factor B d*l)
    (hm : (∑ i ∈ range (N+2), ∑ j, flat B M a x i j) = 1) :
    line B d a - cost B d*x ≤ grouped d (N+2) (flat B M a x) := by
  let u := flat B M a x
  let k := factor B d
  have hrB : B ≤ B*r := Nat.le_mul_of_pos_right _ hr
  have rB : r ≤ B*r := Nat.le_mul_of_pos_left _ hB
  let gain (i : ℕ) := blockNorm d (u i)-k*(∑ j, u i j)
  have hlb : gain 0 + gain r ≤ (∑ i ∈ range (N+2), gain i) := by
    have hsub : ({0,r} : Finset ℕ) ⊆ range (N+2) := by
      intro j hj
      simp only [mem_insert,mem_singleton] at hj
      exact mem_range.mpr (by omega)
    have h := sum_le_sum_of_subset_of_nonneg (f := gain) hsub
      fun i _ _ => sub_nonneg.mpr (mass_le_norm hB hd (flat_nonneg ha hx i))
    simpa only [sum_pair hr.ne] using h
  have e : (∑ i ∈ range (N+2), gain i) = grouped d (N+2) u - k := by
    unfold gain grouped
    rw [sum_sub_distrib,← mul_sum,show (∑ i ∈ range (N+2), ∑ j, u i j) = 1 from hm,mul_one]
  have hz : a ≤ blockNorm d (u 0) := by
    have h := entry_le_norm hd (show ∀ j, 0 ≤ u 0 j from flat_nonneg ha hx 0) ⟨0,hB⟩
    have eq : u 0 ⟨0,hB⟩ = a := by simp [u,flat,show 0 < M by omega]
    rwa [eq] at h
  have f : ∑ j, u 0 j = a+((B:ℝ)-1)*x := by
    have h (j : Fin B) : u 0 j = x + (if j.val < 1 then a-x else 0) := by
      have he' : j.val < M := by omega
      by_cases hj : j.val = 0
      · simp only [u, flat, Nat.mul_zero, Nat.zero_add,ite_eq_left he',ite_eq_left hj,
          ite_eq_left (show j.val < 1 by omega)]
        ring
      · simp [u,flat,he',hj,show ¬ j.val < 1 by omega]
    simp only [h,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      partial_sum hB,Nat.cast_one]
    ring
  have eg : gain r = endGain B d*x := by
    have hu : u r = fun j : Fin B => if j.val < l then x else 0 := by
      funext j
      unfold u flat
      simp only [he,Nat.add_lt_add_iff_left,ite_eq_right (by omega : B*r+j.val ≠ 0)]
    unfold gain
    rw [hu,partial_sum hl.le,partial_norm hd hl.le hx,hg]
    unfold k
    ring
  rw [e,eg,show gain 0 = blockNorm d (u 0)-k*(a+((B:ℝ)-1)*x) by unfold gain; rw [f]] at hlb
  change k+(1-k)*a - (k*((B:ℝ)-1)-endGain B d)*x ≤ grouped d (N+2) u
  linarith only [hlb,hz]

/-- A finite upper bound, valid at either error level and without an
asymptotic remainder. Condition hf is the cross-multiplied form of (3.4). -/
theorem flat_bound (hB : 1 < B) (hd : 1 < d) (hs : 0 < s) (hs1 : s ≤ 1)
    (hr : 0 < r) (hl : l < B) (he : M = B*r+l) (hn : M < N)
    (hx : 0 ≤ x) (ha : x ≤ peak B d) (hw : ((M:ℝ)-1)*x = 1-peak B d)
    (hg : endGain B d = (l:ℝ)^(1/d) - factor B d*l)
    (hf : (1-s)*(peak B d ^ d + (1-peak B d)*x^(d-1)) ≤ ((N:ℝ)-M)*s*x^d) :
    limitValue B d - optimum B d s N ≤ slope B d*x + (1-peak B d)*x^(d-1) := by
  let u := flat B M (peak B d) x
  have hb := Nat.zero_lt_of_lt hB
  have hp := (peak_range hB hd).1
  have hrB := Nat.mul_pos hb hr
  have hm : 0 < M := by omega
  have hm' := hn.le.trans (fits hb)
  have hu (i j) : 0 ≤ u i j := flat_nonneg hp.le hx i j
  have hnorm : (∑ i ∈ range (N+2), ∑ j, u i j) = 1 := by
    rw [flat_sum hm hm' (peak B d) x (fun t => t) rfl,hw]
    ring
  have henergy : energy d (N+2) u = peak B d ^ d + (1-peak B d)*x^(d-1) := by
    unfold energy u
    rw [flat_sum hm hm' (peak B d) x (fun t => t^d)
      (Real.zero_rpow (zero_lt_one.trans hd).ne'),← power_mul hd hx,mul_left_comm,
      hw,mul_comm (x^(d-1))]
  have hpos : 0 < energy d (N+2) u := by
    rw [henergy]
    exact add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hp _)
      (mul_nonneg (sub_nonneg.mpr (peak_range hB hd).2.le) (Real.rpow_nonneg hx _))
  have hreal : score d (N+2) u ≤ optimum B d s N := by
    refine realize_profile hb hd hs hs1 hn hu (flat_order hx ha) hnorm ?_ hx ?_ hpos ?_
    · intro i j h
      exact ite_eq_right (not_lt.mpr h)
    · intro i hi
      change x ≤ if position i < M then if position i = 0 then peak B d else x else 0
      rw [ite_eq_left hi]
      split
      · exact ha
      · exact le_rfl
    · rwa [henergy]
  let R := grouped d (N+2) u
  have hr0 : 0 ≤ R := sum_nonneg fun i _ => norm_nonneg (hu i)
  have hc : top B d-cost B d*x ≤ R := flat_grouped hb hd hr hl he hn hx hp.le hg hnorm
  have ht := top_pos hB hd
  have hupp : top B d ^ d - R^d ≤ slope B d*x := by
    have h₁ := tangent hd ht.le hr0
    have h₂ := mul_le_mul_of_nonneg_left hc
      (mul_nonneg (zero_lt_one.trans hd).le (Real.rpow_nonneg ht.le (d-1)))
    unfold slope
    linarith only [h₁,h₂]
  unfold score at hreal
  rw [henergy] at hreal
  change R^d - _ ≤ _ at hreal
  linarith only [hupp,hreal,peak_identity hb hd]

end EntropyGrouping.FiniteCap
