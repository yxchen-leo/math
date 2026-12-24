module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.InformationTheory.SmoothGrouping.GroupingSmooth
public import Math.InformationTheory.SmoothGrouping.GroupingSharp

@[expose] public section
/-!
The smooth coefficient cannot be improved even at a prescribed positive
retained mass. Embed each strictly positive array in a probability vector
whose truncation is its rescaling, and then use continuity for zero entries.
-/
open Finset Filter Topology
noncomputable section
namespace EntropyGrouping

variable {n B m : ℕ} {s d C u : ℝ}

/-- Inequality for every ordered probability distribution with error 1-s. -/
def SmoothWorks (B : ℕ) (d s C : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ p : Cell n B → ℝ, (∀ x, 0 ≤ p x) → Antitone p →
  (∑ x, p x) = 1 → smooth d s (rows p) ≤ s + C * smooth d s p

private def attachTail (n m : ℕ) (p : ℕ → Fin B → ℝ) (b : ℝ) (x : Cell (n+m) B) : ℝ :=
  if (ofLex x).1.val < n then p (ofLex x).1.val (ofLex x).2 else b

private lemma sum_tail (n m : ℕ) (p : ℕ → Fin B → ℝ) (b : ℝ) (g : (Fin B → ℝ) → ℝ) :
    (∑ i : Fin (n+m), g (fun j => attachTail n m p b (toLex (i,j)))) =
      (∑ i ∈ range n, g (p i)) + (m:ℝ) * g (fun _ => b) := by
  let f (i : ℕ) := g (fun j => if i < n then p i j else b)
  change (∑ i : Fin (n+m), f i.val) = _
  rw [Fin.sum_univ_eq_sum_range, sum_range_add]
  have h1 : (∑ i ∈ range n, f i) = ∑ i ∈ range n, g (p i) := by
    exact sum_congr rfl fun i hi => by simp [f, mem_range.mp hi]
  have h2 (i : ℕ) : f (n+i) = g (fun _ => b) := by simp [f]
  simp only [h1,h2,sum_const,card_range,nsmul_eq_mul]

private lemma mass_tail (n m : ℕ) (p : ℕ → Fin B → ℝ) (b : ℝ) :
    (∑ x, attachTail n m p b x) = (∑ i ∈ range n, ∑ j, p i j) +
      (m:ℝ) * ((B:ℝ)*b) := by
  rw [← sum_cells]
  simpa using sum_tail n m p b (fun v => ∑ j, v j)

private lemma ordered_tail {p : ℕ → Fin B → ℝ} {b : ℝ}
    (ho : ∀ i, Antitone (p i))
    (hs : ∀ i < n, ∀ j k, p (i+1) k ≤ p i j)
    (hb : ∀ i j, b ≤ p i j) :
    Antitone (attachTail n m p b) := by
  have chain (i k : ℕ) (hik : i < k) (hkn : k < n) (j l : Fin B) : p k l ≤ p i j := by
    induction k, hik using Nat.le_induction with
    | base => exact hs i (by omega) j l
    | succ k _ ih => exact (hs k (by omega) l l).trans (ih (by omega))
  intro x y h
  rcases Prod.Lex.le_iff.mp h with h | ⟨h,h'⟩
  · have hl : (ofLex x).1.val < (ofLex y).1.val := h
    unfold attachTail
    split <;> split
    · exact chain _ _ hl (by assumption) _ _
    · omega
    · exact hb _ _
    · exact le_rfl
  · unfold attachTail
    rw [h]
    split
    · exact ho _ h'
    · exact le_rfl


private lemma prefix_retained {p : ℕ → Fin B → ℝ} {b : ℝ} (m : ℕ)
    (hp : ∀ i j, 0 ≤ p i j) (hb : 0 ≤ b)
    (hm : (∑ i ∈ range n, ∑ j, p i j) = s) :
    retain univ (attachTail n m p b) s = attachTail n m p 0 := by
  let q := attachTail n m p 0
  let w := attachTail n m p b
  have hq (x) : 0 ≤ q x := by
    unfold q attachTail; split
    · exact hp _ _
    · exact le_rfl
  have ht : (∑ x, q x) = s := by simp [q,mass_tail,hm]
  funext x
  by_cases hi : (ofLex x).1.val < n
  · let T := univ.filter (· < x)
    have hne : x ∉ T := by simp [T]
    have hsum : w x + ∑ y ∈ T, w y ≤ s := by
      rw [← sum_insert hne,← ht]
      have hone (y) (hy : y ∈ insert x T) : w y = q y := by
        have hval : (ofLex y).1.val < n := by
          rcases mem_insert.mp hy with hy | hy
          · rwa [hy]
          rcases Prod.Lex.lt_iff.mp (mem_filter.mp hy).2 with h | ⟨h,_⟩
          · exact lt_trans (Fin.lt_def.mp h) hi
          rw [h]; exact hi
        simp [q,w,attachTail,hval]
      rw [sum_congr rfl hone]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hq i)
    have hkeep : min (w x) (max 0 (s - ∑ y ∈ T, w y)) = w x :=
      min_eq_left ((le_sub_iff_add_le.mpr hsum).trans (le_max_right _ _))
    change min (w x) (max 0 (s - ∑ y ∈ T, w y)) = q x
    rw [hkeep]
    simp [q,w,attachTail,hi]
  · have hsum : s ≤ ∑ y ∈ univ.filter (· < x), w y := by
      rw [← ht, sum_filter]
      refine sum_le_sum ?_
      intro y _
      by_cases hval : (ofLex y).1.val < n
      · have hlt : y < x := Prod.Lex.lt_iff.mpr (Or.inl
          (Fin.lt_def.mpr (lt_of_lt_of_le hval (le_of_not_gt hi))))
        simp [q,w,attachTail,hval,hlt]
      · simp only [w,q,attachTail,ite_eq_right hval]
        split <;> first | exact hb | exact le_rfl
    change min (w x) (max 0 (s - ∑ y ∈ univ.filter (· < x), w y)) = q x
    rw [max_eq_left (sub_nonpos.mpr hsum)]
    simp [q,w,attachTail,hi,hb]

private lemma scale_power {r : Type*} (S : Finset r) (hd : 1 < d)
    {t : ℝ} (ht : 0 ≤ t) (p : r → ℝ) (hp : ∀ i, 0 ≤ p i) :
    (∑ i ∈ S, (t*p i)^(1/d))^d = t * (∑ i ∈ S, (p i)^(1/d))^d := by
  simp_rw [fun i => Real.mul_rpow (z := 1/d) ht (hp i)]
  rw [← mul_sum,Real.mul_rpow (Real.rpow_nonneg ht _)
    (sum_nonneg (fun i _ => Real.rpow_nonneg (hp i) _)),
    one_div,Real.rpow_inv_rpow ht (by linarith : d ≠ 0)]


private lemma array_of_mass (hB : 0 < B) (hd : 1 < d) (hn : 0 < n)
    (hs : s ≤ 1) (hC : SmoothWorks B d s C)
    (p : ℕ → Fin B → ℝ) (hp : ∀ i j, 0 ≤ p i j) (ho : ∀ i, Antitone (p i))
    (hstep : ∀ i < n, ∀ j k, p (i+1) k ≤ p i j)
    (hu : 0 < u) (hl : ∀ i j, u ≤ p i j)
    (hm : (∑ i ∈ range n, ∑ j, p i j) = s) :
    (∑ i ∈ range n, (∑ j, p i j) ^ (1/d)) ^ d ≤
      s + C * (∑ i ∈ range n, ∑ j, p i j ^ (1/d)) ^ d := by
  have hB' : 0 < (B:ℝ) := by exact_mod_cast hB
  have hε : 0 ≤ 1-s := sub_nonneg.mpr hs
  obtain ⟨m, hm'⟩ := exists_nat_gt ((1-s) / ((B:ℝ)*u))
  have hm0 : 0 < (m:ℝ) := lt_of_le_of_lt (by positivity) hm'
  let b := (1-s)/((m:ℝ)*(B:ℝ))
  have hb : 0 ≤ b := by unfold b; positivity
  have hbu : b ≤ u := by
    have h1 := (div_lt_iff₀ (by positivity : 0 < (B:ℝ)*u)).mp hm'
    apply (div_le_iff₀ (by positivity : 0 < (m:ℝ)*(B:ℝ))).mpr
    linarith
  let w := attachTail n m p b
  have hwp (x) : 0 ≤ w x := by unfold w attachTail; split; exact hp _ _; exact hb
  have hwo : Antitone w := ordered_tail ho hstep (fun i j => hbu.trans (hl i j))
  have hw1 : (∑ x, w x) = 1 := by
    rw [show w = attachTail n m p b from rfl,mass_tail,hm,← mul_assoc]
    unfold b
    rw [mul_div_cancel₀ _ (by positivity : (m:ℝ)*(B:ℝ) ≠ 0)]
    ring
  have H := hC (n+m) (by omega) w hwp hwo hw1
  have hret : retain univ w s = attachTail n m p 0 := prefix_retained m hp hb hm
  have hd0 : 0 < d := by linarith
  have hzero : (0:ℝ)^d⁻¹ = 0 := Real.zero_rpow (by positivity)
  have h1 : (∑ i : Fin (n+m), (rows (attachTail n m p 0) i)^(1/d)) =
      ∑ i ∈ range n, (∑ j, p i j)^(1/d) := by
    simpa [rows,hzero] using sum_tail n m p 0 (fun v => (∑ j, v j)^(1/d))
  have h2 : (∑ x, (attachTail n m p 0 x)^(1/d)) =
      ∑ i ∈ range n, ∑ j, p i j ^(1/d) := by
    rw [← sum_cells (fun x => (attachTail n m p 0 x)^(1/d))]
    simpa [hzero] using sum_tail n m p 0 (fun v => ∑ j, (v j)^(1/d))
  unfold smooth at H
  rw [← retain_rows hwp hwo, hret,h1,h2] at H
  exact H

private lemma positive_array (hB : 0 < B) (hd : 1 < d) (hn : 0 < n)
    (hs : 0 < s) (hs' : s ≤ 1) (hC : SmoothWorks B d s C)
    (p : ℕ → Fin B → ℝ) (hu : 0 < u) (hl : ∀ i j, u ≤ p i j)
    (ho : ∀ i, Antitone (p i)) (hstep : ∀ i < n, ∀ j k, p (i+1) k ≤ p i j) :
    (∑ i ∈ range n, (∑ j, p i j) ^ (1/d)) ^ d ≤
      (∑ i ∈ range n, ∑ j, p i j) + C * (∑ i ∈ range n, ∑ j, p i j ^ (1/d)) ^ d := by
  let M := ∑ i ∈ range n, ∑ j, p i j
  have hp (i j) := hu.trans_le (hl i j)
  have hm : 0 < M := sum_pos
    (fun i _ => sum_pos (fun j _ => hp i j) ⟨⟨0,hB⟩,mem_univ _⟩)
    ⟨0,mem_range.mpr hn⟩
  let t := s / M
  have ht : 0 < t := div_pos hs hm
  have htM : t * M = s := div_mul_cancel₀ _ hm.ne'
  let v (i : ℕ) (j : Fin B) := t * p i j
  have ht' (i) : (∑ j, v i j) = t * ∑ j, p i j := by simp only [v,mul_sum]
  have hv : (∑ i ∈ range n, ∑ j, v i j) = s := by simp_rw [ht']; rw [← mul_sum]; exact htM
  have H := array_of_mass hB hd hn hs' hC v (fun i j => mul_nonneg ht.le (hp i j).le)
    (fun i _ _ h => mul_le_mul_of_nonneg_left (ho i h) ht.le)
    (fun i hi j k => mul_le_mul_of_nonneg_left (hstep i hi j k) ht.le)
    (mul_pos ht hu) (fun i j => mul_le_mul_of_nonneg_left (hl i j) ht.le) hv
  have h1 : (∑ i ∈ range n, (∑ j, v i j)^(1/d))^d =
      t * (∑ i ∈ range n, (∑ j, p i j)^(1/d))^d := by
    simp_rw [ht']
    exact scale_power (range n) hd ht.le _ (fun i => sum_nonneg fun j _ => (hp i j).le)
  have h2 : (∑ i ∈ range n, ∑ j, (v i j)^(1/d))^d =
      t * (∑ i ∈ range n, ∑ j, (p i j)^(1/d))^d := by
    have hmul (i j) : (v i j)^(1/d) = t^(1/d) * (p i j)^(1/d) :=
      Real.mul_rpow ht.le (hp i j).le
    simp_rw [hmul, ← mul_sum]
    rw [Real.mul_rpow (Real.rpow_nonneg ht.le _)
          (sum_nonneg fun i _ => sum_nonneg fun j _ => Real.rpow_nonneg (hp i j).le _),
        one_div,Real.rpow_inv_rpow ht.le (by linarith : d ≠ 0)]
  rw [h1,h2] at H
  apply le_of_mul_le_mul_left _ ht
  rw [mul_add, mul_left_comm t C, show t * (∑ i ∈ range n, ∑ j, p i j) = s from htM]
  exact H


/-- All nonnegative arrays occur as limits of rescaled smoothed
probability problems at a single prescribed retained mass. -/
theorem smooth_implies_arrays (hB : 0 < B) (hd : 1 < d) (hs : 0 < s) (hs' : s ≤ 1)
    (hC : SmoothWorks B d s C) : Works B d C := by
  intro n hn p hp ho hstep
  let f (x : ℝ) (i : ℕ) (j : Fin B) := p i j + x
  let L (x : ℝ) := (∑ i ∈ range n, (∑ j, f x i j)^(1/d))^d
  let R (x : ℝ) := (∑ i ∈ range n, ∑ j, f x i j) +
    C * (∑ i ∈ range n, ∑ j, (f x i j)^(1/d))^d
  have hd0 : 0 < d := by linarith
  have h0 : 0 ≤ 1/d := by positivity
  have hf (i j) : Continuous (fun x => f x i j) := continuous_const.add continuous_id
  have hf' (i) : Continuous (fun x => ∑ j, f x i j) :=
    continuous_finsetSum _ (fun j _ => hf i j)
  have hL : Continuous L := by
    apply Continuous.rpow_const _ (fun _ => Or.inr hd0.le)
    exact continuous_finsetSum _ (fun i _ => (hf' i).rpow_const (fun _ => Or.inr h0))
  have hR : Continuous R := by
    apply Continuous.add (continuous_finsetSum _ (fun i _ => hf' i))
    apply Continuous.mul continuous_const
    apply Continuous.rpow_const _ (fun _ => Or.inr hd0.le)
    exact continuous_finsetSum _ (fun i _ => continuous_finsetSum _ (fun j _ =>
      (hf i j).rpow_const (fun _ => Or.inr h0)))
  have he : L ≤ᶠ[𝓝[>] (0:ℝ)] R := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : 0 < x := hx
    exact positive_array hB hd hn hs hs' hC (f x) hx'
      (fun i j => le_add_of_nonneg_left (hp i j))
      (fun i _ _ h => add_le_add_left (ho i h) x)
      (fun i hi j k => add_le_add_left (hstep i hi j k) x)
  have hf0 : L 0 ≤ R 0 := le_of_tendsto_of_tendsto
    (hL.continuousWithinAt.tendsto) (hR.continuousWithinAt.tendsto) he
  simpa only [L,R,f,add_zero] using hf0

theorem smooth_iff_arrays (hB : 0 < B) (hd : 1 < d) (hs : 0 < s) (hs' : s ≤ 1) :
    SmoothWorks B d s C ↔ Works B d C := by
  refine ⟨smooth_implies_arrays hB hd hs hs', ?_⟩
  intro h n hn p hp ho hm
  have hle : constantOf d (factor B d) ≤ C := (works_iff hB hd).mp h
  have h0 : 0 ≤ smooth d s p := Real.rpow_nonneg
    (sum_nonneg (fun i _ => Real.rpow_nonneg (retain_bounds univ hp s i).1 _)) _
  exact (grouped_smooth hB hd hn hp ho hs.le (hs'.trans_eq hm.symm)).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hle h0))

theorem smooth_least_coefficient (hB : 0 < B) (hd : 1 < d) (hs : 0 < s) (hs' : s ≤ 1) :
    IsLeast {c : ℝ | SmoothWorks B d s c} (constantOf d (factor B d)) := by
  exact ⟨(smooth_iff_arrays hB hd hs hs').mpr (works_upper hB hd),
    fun _ h => (least_coefficient hB hd).2 ((smooth_iff_arrays hB hd hs hs').mp h)⟩

/-- Criterion for (86) with one fixed error ε in [0,1). -/
theorem smooth_criterion (hB : 0 < B) (hd : 1 < d) {ε : ℝ} (he : 0 ≤ ε) (he' : ε < 1) :
    SmoothWorks B d (1-ε) ((2/(B:ℝ))^(d-1)) ↔
      1 ≤ (B:ℝ)^(-((d-1)/d)) + (2:ℝ)^(-((d-1)/d)) := by
  rw [smooth_iff_arrays hB hd (sub_pos.mpr he') (sub_le_self _ he),criterion hB hd]

end EntropyGrouping
