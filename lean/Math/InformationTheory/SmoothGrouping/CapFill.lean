module

public import Math.InformationTheory.SmoothGrouping.CapPowers

/-!
# Realizing a normalized profile at a fixed error

The alphabet cap applies before truncation. If a profile has M
positive entries, the remaining N - M positions must accommodate
all the missing mass without changing the order of the probabilities.
-/

@[expose] public section
noncomputable section
open Finset Filter Topology
namespace EntropyGrouping.FiniteCap

variable {B n N : ℕ} {s d a x y : ℝ}


variable {u : ℕ → Fin B → ℝ} {M : ℕ}

/-- A common positive multiplier on all d-th powers vanishes upon normalization. -/
theorem normalize_scaled (hd : 1 < d) (hu : ∀ i j, 0 ≤ u i j)
    (hm : (∑ i ∈ range n, ∑ j, u i j) = 1) {c : ℝ} (hc : 0 < c) :
    normalize d n (fun i j => c * u i j ^ d) = u := by
  have hd' := zero_lt_one.trans hd
  have h (i j) : (c * u i j ^ d) ^ (1/d) = c ^ (1/d) * u i j := by
    rw [Real.mul_rpow hc.le (Real.rpow_nonneg (hu i j) _),one_div,
      Real.rpow_rpow_inv (hu i j) hd'.ne']
  funext i j
  simp only [normalize,rootMass,h,← mul_sum,hm,mul_one]
  exact mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hc _).ne'

def fill (M N : ℕ) (b : ℝ) (q : Cell n B → ℝ) (i : Cell n B) : ℝ :=
  if position i < M then q i else if position i < N then b else 0

theorem fill_source (hM : M ≤ N) (hN : N ≤ n*B)
    {q : Cell n B → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (ho : Antitone q) (hl : ∀ i, position i < M → b ≤ q i)
    (hz : ∀ i, M ≤ position i → q i = 0)
    (hm : (∑ i, q i) = s) (ht : ((N:ℝ)-M)*b = 1-s) :
    fill M N b q ∈ sources n B N := by
  refine source_of_mass ?_ ?_ ?_ ?_
  · intro i
    unfold fill
    split
    · exact hb.trans (hl _ (by assumption))
    · split
      · exact hb
      · exact le_rfl
  · intro i j hij
    have he := position_strict.monotone hij
    have hn (k) : 0 ≤ q k := by
      by_cases hm' : position k < M
      · exact hb.trans (hl _ hm')
      · exact le_of_eq (hz _ (by omega)).symm
    unfold fill
    split_ifs
    all_goals first | exact ho hij | exact hl _ (by assumption) | exact hb | exact hn _ | exact le_rfl | omega
  · have eq (i : Cell n B) : fill M N b q i =
        q i + (if position i < N then b else 0) - (if position i < M then b else 0) := by
      unfold fill
      by_cases hi : position i < M
      · simp [hi,lt_of_lt_of_le hi hM]
      · simp [hi,hz i (by omega)]
    simp only [eq,sum_sub_distrib,sum_add_distrib,hm,prefix_const hN,
      prefix_const (hM.trans hN)]
    linarith only [ht]
  · intro i hi
    simp [fill,not_lt.mpr (hM.trans hi),not_lt.mpr hi]

theorem fill_retained (N : ℕ) (M : ℕ) {q : Cell n B → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hn : ∀ i, 0 ≤ q i) (hz : ∀ i, M ≤ position i → q i = 0)
    (hm : (∑ i, q i) = s) :
    retain univ (fill M N b q) s = q := by
  let p := fill M N b q
  funext i
  let before := univ.filter (· < i)
  change min (p i) (max 0 (s-∑ j ∈ before, p j)) = q i
  by_cases hi : position i < M
  · have hs : p i + ∑ j ∈ before, p j ≤ s := by
      rw [← sum_insert (show i ∉ before by simp [before]), ← hm]
      have e (j) (hj : j ∈ insert i before) : p j = q j := by
        have le : j ≤ i := by
          rcases mem_insert.mp hj with rfl | hj
          · exact le_rfl
          · exact (mem_filter.mp hj).2.le
        exact ite_eq_left ((position_strict.monotone le).trans_lt hi)
      rw [sum_congr rfl e]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => hn j
    rw [min_eq_left ((le_sub_iff_add_le.mpr hs).trans (le_max_right _ _))]
    exact ite_eq_left hi
  · have hs : s ≤ ∑ j ∈ before, p j := by
      rw [← hm]
      unfold before
      rw [sum_filter]
      refine sum_le_sum ?_
      intro j _
      by_cases hj : position j < M
      · have he := position_strict.lt_iff_lt.mp (lt_of_lt_of_le hj (le_of_not_gt hi))
        simp [p,fill,hj,he]
      · rw [hz _ (le_of_not_gt hj)]
        simp only [p,fill,ite_eq_right hj]
        split_ifs <;> first | exact hb | exact le_rfl
    have hpi : 0 ≤ p i := by
      simp only [p,fill,ite_eq_right hi]
      split
      · exact hb
      · exact le_rfl
    rw [max_eq_left (sub_nonpos.mpr hs),min_eq_right hpi,hz _ (by omega)]

/-- Inequality (3.4) is sufficient for this profile to come from a
probability distribution on at most N letters. The M retained letters
need not fill an integer number of rows. -/
theorem realize_profile (hB : 0 < B) (hd : 1 < d)
    (hs : 0 < s) (hs1 : s ≤ 1) (hM : M < N)
    (hu : ∀ i j, 0 ≤ u i j)
    (ho : Antitone (view u (n := N+2)))
    (hm : (∑ i ∈ range (N+2), ∑ j, u i j) = 1)
    (hz : ∀ i j, M ≤ B*i+j.val → u i j = 0)
    (hx : 0 ≤ x) (hl : ∀ i : Cell (N+2) B, position i < M → x ≤ view u i)
    (hp : 0 < energy d (N+2) u)
    (hf : (1-s) * energy d (N+2) u ≤ ((N:ℝ)-M) * s * x^d) :
    score d (N+2) u ≤ optimum B d s N := by
  let t := energy d (N+2) u
  let c := s / t
  let b : ℝ := (1-s)/((N:ℝ)-M)
  let q : Cell (N+2) B → ℝ := fun i => c * view u i ^ d
  have hr : 0 < (N:ℝ)-M := sub_pos.mpr (by exact_mod_cast hM)
  have hc : 0 < c := div_pos hs hp
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hs1) hr.le
  have hh : b ≤ c*x^d := by
    unfold b c t
    rw [div_mul_eq_mul_div,div_le_div_iff₀ hr hp]
    linarith only [hf]
  have ho' : Antitone q := fun i _ hij => mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (hu _ _) (ho hij) (zero_lt_one.trans hd).le) hc.le
  have hl' (i : Cell (N+2) B) (hi : position i < M) : b ≤ q i :=
    hh.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hx (hl i hi) (zero_lt_one.trans hd).le) hc.le)
  have he (i : Cell (N+2) B) (hi : M ≤ position i) : q i = 0 := by
    have hm' : view u i = 0 := hz _ _ hi
    simp [q,hm',Real.zero_rpow (zero_lt_one.trans hd).ne']
  have hm' : (∑ i, q i) = s := by
    unfold q
    rw [← mul_sum,view_sum u (fun x => x^d)]
    exact div_mul_cancel₀ _ hp.ne'
  have hfill := fill_source hM.le (fits hB) hb ho' hl' he hm' (mul_div_cancel₀ _ hr.ne')
  have hq (i) : 0 ≤ q i := mul_nonneg hc.le (Real.rpow_nonneg (hu _ _) _)
  have heq : unpack q = fun i j => c * u i j ^ d := by
    funext i j
    unfold unpack
    split
    · rfl
    · have hi : M ≤ B*i + j.val := by
        have hb' : N ≤ B*i :=
          (show N ≤ i by omega).trans (Nat.le_mul_of_pos_left i hB)
        omega
      rw [hz _ _ hi,Real.zero_rpow (zero_lt_one.trans hd).ne',mul_zero]
  have e := ratio_unpacked hd hs hs1 hfill
  rw [fill_retained N M hb hq he hm',heq,normalize_scaled hd hu hm hc] at e
  exact (optimum_attained hB hd hs hs1 (Nat.zero_lt_of_lt hM)).2 ⟨_,hfill,e⟩

end EntropyGrouping.FiniteCap
