module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.InformationTheory.SmoothGrouping.Development

/-!
# Rational bounds for all eight entries in Example 3.2

Further estimates for smooth Rényi grouping.
-/

@[expose] public section
noncomputable section
open Finset Filter Topology
namespace EntropyGrouping

variable {B n : ℕ} {d : ℝ}

namespace FourLetterTable

instance (N : ℕ) (q : Bool) (m : ℕ) : Decidable (fits N q m) := by
  unfold fits
  split <;> infer_instance

theorem last_fit {N m : ℕ} {q : Bool} (h : fits N q m) (h' : ¬ fits N q (m+4)) :
    IsGreatest {k | fits N q k} m := by
  refine ⟨h, ?_⟩
  intro k hk
  change fits N q k at hk
  by_contra! e
  have step : m+4 ≤ k := by
    have hm := h.2.1
    have hdk := hk.2.1
    omega
  apply h'
  refine ⟨by omega,dvd_add h.2.1 (dvd_refl 4),?_⟩
  have h0 := hk.2.2
  split <;> rename_i hq
  · rw [ite_eq_left hq] at h0
    exact ⟨lt_of_le_of_lt (by omega) h0.1,
      (Nat.pow_le_pow_left (by omega : m+4+8 ≤ k+8) 2).trans h0.2⟩
  · rw [ite_eq_right hq] at h0
    omega

def numerator (m x : ℝ) : ℝ := m^2 + 4*m - 8 - (m-2)*x

theorem ratio_closed {m : ℕ} (hm : 0 < m) :
    1/3 - ratio m = 2*numerator m (Real.sqrt ((m:ℝ)^2 + 12))/(9*(m:ℝ)^2) := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  have hz : 0 < 3*(m:ℝ) := by positivity
  have hsq := Real.sq_sqrt (show 0 ≤ (m:ℝ)^2 + 12 by positivity)
  have h : Real.sqrt ((1/3:ℝ)^2+3*(2/(3*(m:ℝ)))^2) =
      Real.sqrt ((m:ℝ)^2 + 12)/(3*(m:ℝ)) := by
    have hs : (1/3:ℝ)^2 + 3*(2/(3*(m:ℝ)))^2 =
        ((m:ℝ)^2+12)/(3*(m:ℝ))^2 := by field_simp; ring
    rw [hs,Real.sqrt_div (by positivity),Real.sqrt_sq hz.le]
  unfold ratio numerator
  dsimp only
  rw [h]
  field_simp
  nlinarith only [hsq]

theorem scale_pos {N : ℕ} (hN : 0 < N) (q : Bool) : 0 < scale N q := by
  unfold scale
  split <;> positivity

theorem relative_closed {N m : ℕ} (hN : 0 < N) (hm : 0 < m) (q : Bool) :
    relativeLoss N m q =
      numerator m (Real.sqrt ((m:ℝ)^2+12))*scale N q/(3*(m:ℝ)^2) := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  have h := scale_pos hN q
  rw [relativeLoss,ratio_closed hm]
  field_simp
  ring




/-- The six constants used to normalize the table. -/
theorem example_constants :
    factor 4 2 = 1/2 ∧ bestFirst 2 (factor 4 2) = 1/3 ∧
    factor 4 2 + (1 - factor 4 2) * bestFirst 2 (factor 4 2) = 2/3 ∧
    endGain 4 2 = 1/2 ∧ factor 4 2 * ((4:ℝ)-1) - endGain 4 2 = 1 ∧
    constantOf 2 (factor 4 2) = 1/3 := by
  have hF : factor 4 2 = 1/2 := by
    rw [factor, ← Real.sqrt_eq_rpow, show ((4:ℕ):ℝ) = 2^2 by norm_num,
      Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  have g : endGain 4 2 = 1/2 := by
    unfold endGain
    rw [hF]
    apply le_antisymm
    · apply Finset.sup'_le
      intro l hl
      have hb : l ≤ 4 := Nat.le_of_lt_succ (mem_range.mp hl)
      rw [← Real.sqrt_eq_rpow, sub_le_iff_le_add]
      apply Real.sqrt_le_iff.mpr
      constructor
      · positivity
      · nlinarith only [sq_nonneg ((l:ℝ)-1)]
    · have h := le_sup' (s := range (4+1)) (fun i : ℕ =>
        (i:ℝ)^((1:ℝ)/2) - (1/2:ℝ) * i) (show 1 ∈ range (4+1) by decide)
      simpa only [Nat.cast_one,Real.one_rpow,mul_one,show (1:ℝ)-1/2 = 1/2 by norm_num] using h
  have b : bestFirst 2 (factor 4 2) = 1/3 := by
    rw [hF,bestFirst,Real.conjExponent]
    norm_num
  have h := (bestFirst_spec (d := 2) (k := factor 4 2) (by norm_num)
    (by rw [hF]; norm_num) (by rw [hF]; norm_num)).2.2
  rw [← h,b,g,hF]
  norm_num


/-- The first block contains the head and three small entries. There
are k complete tail blocks and a final block with only one nonzero entry. -/
def model (k : ℕ) (x : ℝ) (i : ℕ) : Fin 4 → ℝ :=
  if i = 0 then ![1/3,x,x,x] else if i ≤ k then fun _ => x
    else if i = k+1 then ![x,0,0,0] else fun _ => 0

private theorem split_model (k : ℕ) (x : ℝ) (f : (Fin 4 → ℝ) → ℝ) :
    (∑ i ∈ range (k+2), f (model k x i)) =
      f ![1/3,x,x,x] + k*f (fun _ => x) + f ![x,0,0,0] := by
  rw [sum_range_succ,sum_range_succ']
  have e : (∑ i ∈ range k, f (model k x (i+1))) =
      ∑ _i ∈ range k, f (fun _ => x) := by
    apply sum_congr rfl
    intro i hi
    simp [model, Nat.succ_le_iff.mpr (mem_range.mp hi)]
  rw [e,sum_const,card_range,nsmul_eq_mul]
  simp [model,add_comm]

theorem model_mass (k m : ℕ) (hm : m = 4*(k+1)) :
    let x := 2/(3*(m:ℝ))
    (∑ i ∈ range (k+2), ∑ j, model k x i j) = 1 ∧
      (∑ i ∈ range (k+2), ∑ j, (model k x i j)^2) = (1/3:ℝ)^2 + m*x^2 := by
  intro x
  have h0 : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have e : (m:ℝ) = 4*(k+1:ℝ) := by exact_mod_cast hm
  rw [split_model k x (fun u => ∑ j, u j),split_model k x (fun u => ∑ j, (u j)^2)]
  norm_num [Fin.sum_univ_four]
  constructor
  · unfold x
    field_simp
    linarith [e]
  · rw [e]
    ring

theorem model_ratio (k m : ℕ) (hm : m = 4*(k+1)) :
    let x := 2/(3*(m:ℝ))
    (∑ i ∈ range (k+2), blockNorm 2 (model k x i))^2 -
      (∑ i ∈ range (k+2), ∑ j, (model k x i j)^2) = ratio m := by
  intro x
  have hx : 0 ≤ x := by unfold x; positivity
  have e : (m:ℝ) = 4*(k+1:ℝ) := by exact_mod_cast hm
  have hb (u : Fin 4 → ℝ) :
      blockNorm 2 u = Real.sqrt (∑ j, (u j)^2) := by
    simp [blockNorm,Real.sqrt_eq_rpow]
  rw [split_model k x (blockNorm 2),(model_mass k m hm).2,hb,hb,hb]
  change _ - ((1/3:ℝ)^2+m*x^2) = (Real.sqrt ((1/3:ℝ)^2+3*x^2)+((m:ℝ)/4-1)*2*x+x)^2 -
    ((1/3:ℝ)^2+m*x^2)
  have first : ∑ j, (![1/3,x,x,x] j)^2 = (1/3:ℝ)^2+3*x^2 := by
    norm_num [Fin.sum_univ_four]
    ring
  have middle : ∑ _j : Fin 4, x^2 = (2*x)^2 := by
    simp
    ring
  have last : ∑ j, (![x,0,0,0] j)^2 = x^2 := by norm_num [Fin.sum_univ_four]
  rw [first,middle,last,Real.sqrt_sq hx,Real.sqrt_sq (by positivity : 0 ≤ 2*x),e]
  ring


/-- Both square roots are bracketed by rational numbers. Strict
half-unit bounds exclude any tie at six decimal places. -/
theorem row_from_bounds (N m y : ℕ) (q : Bool) (r s : ℝ)
    (hN : 0 < N) (hm : 4 ≤ m) (fit : fits N q m) (next : ¬ fits N q (m+4))
    (hr : 0 ≤ r) (hs : 0 ≤ s) (lo : r^2 ≤ (m:ℝ)^2 + 12)
    (hi : (m:ℝ)^2 + 12 ≤ (r+1/10^24)^2)
    (hrange : if q then s^2 ≤ 3*(N:ℝ) ∧ 3*(N:ℝ) ≤ (s+1/10^24)^2
      else s ≤ (N:ℝ)/2 ∧ (N:ℝ)/2 ≤ s+1/10^24)
    (hpos : 0 ≤ numerator m (r+1/10^24))
    (hlow : (2*(y:ℝ)-1)/2000000 < numerator m (r+1/10^24)*s/(3*(m:ℝ)^2))
    (hupp : numerator m r*(s+1/10^24)/(3*(m:ℝ)^2) < (2*(y:ℝ)+1)/2000000) :
    reported N m y q := by
  let a := Real.sqrt ((m:ℝ)^2+12)
  have ha : r ≤ a := (Real.le_sqrt hr (by positivity)).mpr lo
  have ha' : a ≤ r+1/10^24 := (Real.sqrt_le_iff).mpr ⟨by positivity,hi⟩
  have hst : s ≤ scale N q ∧ scale N q ≤ s+1/10^24 := by
    unfold scale
    split <;> rename_i he
    · rw [ite_eq_left he] at hrange
      exact ⟨(Real.le_sqrt hs (by positivity)).mpr hrange.1,
        Real.sqrt_le_iff.mpr ⟨by positivity,hrange.2⟩⟩
    · rwa [ite_eq_right he] at hrange
  have h : 0 ≤ (m:ℝ)-2 := by
    have h4 : (4:ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have ht : Antitone (numerator (m:ℝ)) :=
    fun _ _ he => sub_le_sub_left (mul_le_mul_of_nonneg_left he h) _
  have hden : 0 ≤ 3*(m:ℝ)^2 := by positivity
  refine ⟨last_fit fit next, ?_⟩
  rw [relative_closed hN (by omega)]
  exact ⟨lt_of_lt_of_le hlow (div_le_div_of_nonneg_right
      (mul_le_mul (ht ha') hst.1 hs (hpos.trans (ht ha'))) hden),
    lt_of_le_of_lt (div_le_div_of_nonneg_right
      (mul_le_mul (ht ha) hst.2 (scale_pos hN q).le (hpos.trans (ht (ha.trans ha')))) hden) hupp⟩


theorem zero_100 : reported 100 96 1016578 false := by
  apply row_from_bounds _ _ _ _ (96062479668182623902158412/10^24) (50000000000000000000000000/10^24)
  · decide
  · decide
  · decide
  · decide
  all_goals norm_num [numerator]

theorem zero_10000 : reported 10000 9996 1000167 false := by
  apply row_from_bounds _ _ _ _ (9996000600240078016799156782/10^24) (5000000000000000000000000000/10^24)
  · decide
  · decide
  · decide
  · decide
  all_goals norm_num [numerator]

theorem zero_1000000 : reported 1000000 999996 1000002 false := by
  apply row_from_bounds _ _ _ _ (999996000006000024000078000167/10^24) (500000000000000000000000000000/10^24)
  · decide
  · decide
  · decide
  · decide
  all_goals norm_num [numerator]

theorem zero_100000000 : reported 100000000 99999996 1000000 false := by
  apply row_from_bounds _ _ _ _ (99999996000000060000002400000078/10^24) (50000000000000000000000000000000/10^24)
  · decide
  · decide
  · decide
  · decide
  all_goals norm_num [numerator]

theorem quarter_100 : reported 100 24 1308343 true := by
  apply row_from_bounds _ _ _ _ (24248711305964282109384248/10^24) (17320508075688772935274463/10^24)
  · decide
  · decide
  · decide
  · decide
  all_goals norm_num [numerator]

theorem quarter_10000 : reported 10000 336 1023841 true := by
  apply row_from_bounds _ _ _ _ (336017856668362194944324590/10^24) (173205080756887729352744634/10^24)
  · decide
  · decide
  · decide
  · decide
  all_goals norm_num [numerator]

theorem quarter_1000000 : reported 1000000 3456 1001668 true := by
  apply row_from_bounds _ _ _ _ (3456001736110675046256364356/10^24) (1732050807568877293527446341/10^24)
  · decide
  · decide
  · decide
  · decide
  all_goals norm_num [numerator]

theorem quarter_100000000 : reported 100000000 34632 1000193 true := by
  apply row_from_bounds _ _ _ _ (34632000173250172816822268695/10^24) (17320508075688772935274463415/10^24)
  · decide
  · decide
  · decide
  · decide
  all_goals norm_num [numerator]

end FourLetterTable

end EntropyGrouping
