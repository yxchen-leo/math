module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Combinatorics.DyadicFourCycles.LineBound
public import Mathlib.Analysis.Convex.Segment

/-!
# A maximizing line placement on the power of the cycle
-/

@[expose] public section
noncomputable section
open scoped CycleComparison.Numerals

open Finset

namespace CycleComparison.Line

/-- A staircase, with r vertices at each intermediate height. -/
def level (r l i : ℕ) := min l ((i + r - 1) / r)

def stair (r l i : ℕ) : ℝ := (level r l i : ℝ) / l

variable {m r l k : ℕ}

private theorem zero_stair (hr : 0 < r) (l : ℕ) : stair r l 0 = 0 := by
  simp [stair,level,Nat.div_eq_of_lt (show r-1 < r by omega)]

private theorem level_succ (hr : 0 < r) (l i : ℕ) :
    level r l (i+1) = min l (i / r + 1) := by
  rw [level,show i+1+r-1=i+r by omega,Nat.add_div_right i hr]

private theorem level_end (hr : 0 < r) (hl : allowed m r l) :
    level r l m = l := by
  unfold level
  apply min_eq_left
  apply (Nat.le_div_iff_mul_le hr).mpr
  have he := Nat.mul_sub_left_distrib r l 1
  rw [Nat.mul_one] at he
  have := hl.2
  rw [Nat.mul_comm l r]
  omega

private theorem unit_stair (r i : ℕ) (hl : 0 < l) : 0 ≤ stair r l i ∧ stair r l i ≤ 1 := by
  unfold stair
  refine ⟨by positivity, (div_le_iff₀ (by positivity : 0 < (l:ℝ))).mpr ?_⟩
  rw [one_mul]
  exact_mod_cast (show level r l i ≤ l from min_le_left ..)

private theorem step_stair (hr : 0 < r) (hl : 0 < l) {i j : ℕ} (h : i ≤ j) (ht : j ≤ i+r) :
    |stair r l j - stair r l i| ≤ 1/(l:ℝ) := by
  have h1 : (i+r-1)/r ≤ (j+r-1)/r := Nat.div_le_div_right (by omega)
  have h2 : (j+r-1)/r ≤ (i+r-1+r)/r := Nat.div_le_div_right (by omega)
  rw [Nat.add_div_right _ hr] at h2
  have ha : (level r l i:ℝ) ≤ level r l j := by
    exact_mod_cast (show level r l i ≤ level r l j from min_le_min le_rfl h1)
  have hb : (level r l j:ℝ) ≤ level r l i + 1 := by
    exact_mod_cast (show level r l j ≤ level r l i + 1 by unfold level; omega)
  rw [stair,stair,← sub_div,abs_of_nonneg (div_nonneg (sub_nonneg.mpr ha) (by positivity))]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- Continue by reflection on the opposite half, then extend periodically. -/
def folded (m r l i : ℕ) : ℝ :=
  if i / m % 2 = 0 then stair r l (i%m) else 1-stair r l (i%m)

private theorem folded_base (r l : ℕ) {i : ℕ} (hi : i < m) :
    folded m r l i = stair r l i := by
  simp [folded,Nat.div_eq_of_lt hi,Nat.mod_eq_of_lt hi]

theorem opposite (hm : 0 < m) (r l i : ℕ) :
    folded m r l (i+m) = 1-folded m r l i := by
  rw [folded,folded,Nat.add_mod_right,Nat.add_div_right _ hm]
  split_ifs <;> first | omega | linarith

private theorem through_end (hr : 0 < r) (hl : allowed m r l) {i : ℕ} (hi : i ≤ m) :
    folded m r l i = stair r l i := by
  rcases hi.eq_or_lt with h|h
  · subst i
    have hm := (Nat.zero_le _).trans_lt hl.2
    have hh := opposite hm r l 0
    rw [zero_add,folded_base r l hm,zero_stair hr,sub_zero] at hh
    rw [hh,stair,level_end hr hl,div_self (by exact_mod_cast Nat.ne_of_gt hl.1)]
  · exact folded_base r l h

private theorem steps_folded (hr : 0 < r) (hrm : r ≤ m) (hl : allowed m r l) :
    ∀ i j, i ≤ j → j ≤ i+r → |folded m r l j - folded m r l i| ≤ 1/(l:ℝ) := by
  have hm : 0 < m := by omega
  have hp : 0 < l := hl.1
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro j hij hji
    by_cases h : m ≤ i
    · have hs := ih (i-m) (by omega) (j-m) (by omega) (by omega)
      have hi := opposite hm r l (i-m)
      have hj := opposite hm r l (j-m)
      rw [Nat.sub_add_cancel h] at hi
      rw [Nat.sub_add_cancel (by omega : m ≤ j)] at hj
      rw [hi,hj,show 1 - folded m r l (j-m) - (1 - folded m r l (i-m)) =
        -(folded m r l (j-m) - folded m r l (i-m)) by ring,abs_neg]
      exact hs
    rw [folded_base r l (by omega : i < m)]
    by_cases hj : j ≤ m
    · rw [through_end hr hl hj]
      exact step_stair hr hp hij hji
    · have he := opposite hm r l (j-m)
      rw [Nat.sub_add_cancel (by omega : m ≤ j),folded_base r l (by omega : j-m < m)] at he
      have hh := step_stair hr hp (i := i) (j := m) (by omega) (by omega)
      have hh' := step_stair hr hp (i := 0) (j := j-m) (by omega) (by omega)
      have htop : stair r l m = 1 := by
        rw [stair,level_end hr hl,div_self (by positivity)]
      rw [htop] at hh
      rw [zero_stair hr] at hh'
      rw [he,abs_le]
      constructor <;> linarith [(unit_stair r i hp).2,(unit_stair r (j-m) hp).1,
        (abs_le.mp hh).2, (abs_le.mp hh').2]

/-- The maximum edge length of this placement is exactly 1/l. -/
theorem admissible (hr : 0 < r) (hrm : r ≤ m) (hl : allowed m r l) :
    OnLine m r (folded m r l) (1/(l:ℝ)) ∧
      |folded m r l 1 - folded m r l 0| = 1/(l:ℝ) := by
  have hm : 0 < m := by omega
  have hp : 0 < l := hl.1
  have h0 : folded m r l 0 = 0 := by rw [folded_base r l hm,zero_stair hr]
  constructor
  · refine ⟨?_,?_,⟨0,by omega,h0⟩,⟨m,by omega,?_⟩,steps_folded hr hrm hl⟩
    · intro i
      rw [two_mul,← add_assoc,opposite hm,opposite hm,sub_sub_cancel]
    · intro i
      have h := unit_stair r (i%m) hp
      unfold folded
      split <;> constructor <;> linarith
    · have h := opposite hm r l 0
      rwa [zero_add,h0,sub_zero] at h
  · rw [h0,sub_zero,through_end hr hl hm,stair,level_succ hr l 0,Nat.zero_div,zero_add,
      min_eq_right hl.1,Nat.cast_one,abs_of_nonneg (by positivity)]

private theorem sum_blocks {G : ℕ → ℝ} (hr : 0 < r) (n : ℕ) :
    (∑ i ∈ range (n*r), G (i/r)) = r * ∑ j ∈ range n, G j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul,sum_range_add,sum_range_succ,ih,mul_add]
    congr 1
    calc
      _ = ∑ _i ∈ range r, G n := by
        apply sum_congr rfl
        intro i hi
        rw [Nat.add_comm (n*r),Nat.add_mul_div_right _ _ hr,Nat.div_eq_of_lt
          (mem_range.mp hi),zero_add]
      _ = _ := by rw [Finset.sum_const,card_range,nsmul_eq_mul]

private theorem depth_level {i : ℕ} (hl : 0 < l) (hi : i ≤ l) :
    depth ((i:ℝ) / l) = (↑(min i (l-i)):ℝ) / l := by
  have he : 1 - (i:ℝ)/l = ((l:ℝ)-i)/l := by field_simp
  rw [depth,he,Nat.cast_min,Nat.cast_sub hi]
  rcases le_total (i:ℝ) (l-i) with h|h
  · rw [min_eq_left h,min_eq_left (div_le_div_of_nonneg_right h (by positivity))]
  · rw [min_eq_right h,min_eq_right (div_le_div_of_nonneg_right h (by positivity))]

private theorem level_cost (k : ℕ) :
    (∑ i ∈ range (2*k), depth ((↑(min (2*k+1) (i+1) : ℕ):ℝ) / (↑(2*k+1 : ℕ):ℝ))) =
      (k:ℝ)*(k+1) / (↑(2*k+1:ℕ):ℝ) := by
  let l := 2*k+1
  let G (i : ℕ) := depth ((↑(min l (i+1)):ℝ)/l)
  change (∑ i ∈ range (2*k), G i) = (k:ℝ)*(k+1)/l
  rw [two_mul k,sum_range_add,← sum_add_distrib]
  calc
    _ = ∑ _i ∈ range k, (((k:ℝ)+1)/l) := by
      apply sum_congr rfl
      intro i hi
      have h := mem_range.mp hi
      have hp : 0 < l := by dsimp [l]; omega
      dsimp only [G]
      rw [min_eq_right (by dsimp [l];omega : i+1 ≤ l),
        min_eq_right (by dsimp [l];omega : k+i+1 ≤ l),
        depth_level hp (by dsimp [l];omega),depth_level hp (by dsimp [l];omega),
        min_eq_left (by dsimp [l];omega : i+1 ≤ l-(i+1)),
        min_eq_right (by dsimp [l];omega : l-(k+i+1) ≤ k+i+1),
        ← add_div,← Nat.cast_add,show i+1+(l-(k+i+1))=k+1 by dsimp [l];omega]
      push_cast
      rfl
    _ = _ := by rw [Finset.sum_const,card_range,nsmul_eq_mul,mul_div_assoc]

/-- All intermediate levels have exactly r copies on each half. -/
theorem stair_cost (hr : 0 < r) (hl : allowed m r (2*k+1)) :
    (∑ i ∈ range m, depth (stair r (2*k+1) i)) =
      r * ((k:ℝ)*(k+1)/(↑(2*k+1:ℕ):ℝ)) := by
  let l := 2*k+1
  have hp : 0 < l := hl.1
  let G (i : ℕ) := depth ((↑(min l (i+1)):ℝ)/l)
  have h := hl.2
  rw [Nat.add_sub_cancel,Nat.mul_comm r] at h
  let u := m-1-2*k*r
  have hm : m = 1 + (2*k*r + u) := by dsimp [u];omega
  rw [hm,sum_range_add,sum_range_one,zero_stair hr]
  have he : depth 0 = 0 := by norm_num [depth]
  rw [he,zero_add]
  have hx (i : ℕ) : depth (stair r (2*k+1) (1+i)) = G (i/r) := by
    rw [Nat.add_comm 1 i,stair,level_succ hr]
  simp_rw [hx]
  rw [sum_range_add,sum_blocks (G:=G) hr]
  have hz : (∑ i ∈ range u, G ((2*k*r+i)/r)) = 0 := by
    apply sum_eq_zero
    intro i _
    have hh : 2*k ≤ (2*k*r+i)/r := (Nat.le_div_iff_mul_le hr).mpr (by omega)
    unfold G
    rw [min_eq_left (show l ≤ (2*k*r+i)/r+1 by dsimp [l];omega),
      div_self (by positivity)]
    norm_num [depth]
  rw [hz,add_zero]
  exact congrArg (fun w : ℝ => r*w) (level_cost k)

/-- The midpoint belongs to every demand interval, even if the endpoints coincide. -/
theorem concurrent (hm : 0 < m) (r l i : ℕ) :
    (1/2:ℝ) ∈ segment ℝ (folded m r l i) (folded m r l (i+m)) := by
  refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
  rw [opposite hm,smul_eq_mul,smul_eq_mul]
  ring

private theorem pair_cost (v : ℝ) : |v-(1-v)| = 1 - 2*depth v := by
  unfold depth
  rcases le_total v (1-v) with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h),min_eq_left h]
    ring
  · rw [abs_of_nonneg (sub_nonneg.mpr h),min_eq_right h]
    ring

theorem folded_value (hr : 0 < r) (hl : allowed m r (2*k+1)) :
    distanceSum m (folded m r (2*k+1)) - m*(1/(↑(2*k+1:ℕ):ℝ)) = value m r (2*k+1) := by
  have hm := (Nat.zero_le _).trans_lt hl.2
  have he : distanceSum m (folded m r (2*k+1)) =
      ∑ i ∈ range m, (1 - 2*depth (stair r (2*k+1) i)) := by
    apply sum_congr rfl
    intro i hi
    rw [opposite hm,folded_base _ _ (mem_range.mp hi),pair_cost]
  rw [he,sum_sub_distrib,Finset.sum_const,card_range,nsmul_eq_mul,mul_one,← mul_sum,
    stair_cost hr hl,value,show (2*k+1)^2/2 = 2*k*(k+1) by
      rw [show (2*k+1)^2 = 2*(2*k*(k+1))+1 by ring];omega]
  push_cast
  ring

/-- Theorem 4.2. The greatest value over all grids and all normalized placements
is attained on a single odd grid, with the midpoint on every demand interval. -/
theorem line_optimum (hm : 2 ≤ m) (hr : 0 < r) (hrm : r ≤ m) :
    ∃ l, allowed m r l ∧ Odd l ∧
      (∀ j, allowed m r j → value m r j ≤ value m r l) ∧
      (∀ (x : ℕ → ℝ) (c : ℝ), OnLine m r x c → distanceSum m x - m*c ≤ value m r l) ∧
      ∃ (x : ℕ → ℝ) (c : ℝ), OnLine m r x c ∧ |x 1 - x 0| = c ∧
        (∀ i, (1/2:ℝ) ∈ segment ℝ (x i) (x (i+m))) ∧ distanceSum m x - m*c = value m r l := by
  obtain ⟨k,hk⟩ := find_crossing (show 0 < m by omega) hr
  have h := hk.allowed_odd
  have hsol := admissible hr hrm h
  exact ⟨2*k+1,h,⟨k,rfl⟩,fun j hj => grid_le hk hj.1,fun _ _ hx => line_le hk hx,
    folded m r (2*k+1),_,hsol.1,hsol.2,concurrent (by omega) r _,folded_value hr h⟩


end CycleComparison.Line
end
