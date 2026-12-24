module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Combinatorics.DyadicFourCycles.CycleNumerals
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-!
# A path estimate for the line optimum

Summing a clipped linear function across a step of length at most c gives
a bound by the distance to the nearer endpoint. Summing over the path
keeps all r residue classes and requires no choice of an extreme point.
-/

@[expose] public section
noncomputable section
open scoped CycleComparison.Numerals

open Finset

namespace CycleComparison.Line

/-- Distance to the nearer endpoint of the unit interval. -/
def depth (x : ℝ) := min x (1-x)

private def clip (u b : ℝ) := min (max u 0) (max b 0)

private theorem clip_step {x y b : ℝ} (h : x ≤ y) :
    clip y b - clip x b ≤ max y 0 - max x 0 := by
  unfold clip
  have ht := max_le_max h (le_refl 0)
  rcases le_total (max b 0) (max x 0) with h1|h1
  · rw [min_eq_right h1,min_eq_right (h1.trans ht)]
    linarith
  · rw [min_eq_left h1]
    exact sub_le_sub_right (min_le_left _ _) _

private theorem complement (x b : ℝ) : clip x b + clip (b-x) b = max b 0 := by
  rcases le_total b 0 with hn|hp
  · simp only [clip,max_eq_right hn,min_eq_right (le_max_right _ _),add_zero]
  rcases le_total x 0 with hx|hx
  · simp only [clip,max_eq_left hp,max_eq_right hx,min_eq_left hp,
      max_eq_left (by linarith : 0 ≤ b-x),min_eq_right (by linarith : b ≤ b-x),zero_add]
  rcases le_total b x with h|h
  · simp only [clip,max_eq_left hp,max_eq_left hx,min_eq_right h,max_eq_right (sub_nonpos.mpr h),
      min_eq_left hp,add_zero]
  · simp only [clip,max_eq_left hp,max_eq_left hx,min_eq_left h,max_eq_left (sub_nonneg.mpr h),
      min_eq_left (sub_le_self b hx)]
    ring

private def potential (c : ℝ) (k : ℕ) (x : ℝ) :=
  ∑ i ∈ range k, clip (x - ((i:ℝ)+1)*c) (1 - (2*i+1)*c)

private theorem potential_mono (c : ℝ) (k : ℕ) : Monotone (potential c k) := by
  intro x y h
  apply sum_le_sum
  intro i _
  exact min_le_min (max_le_max (sub_le_sub_right h _) le_rfl) le_rfl

private theorem advance {x y c : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hs : y ≤ x+c) (k : ℕ) :
    potential c k y - potential c k x ≤ x - max (x-k*c) 0 := by
  induction k with
  | zero => simp [potential,max_eq_left hx]
  | succ k ih =>
    unfold potential at *
    rw [sum_range_succ,sum_range_succ,Nat.cast_succ]
    have h := clip_step (b := 1-(2*(k:ℝ)+1)*c) (sub_le_sub_right hxy (((k:ℝ)+1)*c))
    have hh : max (y-((k:ℝ)+1)*c) 0 ≤ max (x-k*c) 0 :=
      max_le_max (by linarith) le_rfl
    linarith only [ih,h,hh]

private theorem approach {x y c : ℝ} (hx : x ≤ 1) (hxy : x ≤ y) (hs : y ≤ x+c) (k : ℕ) :
    potential c k y - potential c k x ≤ (1-x) - max (1-x-k*c) 0 := by
  induction k with
  | zero => simp [potential,max_eq_left (sub_nonneg.mpr hx)]
  | succ k ih =>
    unfold potential at *
    rw [sum_range_succ,sum_range_succ,Nat.cast_succ]
    have rev (z : ℝ) :
        clip (z - ((k:ℝ)+1)*c) (1-(2*k+1)*c) + clip (1-z-k*c) (1-(2*k+1)*c) =
          max (1-(2*k+1)*c) 0 := by
      convert complement (z - ((k:ℝ)+1)*c) (1-(2*k+1)*c) using 3
      ring
    have h := clip_step (b := 1-(2*(k:ℝ)+1)*c)
      (show 1-y-(k:ℝ)*c ≤ 1-x-k*c by linarith)
    have hh : max (1-x-((k:ℝ)+1)*c) 0 ≤ max (1-y-k*c) 0 :=
      max_le_max (by linarith) le_rfl
    linarith only [ih,h,hh,rev x,rev y]

private theorem potential_step {x y c : ℝ} (hx : 0 ≤ x) (ht : x ≤ 1)
    (hs : y ≤ x+c) (k : ℕ) : potential c k y - potential c k x ≤ depth x := by
  rcases le_total x y with h|h
  · exact le_min ((advance hx h hs k).trans (sub_le_self _ (le_max_right ..)))
      ((approach ht h hs k).trans (sub_le_self _ (le_max_right ..)))
  · exact (sub_nonpos.mpr (potential_mono c k h)).trans
      (le_min hx (sub_nonneg.mpr ht))

private theorem end_values {c : ℝ} (hc : 0 ≤ c) (k : ℕ) :
    (k:ℝ) - k^2*c ≤ potential c k 1 - potential c k 0 := by
  induction k with
  | zero => simp [potential]
  | succ k ih =>
    unfold potential at *
    rw [sum_range_succ, sum_range_succ, Nat.cast_succ]
    have h0 : clip (0 - ((k:ℝ)+1)*c) (1-(2*k+1)*c) = 0 := by
      rw [clip,max_eq_right (sub_nonpos.mpr (by positivity)),min_eq_left (le_max_right ..)]
    have h1 : 1-(2*(k:ℝ)+1)*c ≤ clip (1-(k+1)*c) (1-(2*k+1)*c) := by
      exact le_min (le_max_of_le_left (by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hc]))
        (le_max_left ..)
    linarith only [ih,h0,h1]

private theorem shift_sum (g : ℕ → ℝ) (N r : ℕ) :
    (∑ i ∈ range N, (g (i+r) - g i)) = ∑ i ∈ range r, (g (N+i) - g i) := by
  rw [sum_sub_distrib,sum_sub_distrib]
  have hs := sum_range_add g r N
  simp_rw [add_comm r] at hs
  linarith only [hs,sum_range_add g N r]

/-- Any arc from zero to one has a depth cost. The endpoints can be closer than r steps. -/
theorem path_bound {c : ℝ} {r t : ℕ} (hc : 0 ≤ c) (k : ℕ) (x : ℕ → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (h0 : x 0 = 0) (h1 : x t = 1)
    (hl : ∀ i j, i ≤ j → j ≤ i+r → x j ≤ x i+c) :
    r * ((k:ℝ) - k^2*c) ≤ ∑ i ∈ range t, depth (x i) := by
  let y : ℕ → ℝ := fun i => x (min (i-r) t)
  have hs (i : ℕ) : y (i+r) ≤ y i+c := by
    apply hl <;> omega
  have he (i : ℕ) (hi : i ∈ range r) : y (r+t+i) = 1 ∧ y i = 0 := by
    have := mem_range.mp hi
    change x (min (r+t+i-r) t) = 1 ∧ x (min (i-r) t) = 0
    rw [show min (r+t+i-r) t = t by omega, show min (i-r) t = 0 by omega,h1,h0]
    exact ⟨rfl,rfl⟩
  have hz : (∑ i ∈ range (r+t), depth (y i)) = ∑ i ∈ range t, depth (x i) := by
    rw [sum_range_add]
    have hi : (∑ i ∈ range r, depth (y i)) = 0 := by
      refine sum_eq_zero (fun i h => ?_)
      simp [depth,(he i h).2]
    rw [hi, zero_add]
    apply sum_congr rfl
    intro i h
    have := mem_range.mp h
    dsimp [y]
    rw [show min (r+i-r) t = i by omega]
  rw [← hz]
  calc
    _ = ∑ _i ∈ range r, ((k:ℝ)-k^2*c) := by
      rw [Finset.sum_const, card_range, nsmul_eq_mul]
    _ ≤ ∑ i ∈ range r, (potential c k (y (r+t+i)) - potential c k (y i)) := by
      apply sum_le_sum
      intro i hi
      rw [(he i hi).1,(he i hi).2]
      exact end_values hc k
    _ = ∑ i ∈ range (r+t), (potential c k (y (i+r)) - potential c k (y i)) :=
      (shift_sum (fun i => potential c k (y i)) (r+t) r).symm
    _ ≤ _ := sum_le_sum fun i _ => potential_step (hx _).1 (hx _).2 (hs i) k

/-- The normalized placement, extended periodically. The bound on steps includes
short arcs through the chosen starting vertex. -/
structure OnLine (m r : ℕ) (x : ℕ → ℝ) (c : ℝ) : Prop where
  period : ∀ i, x (i+2*m) = x i
  unit : ∀ i, 0 ≤ x i ∧ x i ≤ 1
  lo : ∃ i, i < 2*m ∧ x i = 0
  hi : ∃ i, i < 2*m ∧ x i = 1
  steps : ∀ i j, i ≤ j → j ≤ i+r → |x j - x i| ≤ c

/-- Sum over the antipodal pairs of a cycle with 2m vertices. -/
def distanceSum (m : ℕ) (x : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range m, |x i - x (i+m)|

private theorem rotate (g : ℕ → ℝ) (N r : ℕ) (h : ∀ i, g (i+N) = g i) :
    (∑ i ∈ range N, g (i+r)) = ∑ i ∈ range N, g i := by
  have ht := shift_sum g N r
  rw [sum_sub_distrib] at ht
  have he : (∑ i ∈ range r, (g (N+i) - g i)) = 0 := by
    apply sum_eq_zero
    intro i _
    rw [add_comm N,h,sub_self]
  exact sub_eq_zero.mp (ht.trans he)

private theorem triangle (x y : ℝ) : |x-y| + depth x + depth y ≤ 1 := by
  rcases le_total x y with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith [show depth x ≤ x from min_le_left ..,show depth y ≤ 1-y from min_le_right ..]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith [show depth x ≤ 1-x from min_le_right ..,show depth y ≤ y from min_le_left ..]

private theorem pairs (x : ℕ → ℝ) (m : ℕ) :
    distanceSum m x + (∑ i ∈ range (2*m), depth (x i)) ≤ m := by
  rw [two_mul, sum_range_add]
  unfold distanceSum
  rw [← sum_add_distrib,← sum_add_distrib]
  have hh (i : ℕ) : |x i - x (i+m)| + (depth (x i) + depth (x (m+i))) ≤ 1 := by
    rw [add_comm m i, ← add_assoc]
    exact triangle ..
  simpa using sum_le_sum (s := range m) (fun i _ => hh i)

/-- Every arc advances the potential by at least k − k²c in each
residue class. Applying this to both complementary arcs gives the factor 2r. -/
theorem depth_sum {m r : ℕ} {x : ℕ → ℝ} {c : ℝ} (h : OnLine m r x c) (k : ℕ) :
    2*r*((k:ℝ)-k^2*c) ≤ ∑ i ∈ range (2*m), depth (x i) := by
  obtain ⟨a,ha,h0⟩ := h.lo
  obtain ⟨b,hb,h1⟩ := h.hi
  have hc : 0 ≤ c := (abs_nonneg _).trans (h.steps a a le_rfl (by omega))
  obtain ⟨t,ht,het⟩ : ∃ t ≤ 2*m, x (a+t) = 1 := by
    rcases le_total a b with h|h'
    · exact ⟨b-a,by omega,by rwa [show a+(b-a)=b by omega]⟩
    · exact ⟨b+2*m-a,by omega,by rwa [show a+(b+2*m-a)=b+2*m by omega,h.period]⟩
  let y := fun i => x (a+i)
  have hleft := path_bound (r := r) (t := t) hc k y (fun i => h.unit _)
    (by simpa only [y,add_zero] using h0) het
    (fun i j hij hji => by
      have hs := (abs_le.mp (h.steps (a+i) (a+j) (by omega) (by omega))).2
      dsimp [y]
      linarith)
  let z := fun i => 1 - y (t+i)
  have hf (i : ℕ) : 0 ≤ z i ∧ z i ≤ 1 := by
    have he := h.unit (a+(t+i))
    dsimp [z,y]
    constructor <;> linarith
  have hright := path_bound (r := r) (t := 2*m-t) hc k z hf
    (by dsimp [z,y]; rw [het,sub_self])
    (by dsimp [z,y]; rw [show t+(2*m-t) = 2*m by omega,h.period,h0,sub_zero])
    (fun i j hij hji => by
      have hs := (abs_le.mp (h.steps (a+(t+i)) (a+(t+j)) (by omega) (by omega))).1
      dsimp [z,y]
      linarith)
  have he (i : ℕ) : depth (z i) = depth (y (t+i)) := by
    simp only [z,depth,sub_sub_cancel,min_comm (1-y (t+i))]
  simp_rw [he] at hright
  have rot : (∑ i ∈ range (2*m), depth (y i)) = ∑ i ∈ range (2*m), depth (x i) := by
    simp only [y,add_comm a]
    exact rotate (fun i => depth (x i)) (2*m) a (fun i => by simp only [h.period])
  have hj := sum_range_add (fun i => depth (y i)) t (2*m-t)
  rw [show t+(2*m-t)=2*m by omega] at hj
  rw [← rot,hj]
  linarith only [hleft,hright]

/-- A one-parameter family of affine upper bounds for the line-placement objective. -/
theorem cost_line {m r : ℕ} {x : ℕ → ℝ} {c : ℝ} (h : OnLine m r x c) (k : ℕ) :
    distanceSum m x - m*c ≤ m - 2*r*(k:ℝ) - (m-2*r*(k:ℝ)^2)*c := by
  linarith only [depth_sum h k,pairs x m]


end CycleComparison.Line
end
