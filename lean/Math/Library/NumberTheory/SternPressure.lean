module

public import Math.Library.Analysis.MomentSeparation
public import Math.Library.NumberTheory.SternTree
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# A sequence of exponential terms in the growth of Stern moments

The positive root limit in SternTree has a tail with arbitrarily
many distinct exponential terms before the threshold 4/5. Each has
coefficient one. MomentSeparation precludes representation even by
a finite signed measure. The result covers every initial pair in
the closed positive quadrant except the origin.

This adapts the transfer argument of Left to Solve PR 348358,
motivated by G. Alkauskas, arXiv:1609.09842, Problem 12. Here the
exponential base is constructed independently of any asymptotic
equivalence hypothesis.
-/

@[expose] public section

noncomputable section
open Finset
open scoped goldenRatio
namespace SternPressure

section

/- The two sorted branches of the Stern tree act on
t = (x - φ y)/(φ x + y), for x ≥ y ≥ 0. The first branch
multiplies this coordinate by -q. The second maps it to u t
and introduces the additional factor w t in the height. -/

def q : ℝ := 2 - φ
def p : ℝ := (2 * φ - 1) / 5
def a : ℝ := 2 * p
def Good (t : ℝ) : Prop := 2 * q - 1 ≤ t ∧ t ≤ 1 - q
def w (t : ℝ) : ℝ := p * (2 - t)
def u (t : ℝ) : ℝ := q * (1 + 2 * t) / (2 - t)
def adv (j : ℕ) (t : ℝ) := (-q)^j * t

lemma quad : q^2 = 3*q - 1 := by
  unfold q
  linarith only [Real.goldenRatio_sq]

lemma q_range : 381/1000 ≤ q ∧ q ≤ 383/1000 := by
  have h : 0 < q := by unfold q; linarith only [Real.goldenRatio_lt_two]
  have j : q < 1 := by unfold q; linarith only [Real.one_lt_goldenRatio]
  constructor
  · by_contra! bad
    nlinarith only [quad, bad, j]
  · by_contra! bad
    nlinarith only [quad, bad, j]

lemma qpos : 0 < q := by linarith only [q_range.1]
lemma qlt : q < 1 := by linarith only [q_range.2]

lemma p_id : 5*p = 3-2*q := by unfold p q; ring
lemma p_sq : p^2 = 1/5 := by
  unfold p
  linarith only [Real.goldenRatio_sq]
lemma p_range : 446/1000 ≤ p ∧ p ≤ 448/1000 := by
  constructor <;> linarith only [p_id,q_range.1,q_range.2]
lemma ppos : 0 < p := by linarith only [p_range.1]
lemma a_sq : a^2 = 4/5 := by unfold a; linarith only [p_sq]
lemma apos : 0 < a := by unfold a; linarith only [ppos]
lemma alt_one : a < 1 := by unfold a; linarith only [p_range.2]

variable {s t : ℝ} {j : ℕ}

lemma Good.lo (h : Good t) : -(24/100) ≤ t := by
  linarith only [h.1,q_range.1]
lemma Good.hi (h : Good t) : t ≤ 62/100 := by
  linarith only [h.2,q_range.1]
lemma Good.abs (h : Good t) : |t| ≤ 1 := by
  rw [abs_le]; constructor <;> linarith only [h.lo,h.hi]
lemma Good.den (h : Good t) : 0 < 2-t := by linarith only [h.hi]
lemma Good.step (h : Good t) : Good (-q*t) := by
  constructor
  · nlinarith only [quad,mul_le_mul_of_nonneg_left h.2 qpos.le]
  · nlinarith only [h.lo, q_range.2, qpos]
lemma Good.run (h : Good t) (i : ℕ) : Good (adv i t) := by
  induction i with
  | zero => simpa [SternPressure.adv] using h
  | succ i ih => simpa [SternPressure.adv,pow_succ',mul_assoc] using ih.step
lemma Good.contract (h : Good t) (i : ℕ) : |adv i t| ≤ q^i := by
  rw [adv,abs_mul,abs_pow,abs_neg,abs_of_pos qpos]
  exact mul_le_of_le_one_right (pow_nonneg qpos.le _) h.abs

lemma Good.weight (h : Good t) : 0 ≤ w t ∧ w t ≤ 1 := by
  refine ⟨mul_nonneg ppos.le h.den.le, ?_⟩
  have z : p * (3 - 2*q) = 1 := by rw [← p_id]; linarith only [p_sq]
  unfold w
  exact (mul_le_mul_of_nonneg_left (by linarith only [h.1] : 2-t ≤ 3-2*q) ppos.le).trans z.le

lemma Good.upos (h : Good t) : 0 ≤ u t :=
  div_nonneg (mul_nonneg qpos.le (by linarith only [h.lo])) h.den.le

lemma Good.branch (h : Good t) : Good (u t) := by
  refine ⟨by linarith only [h.upos,q_range.2],(div_le_iff₀ h.den).mpr ?_⟩
  nlinarith only [quad, h.2, mul_le_mul_of_nonneg_left h.2 qpos.le]

lemma Good.after (h : Good t) (i : ℕ) : -q * u t ≤ adv i (u t) := by
  cases i with
  | zero =>
    simp only [adv,pow_zero,one_mul]
    exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr qpos.le) h.upos).trans h.upos
  | succ i =>
    apply mul_le_mul_of_nonneg_right _ h.upos
    have b : |(-q)^(i+1)| ≤ q := by
      rw [abs_pow,abs_neg,abs_of_pos qpos,pow_succ]
      exact mul_le_of_le_one_left qpos.le (pow_le_one₀ qpos.le qlt.le)
    exact (abs_le.mp b).1

lemma wu (h : Good t) : w t * u t = p * q * (1+2*t) := by
  unfold w u
  have z := h.den.ne'
  field_simp

lemma Good.short (h : Good t) (N : ℕ) (hz : 3 ≤ N) : -(1/16) ≤ adv N t := by
  have e : q^N ≤ (39/100:ℝ)^3 :=
    (pow_le_pow_of_le_one qpos.le qlt.le hz).trans
      (pow_le_pow_left₀ qpos.le (by linarith only [q_range.2]) _)
  linarith only [(abs_le.mp (h.contract N)).1,e]

lemma q2 (h : Good t) : q^2 * (1+2*t) ≤ (15/100) * (1+2*t) :=
  mul_le_mul_of_nonneg_right (by linarith only [quad,q_range.2])
    (by linarith only [h.lo])

/-- For two visits to the second branch the intermediate run of
first branches is worst at length one. Use an affine bound so the
same argument applies once more. -/
lemma pair_slope (h : Good t) (i : ℕ) :
    w t * w (adv i (u t)) ≤ 83/100 - 34/100 * t := by
  have wc : w (adv i (u t)) ≤ p * (2 + q * u t) := by
    unfold w
    exact mul_le_mul_of_nonneg_left (by linarith only [h.after i]) ppos.le
  calc
    _ ≤ w t * (p * (2 + q * u t)) := mul_le_mul_of_nonneg_left wc h.weight.1
    _ = p^2 * (2 * (2-t) + q^2 * (1+2*t)) := by
        calc
          _ = 2*p*w t + p*q*(w t * u t) := by ring
          _ = _ := by rw [wu h]; unfold w; ring
    _ ≤ _ := by rw [p_sq]; linarith only [q2 h]

lemma pair_bound (h : Good t) (i : ℕ) :
    w t * w (adv i (u t)) ≤ 92/100 := by
  linarith only [pair_slope h i,h.lo]

lemma triple_slope (h : Good t) (i j : ℕ) :
    w t * (w (adv i (u t)) * w (adv j (u (adv i (u t))))) ≤
      448/1000 * (1711/1000 - 728/1000*t) := by
  have g := h.branch.run i
  calc
    _ ≤ w t * (83/100 + 34/100 * (q * u t)) :=
      mul_le_mul_of_nonneg_left
        (by linarith only [pair_slope g j,h.after i]) h.weight.1
    _ = p * (83/100*(2-t) + 34/100*(q^2*(1+2*t))) := by
      calc
        _ = 83/100 * w t + 34/100 * q * (w t * u t) := by ring
        _ = _ := by rw [wu h]; unfold w; ring
    _ ≤ p * (1711/1000 - 728/1000*t) :=
      mul_le_mul_of_nonneg_left (by linarith only [q2 h]) ppos.le
    _ ≤ _ := mul_le_mul_of_nonneg_right p_range.2 (by linarith only [h.hi])

lemma triple_bound (h : Good t) (i j : ℕ) :
    w t * (w (adv i (u t)) * w (adv j (u (adv i (u t))))) ≤ 85/100 := by
  linarith only [triple_slope h i j, h.lo]

lemma triple_near (h : Good t) (z : -(1/16) ≤ t) (i j : ℕ) :
    w t * (w (adv i (u t)) * w (adv j (u (adv i (u t))))) ≤ a^2 := by
  linarith only [triple_slope h i j,z,a_sq]

end

section

/- Truncated expansions. The function layer counts paths using exactly
k second branches, with fewer than n first branches immediately before
each one. The discount d will be one for the upper estimate. -/

def layer (n : ℕ) (d : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | k+1, t => ∑ i ∈ range n,
      d^(i+1) * w (adv i t)^n * layer n d k (u (adv i t))

def test (n : ℕ) (d : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | k+1, t => 1 + ∑ i ∈ range n,
      d^(i+1) * w (adv i t)^n * test n d k (u (adv i t))

def P (n : ℕ) (f : ℝ → ℝ) (t : ℝ) := f (-q*t) + w t ^ n * f (u t)

variable {d : ℝ} {k n : ℕ}

lemma test_step (n : ℕ) (d : ℝ) (k : ℕ) (t : ℝ) :
    test n d (k+1) t = test n d k t + layer n d (k+1) t := by
  induction k generalizing t with
  | zero => simp only [test,layer]
  | succ k ih =>
    conv_lhs =>
      rw [test]
      simp only [ih, mul_add, sum_add_distrib]
    simp only [test,layer]
    exact (add_assoc _ _ _).symm

lemma layer_pos (hd : 0 ≤ d) (n k : ℕ) (h : Good t) : 0 ≤ layer n d k t := by
  induction k generalizing t with
  | zero => exact zero_le_one
  | succ k ih =>
    rw [layer]
    refine sum_nonneg fun i _ => mul_nonneg (mul_nonneg (pow_nonneg hd _)
      (pow_nonneg (h.run i).weight.1 _)) (ih (h.run i).branch)

lemma test_one (hd : 0 ≤ d) (n k : ℕ) (h : Good t) : 1 ≤ test n d k t := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [test_step]
    exact ih.trans (le_add_of_nonneg_right (layer_pos hd _ _ h))

lemma layer_max (hd : 0 ≤ d) (dd : d ≤ 1) (n k : ℕ) (h : Good t) :
    layer n d k t ≤ (n:ℝ)^k := by
  induction k generalizing t with
  | zero => simp only [layer,pow_zero,le_refl]
  | succ k ih =>
    rw [layer]
    calc
      _ ≤ ∑ _i ∈ range n, (n:ℝ)^k := by
        apply sum_le_sum
        intro i _
        have m := (h.run i).weight
        exact (mul_le_of_le_one_left (layer_pos hd _ _ (h.run i).branch)
          ((mul_le_of_le_one_left (pow_nonneg m.1 _) (pow_le_one₀ hd dd)).trans
            (pow_le_one₀ m.1 m.2))).trans (ih (h.run i).branch)
      _ = _ := by simp [pow_succ',nsmul_eq_mul]

lemma test_max (hd : 0 ≤ d) (dd : d ≤ 1) (n k : ℕ) (h : Good t) :
    test n d k t ≤ ∑ i ∈ range (k+1), (n:ℝ)^i := by
  induction k with
  | zero => simp [test]
  | succ k ih =>
    rw [test_step,sum_range_succ]
    exact add_le_add ih (layer_max hd dd _ _ h)

lemma adv_step (j : ℕ) (t : ℝ) :
    adv j (-q*t) = adv (j+1) t := by simp only [adv,pow_succ,mul_assoc]

lemma slide (d t : ℝ) (f : ℝ → ℝ) (n : ℕ) :
    d * (∑ i ∈ range n, d^(i+1) * f (adv i (-q*t))) + d * f t =
      (∑ i ∈ range n, d^(i+1) * f (adv i t)) + d^(n+1) * f (adv n t) := by
  induction n with
  | zero => simp [adv]
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ, mul_add, adv_step, pow_succ' d (n+1)]
    linarith only [ih]

/-- An exact identity including the boundary of the truncation.
The last term has k+2 visits to the second branch. -/
lemma test_identity (n k : ℕ) (d t : ℝ) :
    d * P n (test n d (k+1)) t = d + (test n d (k+1) t - 1) +
      d^(n+1) * (w (adv n t)^n * test n d k (u (adv n t))) +
      d * (w t^n * layer n d (k+1) (u t)) := by
  unfold P
  rw [test_step n d k (u t)]
  simp only [test, mul_assoc]
  have z := slide d t (fun s => w s^n * test n d k (u s)) n
  linear_combination z

/- Uniform error bounds for the last few terms in the expansion. -/
variable {n k : ℕ} {b C : ℝ}

lemma peel (n k : ℕ) (t b C : ℝ)
    (h : ∀ i : ℕ, (b * w (adv i t))^n * layer n 1 k (u (adv i t)) ≤ C) :
    b^n * layer n 1 (k+1) t ≤ n*C := by
  rw [layer, mul_sum]
  calc
    _ ≤ ∑ _i ∈ range n, C := by
      apply sum_le_sum
      intro i _
      simpa only [mul_pow,one_pow,one_mul,mul_assoc] using h i
    _ = n*C := by simp [nsmul_eq_mul]

lemma three_cost (h : Good t) (z : ∀ i j : ℕ,
    w t * (w (adv i (u t)) * w (adv j (u (adv i (u t))))) ≤ b) (n k : ℕ) :
    w t^n * layer n 1 (k+2) (u t) ≤ (n:ℝ)^(k+2) * b^n := by
  rw [show (n:ℝ)^(k+2) * b^n = n*(n*(b^n * (n:ℝ)^k)) by ring]
  refine peel n (k+1) _ _ _ fun i => peel n k _ _ _ fun j => ?_
  have e := h.branch.run i
  have f := e.branch.run j
  refine mul_le_mul ?_ (layer_max zero_le_one le_rfl _ _ f.branch)
    (layer_pos zero_le_one _ _ f.branch) ?_
  · refine pow_le_pow_left₀ ?_ ?_ _
    · exact mul_nonneg (mul_nonneg h.weight.1 e.weight.1) f.weight.1
    · rw [mul_assoc]
      exact z i j
  · exact pow_nonneg ((mul_nonneg h.weight.1
      (mul_nonneg e.weight.1 f.weight.1)).trans (z i j)) _

lemma five_cost (h : Good t) (n : ℕ) :
    w t^n * layer n 1 4 (u t) ≤ (n:ℝ)^4 * (a^2)^n := by
  let C := (92/100:ℝ)^n * ((n:ℝ)^2 * (85/100:ℝ)^n)
  have est : w t^n * layer n 1 4 (u t) ≤ n*(n*C) := by
    refine peel n 3 _ _ _ fun i => peel n 2 _ _ _ fun j => ?_
    have e := h.branch.run i
    have f := e.branch.run j
    rw [mul_pow (w t * _),mul_assoc]
    exact mul_le_mul (pow_le_pow_left₀ (mul_nonneg h.weight.1 e.weight.1) (pair_bound h i) n)
      (three_cost f (triple_bound f) n 0)
      (mul_nonneg (pow_nonneg f.weight.1 _) (layer_pos zero_le_one n 2 f.branch))
      (by positivity)
  refine est.trans ?_
  calc
    _ = (n:ℝ)^4 * (92/100 * (85/100:ℝ))^n := by unfold C; rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) (by rw [a_sq]; norm_num) n) (by positivity)

def boundary (n : ℕ) (d : ℝ) (k : ℕ) (t : ℝ) :=
  w t^n * test n d k (u t)

lemma boundary_high (h : Good t) (z : -(1/16) ≤ t) (n : ℕ) :
    boundary n 1 3 t ≤ boundary n 1 1 t + ((n:ℝ)^2 + (n:ℝ)^3)*(a^2)^n := by
  unfold boundary
  rw [test_step n 1 2, test_step n 1 1]
  rw [mul_add,mul_add,add_mul,add_assoc]
  exact add_le_add le_rfl (add_le_add (three_cost h (triple_near h z) n 0)
    (three_cost h (triple_near h z) n 1))

/- The boundary up to the second visit. For a run of i first
branches between visits, its height is an affine function of t. -/

def both (i : ℕ) (t : ℝ) := w t * w (adv i (u t))
def B (i : ℕ) := both i 0
def mainTerm (n : ℕ) := a^n + ∑ i ∈ range n, B i ^ n
def beta (j : ℕ) := a^2 + p^2 * q^(2*j+2)

lemma good0 : Good 0 := by
  constructor <;> linarith only [q_range.2]

lemma both_unit (h : Good t) (i : ℕ) : 0 ≤ both i t ∧ both i t ≤ 1 := by
  have b := (h.branch.run i).weight
  exact ⟨mul_nonneg h.weight.1 b.1, (mul_le_of_le_one_left b.1 h.weight.2).trans b.2⟩

lemma both_formula (h : Good t) (i : ℕ) :
    both i t = p^2 * (2*(2-t)-(-q)^i*q*(1+2*t)) := by
  calc
    _ = 2*p*w t - p*(-q)^i*(w t * u t) := by unfold both adv w; ring
    _ = _ := by rw [wu h]; unfold w; ring

lemma both_close (h : Good t) (i : ℕ) :
    |both i t - B i| ≤ |t| := by
  have z : |(-q)^i| ≤ 1 := by
    rw [abs_pow,abs_neg,abs_of_pos qpos]
    exact pow_le_one₀ qpos.le qlt.le
  have r : |(-q)^i * q| ≤ 1 := by
    rw [abs_mul,abs_of_pos qpos]
    exact (mul_le_of_le_one_left qpos.le z).trans qlt.le
  have f : |-(2/5:ℝ) * (1+(-q)^i*q)| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp r).1,(abs_le.mp r).2]
  rw [B,both_formula h,both_formula good0,p_sq,
      show 1/5 * (2*(2-t)-(-q)^i*q*(1+2*t)) -
        1/5 * (2*(2-(0:ℝ))-(-q)^i*q*(1+2*0)) =
        -(2/5:ℝ) * (1+(-q)^i*q)*t by ring, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) f

lemma pow_close {x y : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1)
    (y0 : 0 ≤ y) (y1 : y ≤ 1) (n : ℕ) :
    |x^n - y^n| ≤ n * |x-y| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ,show x^n*x-y^n*y = (x^n-y^n)*x + y^n*(x-y) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg x0,abs_of_nonneg (pow_nonneg y0 n),Nat.cast_succ,
        add_mul,one_mul]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) x1).trans ih)
      (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ y0 y1))

lemma boundary_one (n : ℕ) (d t : ℝ) :
    boundary n d 1 t = w t ^ n + ∑ i ∈ range n, d^(i+1) * both i t ^ n := by
  simp only [boundary,test,mul_add,mul_one,mul_sum,both,mul_pow]
  exact congrArg (_ + ·) (sum_congr rfl fun i _ => by ring)

lemma boundary_close (n : ℕ) (h : Good t) :
    |boundary n 1 1 t - mainTerm n| ≤ ((n:ℝ)+n^2)*|t| := by
  have c : |w t-a| ≤ |t| := by
    rw [w,a,show p*(2-t)-2*p = -p*t by ring,abs_mul,abs_neg,abs_of_pos ppos]
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith only [p_range.2])
  have u1 := (pow_close h.weight.1 h.weight.2 apos.le alt_one.le n).trans
      (mul_le_mul_of_nonneg_left c (Nat.cast_nonneg n))
  have u2 : |∑ i ∈ range n, (both i t ^ n - B i ^ n)| ≤ (n:ℝ)^2 * |t| := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _i ∈ range n, (n:ℝ) * |t| := by
        refine sum_le_sum fun i _ => ?_
        exact (pow_close (both_unit h i).1 (both_unit h i).2
          (both_unit good0 i).1 (both_unit good0 i).2 n).trans
          (mul_le_mul_of_nonneg_left (both_close h i) (Nat.cast_nonneg n))
      _ = _ := by simp [nsmul_eq_mul,sq,mul_assoc]
  rw [sum_sub_distrib] at u2
  simp only [boundary_one,one_pow,one_mul,mainTerm,add_sub_add_comm,add_mul]
  exact (abs_add_le _ _).trans (add_le_add u1 u2)

end

section

/- The odd gaps lead to a strictly decreasing sequence of bases.
The even gaps never exceed a². -/
variable {i j n : ℕ}

lemma B_even (j : ℕ) : B (2*j) ≤ a^2 := by
  rw [B,both_formula good0,a_sq,p_sq,pow_mul,neg_sq]
  have z := mul_nonneg (pow_nonneg (sq_nonneg q) j) qpos.le
  linarith only [z]

lemma B_odd (j : ℕ) : B (2*j+1) = beta j := by
  rw [B,both_formula good0,beta,pow_succ (-q),pow_mul,neg_sq,
      show 2*j+2 = 2*j+1+1 by omega,pow_succ q (2*j+1),pow_succ q (2*j),pow_mul q,
      a_sq,p_sq]
  ring

lemma beta_gt (j : ℕ) : a^2 < beta j :=
  lt_add_of_pos_right _ (mul_pos (pow_pos ppos _) (pow_pos qpos _))
lemma beta_pos (j : ℕ) : 0 < beta j := (sq_nonneg a).trans_lt (beta_gt j)
lemma beta_small (j : ℕ) : beta j ≤ a := by
  have h := pow_le_one₀ qpos.le qlt.le (n:=2*j)
  have b : q^(2*j+2) ≤ q^2 := by
    rw [pow_add]
    exact mul_le_of_le_one_left (sq_nonneg _) h
  rw [beta,p_sq,a_sq]
  unfold a
  linarith only [b,quad,q_range.2,p_range.1]

lemma beta_anti {j l : ℕ} (h : j < l) : beta l < beta j := by
  apply add_lt_add_right
  exact mul_lt_mul_of_pos_left
    (pow_lt_pow_right_of_lt_one₀ qpos qlt (by omega : 2*j+2 < 2*l+2)) (pow_pos ppos _)

lemma B_tail (h : 2*j ≤ i) : B i ≤ beta j := by
  have parity : i = 2*(i/2) ∨ i = 2*(i/2)+1 := by omega
  rcases parity with u | u
  · rw [u]
    exact (B_even _).trans (beta_gt _).le
  · rw [u,B_odd]
    rcases (show j = i/2 ∨ j < i/2 by omega) with r | r
    · rw [r]
    · exact (beta_anti r).le

lemma main_pos (n : ℕ) : 0 ≤ mainTerm n :=
  add_nonneg (pow_nonneg apos.le _)
    (sum_nonneg fun i _ => pow_nonneg (both_unit good0 i).1 _)

lemma main_bound (n : ℕ) : mainTerm n ≤ (1+(n:ℝ))*a^n := by
  rw [mainTerm,add_mul,one_mul]
  refine add_le_add le_rfl ?_
  calc
    _ ≤ ∑ _i ∈ range n, a^n := sum_le_sum fun i _ =>
      pow_le_pow_left₀ (both_unit good0 i).1
        ((B_tail (j:=0) (Nat.zero_le i)).trans (beta_small 0)) _
    _ = _ := by simp [nsmul_eq_mul]

def peaks (j n : ℕ) := a^n + ∑ i ∈ range j, beta i ^ n

lemma front_split (j n : ℕ) :
    (∑ i ∈ range (2*j), B i ^ n) =
      (∑ i ∈ range j, beta i ^ n) + ∑ i ∈ range j, B (2*i)^n := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 2*(j+1) = 2*j+1+1 by omega,sum_range_succ,sum_range_succ,ih,
        sum_range_succ,sum_range_succ,B_odd]
    ring

lemma main_near (h : 2*j ≤ n) :
    peaks j n ≤ mainTerm n ∧ mainTerm n ≤ peaks j n + (n:ℝ)*beta j ^ n := by
  have e : mainTerm n = peaks j n + ((∑ i ∈ range j, B (2*i)^n) +
      ∑ i ∈ range (n-2*j), B (2*j+i)^n) := by
    have u := sum_range_add (fun i => B i ^ n) (2*j) (n-2*j)
    rw [Nat.add_sub_of_le h,front_split] at u
    rw [mainTerm,u,peaks]; ring
  rw [e]
  constructor
  · exact le_add_of_nonneg_right (add_nonneg
      (sum_nonneg fun i _ => pow_nonneg (both_unit good0 _).1 _)
      (sum_nonneg fun i _ => pow_nonneg (both_unit good0 _).1 _))
  · refine add_le_add le_rfl ?_
    have v : (j:ℝ) + ↑(n-2*j) ≤ n := by exact_mod_cast (show j+(n-2*j) ≤ n by omega)
    calc
      _ ≤ (∑ _i ∈ range j, beta j ^ n) + ∑ _i ∈ range (n-2*j), beta j ^ n :=
        add_le_add (sum_le_sum fun i _ => pow_le_pow_left₀ (both_unit good0 _).1
          ((B_even i).trans (beta_gt j).le) n)
          (sum_le_sum fun i _ => pow_le_pow_left₀ (both_unit good0 _).1
            (B_tail (show 2*j ≤ 2*j+i by omega)) n)
      _ = ((j:ℝ)+↑(n-2*j))*beta j ^ n := by simp [nsmul_eq_mul,add_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right v (pow_nonneg (beta_pos _).le n)

/- A two-sided estimate for the transfer operator with explicit
polynomial prefactors. -/
variable {d : ℝ}

def slack (n : ℕ) := (10:ℝ) * n^4 * (a^2)^n

lemma slack_pos (n : ℕ) : 0 ≤ slack n := by unfold slack; positivity

lemma edge_err (n : ℕ) (h : Good t) :
    |boundary n 1 1 (adv n t) - mainTerm n| ≤
        ((n:ℝ)+(n:ℝ)^2)*(a^2)^n := by
  refine (boundary_close n (h.run n)).trans ?_
  have e : q ≤ a^2 := by linarith only [a_sq,q_range.2]
  exact mul_le_mul_of_nonneg_left ((h.contract n).trans (pow_le_pow_left₀ qpos.le e _))
    (by positivity)

lemma poly_top {x : ℝ} (h : 1 ≤ x) :
    x+x^2 + (x^2+x^3) + x^4 ≤ 10*x^4 := by
  linarith only [pow_le_pow_right₀ h (show 1 ≤ 4 by decide),
    pow_le_pow_right₀ h (show 2 ≤ 4 by decide),
    pow_le_pow_right₀ h (show 3 ≤ 4 by decide), pow_one x, sq_nonneg (x^2)]

lemma transfer_high (g : 3 ≤ n) (h : Good t) :
    P n (test n 1 4) t ≤ (1+mainTerm n+slack n) * test n 1 4 t := by
  have id := test_identity n 3 1 t
  simp only [one_mul,one_pow] at id
  have e := (abs_le.mp (edge_err n h)).2
  have b := boundary_high (h.run n) (h.short n g) n
  have z := five_cost h n
  have pol := mul_le_mul_of_nonneg_right
    (poly_top (show (1:ℝ) ≤ n by exact_mod_cast (by omega : 1 ≤ n)))
    (pow_nonneg (sq_nonneg a) n)
  have c := mul_le_mul_of_nonneg_left (test_one zero_le_one n 4 h)
    (add_nonneg (main_pos n) (slack_pos n))
  unfold boundary at e b
  unfold slack at c ⊢
  linarith only [id,e,b,z,pol,c]

def disc (n : ℕ) : ℝ := (1+mainTerm n)⁻¹

lemma disc_pos (n : ℕ) : 0 < disc n :=
  inv_pos.mpr (add_pos_of_pos_of_nonneg zero_lt_one (main_pos _))
lemma disc_le (n : ℕ) : disc n ≤ 1 :=
  inv_le_one_of_one_le₀ (le_add_of_nonneg_right (main_pos n))

lemma boundary_disc (hd : 0 ≤ d) (dd : d ≤ 1) (h : Good t) (n : ℕ) :
    d^n * boundary n 1 1 t ≤ boundary n d 1 t := by
  simp only [boundary_one, one_pow, one_mul, mul_add, mul_sum]
  refine add_le_add (mul_le_of_le_one_left (pow_nonneg h.weight.1 _) (pow_le_one₀ hd dd))
    (sum_le_sum fun i hi => ?_)
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one hd dd (mem_range.mp hi))
    (pow_nonneg (both_unit h i).1 _)

lemma disc_loss (n : ℕ) : 1 - 2*(n:ℝ)*mainTerm n ≤ disc n ^ (2*n) := by
  have h : (1+mainTerm n) * disc n = 1 :=
    mul_inv_cancel₀ (add_pos_of_pos_of_nonneg zero_lt_one (main_pos n)).ne'
  have s := mul_le_of_le_one_right (main_pos n) (disc_le n)
  have z : 1 - mainTerm n ≤ disc n := by linarith only [h,s]
  have r := (abs_le.mp (pow_close zero_le_one le_rfl (disc_pos n).le (disc_le n) (2*n))).2
  rw [one_pow, abs_of_nonneg (sub_nonneg.mpr (disc_le n))] at r
  push_cast at r
  linarith only [r,mul_le_mul_of_nonneg_left z (Nat.cast_nonneg (α:=ℝ) n)]

lemma main_sq_bound (n : ℕ) :
    (mainTerm n)^2 ≤ (1+(n:ℝ))^2 * (a^2)^n := by
  refine (pow_le_pow_left₀ (main_pos n) (main_bound n) 2).trans ?_
  rw [mul_pow,← pow_mul,← pow_mul,Nat.mul_comm n 2]

lemma poly_bottom {x : ℝ} (h : 1 ≤ x) :
    x+x^2 + 2*x*(1+x)^2 ≤ 10*x^4 := by
  linarith only [pow_le_pow_right₀ h (show 1 ≤ 4 by decide),
    pow_le_pow_right₀ h (show 2 ≤ 4 by decide),
    pow_le_pow_right₀ h (show 3 ≤ 4 by decide), pow_one x]

lemma boundary_low (g : 3 ≤ n) (h : Good t) :
    mainTerm n - slack n ≤ disc n ^ n * boundary n (disc n) 1 (adv n t) := by
  have h0 := (disc_pos n).le
  have h1 := disc_le n
  have e := (abs_le.mp (edge_err n h)).1
  have pol := mul_le_mul_of_nonneg_right
    (poly_bottom (show (1:ℝ) ≤ n by exact_mod_cast (by omega : 1 ≤ n)))
    (pow_nonneg (sq_nonneg a) n)
  have g0 := mul_le_mul_of_nonneg_right (disc_loss n) (main_pos n)
  have g1 := mul_le_mul_of_nonneg_left (main_sq_bound n)
    (show 0 ≤ 2*(n:ℝ) by positivity)
  have g2 := mul_le_mul_of_nonneg_left e (pow_nonneg h0 (2*n))
  have g3 := mul_le_of_le_one_left
    (show 0 ≤ ((n:ℝ)+(n:ℝ)^2)*(a^2)^n by positivity)
    (pow_le_one₀ h0 h1 (n:=2*n))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (boundary_disc h0 h1 (h.run n) n) (pow_nonneg h0 n))
  rw [← mul_assoc,← pow_add,← two_mul]
  unfold slack
  linarith only [g0,g1,g2,g3,pol]

lemma transfer_low (g : 3 ≤ n) (h : Good t) :
    (1+mainTerm n-slack n) * test n (disc n) 2 t ≤ P n (test n (disc n) 2) t := by
  have id := test_identity n 1 (disc n) t
  have hd := disc_pos n
  have z : 0 ≤ disc n * (w t^n * layer n (disc n) 2 (u t)) :=
    mul_nonneg hd.le (mul_nonneg (pow_nonneg h.weight.1 _) (layer_pos hd.le _ _ h.branch))
  have e := mul_le_mul_of_nonneg_left (boundary_low g h) hd.le
  have r := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (test_one hd.le n 2 h) (slack_pos n)) hd.le
  have hd' : disc n * (1+mainTerm n) = 1 :=
    inv_mul_cancel₀ (add_pos_of_pos_of_nonneg zero_lt_one (main_pos n)).ne'
  have f := congrArg (fun x => x * (test n (disc n) 2 t - 1)) hd'
  unfold boundary at e
  rw [pow_succ' (disc n) n] at id
  apply le_of_mul_le_mul_left _ hd
  linarith only [id,e,r,z,f]

end

section

/- From the scalar operator back to adjacent values. -/

def height (x y : ℝ) := φ*x+y
def coord (x y : ℝ) := (x-φ*y)/height x y

structure Ordered (x y : ℝ) : Prop where
  pos : 0 < y
  large : y ≤ x

variable {x y : ℝ}

lemma Ordered.xpos (h : Ordered x y) : 0 < x := h.pos.trans_le h.large
lemma Ordered.ht (h : Ordered x y) : 0 < height x y :=
  add_pos (mul_pos Real.goldenRatio_pos h.xpos) h.pos
lemma Ordered.coord_id (h : Ordered x y) : height x y * coord x y = x-φ*y :=
  mul_div_cancel₀ _ h.ht.ne'

lemma Ordered.state (h : Ordered x y) : Good (coord x y) := by
  constructor
  · apply (le_div_iff₀ h.ht).mpr
    have z := mul_nonneg (show 0 ≤ 3-φ by linarith only [Real.goldenRatio_lt_two])
      (sub_nonneg.mpr h.large)
    unfold q height
    linear_combination z - 2*x*Real.goldenRatio_sq
  · apply (div_le_iff₀ h.ht).mpr
    have z := mul_nonneg (show 0 ≤ 2*φ-1 by linarith only [Real.one_lt_goldenRatio]) h.pos.le
    unfold q height
    linear_combination z - x*Real.goldenRatio_sq

lemma htA (x y : ℝ) : height (x+y) x = φ * height x y := by
  unfold height
  linear_combination -x*Real.goldenRatio_sq

lemma Ordered.coordA (h : Ordered x y) :
    coord (x+y) x = -q * coord x y := by
  unfold coord
  rw [htA]
  have f := Real.goldenRatio_ne_zero
  have g := h.ht.ne'
  rw [← mul_div_assoc]
  apply (div_eq_div_iff (mul_ne_zero f g) g).mpr
  unfold q
  linear_combination (height x y) * (-x+(-1+φ)*y)*Real.goldenRatio_sq

lemma Ordered.htB (h : Ordered x y) :
    height (x+y) y = φ * height x y * w (coord x y) := by
  rw [w,show φ * height x y * (p * (2 - coord x y)) =
      φ * p * (2 * height x y - height x y * coord x y) by ring,h.coord_id]
  unfold height p
  linear_combination ((-4*φ*x+(-5-2*φ)*y)/5)*Real.goldenRatio_sq

lemma Ordered.coordB (h : Ordered x y) :
    coord (x+y) y = u (coord x y) := by
  have o : Ordered (x+y) y := ⟨h.pos,le_add_of_nonneg_left h.xpos.le⟩
  apply (div_eq_iff o.ht.ne').mpr
  rw [h.htB,show u (coord x y) * (φ * height x y * w (coord x y)) =
      φ * height x y * (w (coord x y) * u (coord x y)) by ring,wu h.state,
      show φ * height x y * (p*q*(1+2*coord x y)) =
        φ*p*q*(height x y + 2*(height x y*coord x y)) by ring,h.coord_id]
  unfold height p q
  linear_combination (((-5+φ+2*φ^2)*x+(-5+8*φ-4*φ^2)*y)/5)*Real.goldenRatio_sq

def sortedVal (n : ℕ) (f : ℝ → ℝ) (x y : ℝ) :=
  height x y ^ n * f (coord x y)
def val (n : ℕ) (f : ℝ → ℝ) (x y : ℝ) :=
  if y ≤ x then sortedVal n f x y else sortedVal n f y x

lemma val_comm (n : ℕ) (f : ℝ → ℝ) (x y : ℝ) :
    val n f x y = val n f y x := by
  unfold val
  rcases lt_trichotomy x y with u | u | u
  · rw [ite_eq_right u.not_ge,ite_eq_left u.le]
  · rw [u]
  · rw [ite_eq_left u.le,ite_eq_right u.not_ge]

lemma Ordered.children (h : Ordered x y) (n : ℕ) (f : ℝ → ℝ) :
    val n f x (x+y) + val n f (x+y) y =
      φ^n * height x y^n * P n f (coord x y) := by
  rw [val_comm n f x (x+y)]
  unfold val
  rw [ite_eq_left (le_add_of_nonneg_right h.pos.le),ite_eq_left (le_add_of_nonneg_left h.xpos.le)]
  unfold sortedVal
  rw [htA,h.coordA,h.htB,h.coordB]
  simp only [P,mul_pow]
  ring

end

section

variable {f : ℝ → ℝ} {n : ℕ} {C c : ℝ}

lemma as_ordered (hx : 0 < x) (hy : 0 < y) (n : ℕ) (f : ℝ → ℝ) :
    ∃ X Y, Ordered X Y ∧
      val n f x y = sortedVal n f X Y ∧
      x^n+y^n = X^n+Y^n ∧
      val n f x (x+y) + val n f (x+y) y =
        φ^n * height X Y ^ n * P n f (coord X Y) := by
  rcases le_total y x with h | h
  · exact ⟨x,y,⟨hy,h⟩,ite_eq_left h,rfl,(Ordered.mk hy h).children n f⟩
  · refine ⟨y,x,⟨hx,h⟩,?_,add_comm _ _,?_⟩
    · rw [val_comm]; exact ite_eq_left h
    · rw [← (Ordered.mk hx h).children n f, add_comm y x,
          val_comm n f y (x+y),val_comm n f (x+y) x,add_comm]

lemma val_bounds (hx : 0 < x) (hy : 0 < y)
    (b : ∀ t, Good t → 1 ≤ f t ∧ f t ≤ C) (n : ℕ) :
    x^n+y^n ≤ 2 * val n f x y ∧
    val n f x y ≤ ((φ+1)^n * C) * (x^n+y^n) := by
  obtain ⟨X,Y,h,l,r,_⟩ := as_ordered hx hy n f
  rw [l,r,sortedVal]
  have z := b _ h.state
  have hi : X ≤ height X Y := by
    have := mul_le_mul_of_nonneg_right Real.one_lt_goldenRatio.le h.xpos.le
    unfold height; linarith only [this,h.pos]
  have v := pow_le_pow_left₀ h.xpos.le hi n
  have a1 := pow_le_pow_left₀ h.pos.le h.large n
  have m := le_mul_of_one_le_right (pow_nonneg h.ht.le n) z.1
  constructor
  · linarith only [v,a1,m]
  · have w : height X Y ≤ (φ+1)*X := by unfold height; linarith only [h.large]
    have cp := zero_le_one.trans (z.1.trans z.2)
    calc
      _ ≤ ((φ+1)*X)^n * C := mul_le_mul (pow_le_pow_left₀ h.ht.le w n)
        z.2 (zero_le_one.trans z.1) (pow_nonneg (h.ht.le.trans w) n)
      _ = ((φ+1)^n * C) * X^n := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (pow_nonneg h.pos.le _))
        (mul_nonneg (pow_nonneg (add_nonneg Real.goldenRatio_pos.le zero_le_one) _) cp)

lemma val_upper (hx : 0 < x) (hy : 0 < y)
    (b : ∀ t, Good t → P n f t ≤ c * f t) :
    val n f x (x+y) + val n f (x+y) y ≤ (φ^n*c) * val n f x y := by
  obtain ⟨X,Y,h,l,_,r⟩ := as_ordered hx hy n f
  rw [r,l,sortedVal]
  apply le_trans (mul_le_mul_of_nonneg_left (b _ h.state)
    (mul_nonneg (pow_nonneg Real.goldenRatio_pos.le _) (pow_nonneg h.ht.le _)))
  exact le_of_eq (by ring)

lemma val_lower (hx : 0 < x) (hy : 0 < y)
    (b : ∀ t, Good t → c * f t ≤ P n f t) :
    (φ^n*c) * val n f x y ≤ val n f x (x+y) + val n f (x+y) y := by
  obtain ⟨X,Y,h,l,_,r⟩ := as_ordered hx hy n f
  rw [r,l,sortedVal]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (b _ h.state)
    (mul_nonneg (pow_nonneg Real.goldenRatio_pos.le _) (pow_nonneg h.ht.le _)))
  exact le_of_eq (by ring)

end

open Filter SternTree

def along (F : ℝ → ℝ → ℝ) (N : ℕ) := row F N 1 1

lemma along_mono {F G : ℝ → ℝ → ℝ}
    (h : ∀ x y, 0 < x → 0 < y → F x y ≤ G x y) (N : ℕ) :
    along F N ≤ along G N := row_mono h N zero_lt_one zero_lt_one

lemma along_step (F : ℝ → ℝ → ℝ) (N : ℕ) : along F (N+1) =
    along (fun x y => F x (x+y)+F (x+y) y) N := row_step F N 1 1

lemma along_scale (F : ℝ → ℝ → ℝ) (c : ℝ) (N : ℕ) :
    along (fun x y => c * F x y) N = c * along F N := row_scale F c N 1 1

variable {n : ℕ} {C c : ℝ} {f : ℝ → ℝ}

lemma row_bounds (b : ∀ t, Good t → 1 ≤ f t ∧ f t ≤ C) (n N : ℕ) :
    total n N ≤ 2*along (val n f) N ∧
    along (val n f) N ≤ ((φ+1)^n * C) * total n N := by
  have m := along_mono (F:=mass n) (G:=fun x y => 2*val n f x y)
    (fun _ _ hx hy => (val_bounds hx hy b n).1) N
  have j := along_mono (F:=val n f) (G:=fun x y => ((φ+1)^n*C)*mass n x y)
    (fun _ _ hx hy => (val_bounds hx hy b n).2) N
  rw [along_scale] at m j
  exact ⟨m,j⟩

lemma rows_up (b : ∀ t, Good t → P n f t ≤ c * f t) (hc : 0 ≤ c) (N : ℕ) :
    along (val n f) N ≤ (φ^n*c)^N * along (val n f) 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    have m := along_mono (F:=fun x y => val n f x (x+y) + val n f (x+y) y)
      (G:=fun x y => (φ^n*c)*val n f x y)
      (fun _ _ hx hy => val_upper hx hy b) N
    rw [along_scale] at m
    rw [along_step,pow_succ',mul_assoc]
    exact m.trans (mul_le_mul_of_nonneg_left ih (mul_nonneg (pow_nonneg Real.goldenRatio_pos.le _) hc))

lemma rows_down (b : ∀ t, Good t → c * f t ≤ P n f t) (hc : 0 ≤ c) (N : ℕ) :
    (φ^n*c)^N * along (val n f) 0 ≤ along (val n f) N := by
  induction N with
  | zero => simp
  | succ N ih =>
    have m := along_mono (F:=fun x y => (φ^n*c)*val n f x y)
      (G:=fun x y => val n f x (x+y) + val n f (x+y) y)
      (fun _ _ hx hy => val_lower hx hy b) N
    rw [along_scale] at m
    rw [along_step,pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih
      (mul_nonneg (pow_nonneg Real.goldenRatio_pos.le _) hc)).trans m

lemma operator_upper {c C : ℝ} {f : ℝ → ℝ}
    (hc : 0 < c) (b : ∀ t, Good t → 1 ≤ f t ∧ f t ≤ C)
    (h : ∀ t, Good t → P n f t ≤ c * f t) :
    2*rate n/φ^n ≤ c := by
  rw [div_le_iff₀ (pow_pos Real.goldenRatio_pos _),mul_comm c]
  apply PowerBrackets.pow_order (A:=1) (B:=2*along (val n f) 0)
    (mul_pos (pow_pos Real.goldenRatio_pos _) hc) zero_lt_one
  apply Eventually.of_forall
  intro i
  rw [mul_one]
  refine (total_estimate n i).1.trans ((row_bounds b n i).1.trans ?_)
  linarith only [rows_up h hc.le i]

lemma operator_lower {c C : ℝ} {f : ℝ → ℝ}
    (b : ∀ t, Good t → 1 ≤ f t ∧ f t ≤ C)
    (h : ∀ t, Good t → c * f t ≤ P n f t) :
    c ≤ 2*rate n/φ^n := by
  have pm := rate_pos n
  rcases le_total c 0 with hc | hc
  · exact hc.trans (div_nonneg (by positivity) (pow_nonneg Real.goldenRatio_pos.le _))
  rw [le_div_iff₀ (pow_pos Real.goldenRatio_pos _),mul_comm c]
  let K := (φ+1)^n*C
  have kc : 0 ≤ K := by
    have := Real.goldenRatio_pos
    have hC : 0 ≤ C := zero_le_one.trans (((b 0 good0).1.trans (b 0 good0).2))
    unfold K
    positivity
  apply PowerBrackets.pow_order (A:=along (val n f) 0) (B:=K*defect n) (by positivity)
    (by linarith only [total_pos n 0,(row_bounds b n 0).1])
  apply Eventually.of_forall
  intro i
  refine (rows_down h hc i).trans ((row_bounds b n i).2.trans ?_)
  exact (mul_le_mul_of_nonneg_left (total_estimate n i).2 kc).trans_eq (by ring)

lemma growth_bounds (hn : 3 ≤ n) :
    |2*rate n/φ^n - (1+mainTerm n)| ≤ slack n := by
  have upper := operator_upper (n:=n)
    (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg zero_lt_one (main_pos n)) (slack_pos n))
    (fun t h => ⟨test_one zero_le_one n 4 h,test_max zero_le_one le_rfl n 4 h⟩)
    (fun t h => transfer_high hn h)
  have lower := operator_lower (n:=n)
    (fun t h => ⟨test_one (disc_pos n).le n 2 h,test_max (disc_pos n).le (disc_le n) n 2 h⟩)
    (fun t h => transfer_low hn h)
  rw [abs_le]
  constructor <;> linarith only [upper,lower]

/-- A finite list of leading terms, followed by an exponentially
smaller error. The rate is the root limit defined on the tree. -/
lemma prefix_estimate
    (hn : 3 ≤ n) (j : ℕ) (hj : 2*j ≤ n) :
    |2*rate n/φ^n - (1+peaks j n)| ≤ 11*(n:ℝ)^4 * beta j ^ n := by
  have a1 := growth_bounds hn
  have b1 := main_near hj
  have l : (n:ℝ) ≤ (n:ℝ)^4 := by
    simpa only [pow_one] using pow_le_pow_right₀
      (show (1:ℝ) ≤ n by exact_mod_cast (show 1 ≤ n by omega))
      (show 1 ≤ 4 by decide)
  have c := mul_le_mul_of_nonneg_right l (pow_nonneg (beta_pos j).le n)
  have v : slack n ≤ 10*(n:ℝ)^4 * beta j ^ n :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg a) (beta_gt j).le _)
      (by positivity)
  have z := mul_nonneg (pow_nonneg (Nat.cast_nonneg (α:=ℝ) n) 4)
    (pow_nonneg (beta_pos j).le n)
  rw [abs_le] at a1 ⊢
  constructor <;> linarith only [a1.1,a1.2,b1.1,b1.2,c,v,z]

lemma exponential_bound {b r : ℝ} (hb : 0 < b) (h : b < r) :
    ∀ᶠ n : ℕ in atTop, 11*(n:ℝ)^4 * b ^ n ≤ r ^ n := by
  have hr := hb.trans h
  have lim := tendsto_pow_const_mul_const_pow_of_lt_one 4
    (div_nonneg hb.le hr.le) ((div_lt_one hr).mpr h)
  filter_upwards [lim.eventually (Iio_mem_nhds (show (0:ℝ)<1/11 by norm_num))] with n e
  have w : (n:ℝ)^4 * (b/r)^n < 1/11 := e
  rw [div_pow,← mul_div_assoc,div_lt_iff₀ (pow_pos hr _)] at w
  linarith only [w]

lemma asymptotic_peaks
    (j : ℕ) {r : ℝ} (h : beta j < r) :
    ∀ᶠ n : ℕ in atTop, |2*rate n/φ^n - (1+peaks j n)| ≤ r^n := by
  filter_upwards [eventually_ge_atTop 3,eventually_ge_atTop (2*j),
    exponential_bound (beta_pos _) h] with n hn hj last
  exact (prefix_estimate hn j hj).trans last

/-- The leading bases in decreasing order, numbered from zero. -/
def base : ℕ → ℝ
  | 0 => 1
  | 1 => a
  | i+2 => beta i

lemma base_bounds (j i : ℕ) (hi : i ∈ range (j+3)) :
    beta j ≤ base i ∧ base i ≤ 1 := by
  have s := beta_small j
  match i with
  | 0 => exact ⟨s.trans alt_one.le,le_rfl⟩
  | 1 => exact ⟨s,alt_one.le⟩
  | l+2 =>
    have h := mem_range.mp hi
    have f : l ≤ j := by omega
    refine ⟨?_,(beta_small l).trans alt_one.le⟩
    change beta j ≤ beta l
    rcases f.eq_or_lt with e | e
    · rw [e]
    · exact (beta_anti e).le

lemma base_sum (j n : ℕ) :
    (∑ i ∈ range (j+2), base i ^ n) = 1 + peaks j n := by
  rw [sum_range_succ',sum_range_succ']
  simp only [base,one_pow,peaks]
  ring

lemma progression_sum (j d e m : ℕ) (γ : ℝ) :
    (∑ i ∈ range (j+2), (base i * γ)^e * ((base i * γ)^d)^m) =
      (1 + peaks j (d*m+e)) * γ^(d*m+e) := by
  rw [← base_sum,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [← pow_mul,mul_comm,← pow_add,mul_pow]

open MomentSeparation

/-- No bounded test law can reproduce even an eventual arithmetic
subsequence of the normalised rates, contracted by any positive
scale at most one. -/
theorem no_bounded_progression {F : (ℝ → ℝ) → ℝ} (law : TestLaw F)
    {C : ℝ} (bound : ∀ k m, |F (probe k 0 m)| ≤ C)
    {γ : ℝ} (gp : 0 < γ) (gu : γ ≤ 1) {d : ℕ} (hd : 0 < d) (e : ℕ)
    (mom : ∀ᶠ m : ℕ in atTop,
      F (monoPow m) = 2*rate (d*m+e)/φ^(d*m+e) * γ^(d*m+e)) : False := by
  have u : 0 < (a^2*γ)^e := pow_pos (mul_pos (pow_pos apos _) gp) _
  obtain ⟨j,hj⟩ := exists_nat_gt (C/(a^2*γ)^e)
  obtain ⟨r,lo,hi⟩ := exists_between (beta_anti (show j < j+1 by omega))
  have hr := (beta_pos _).trans lo
  have h1 := (beta_small j).trans alt_one.le
  have r0 := mul_pos hr gp
  have b0 := mul_pos (beta_pos j) gp
  have b1 := (mul_le_of_le_one_left gp.le h1).trans gu
  have rg := mul_lt_mul_of_pos_right hi gp
  have mem : ∀ i ∈ range (j+3),
      (beta j * γ)^d ≤ (base i * γ)^d ∧ (base i * γ)^d ≤ 1 := by
    intro i h
    obtain ⟨l,v⟩ := base_bounds j i h
    have t := mul_le_mul_of_nonneg_right l gp.le
    exact ⟨pow_le_pow_left₀ b0.le t d,
      pow_le_one₀ (b0.le.trans t) ((mul_le_of_le_one_left gp.le v).trans gu)⟩
  have ev : ∀ᶠ m : ℕ in atTop, |F (monoPow m) -
      ∑ i ∈ range (j+3), (base i * γ)^e * ((base i * γ)^d)^m| ≤ ((r*γ)^d)^m := by
    obtain ⟨N,h⟩ := eventually_atTop.mp (asymptotic_peaks (j+1) lo)
    filter_upwards [mom,eventually_ge_atTop N] with m a1 a2
    rw [a1,progression_sum (j+1),← pow_mul,← sub_mul,abs_mul,abs_of_pos (pow_pos gp _)]
    have t : N ≤ d*m+e :=
      a2.trans ((Nat.le_mul_of_pos_left _ hd).trans (Nat.le_add_right _ _))
    have v := mul_le_mul_of_nonneg_right (h _ t) (pow_nonneg gp.le (d*m+e))
    rw [← mul_pow] at v
    exact v.trans (pow_le_pow_of_le_one r0.le (rg.le.trans b1) (Nat.le_add_right _ _))
  have gap := pow_lt_pow_left₀ rg r0.le hd.ne'
  have top := weight_bound (w:=fun i => (base i * γ)^e) (z:=fun i => (base i * γ)^d)
    law bound (pow_nonneg r0.le d) gap (pow_le_one₀ b0.le b1) mem ev
  have low : (j:ℝ) * (a^2*γ)^e ≤ ∑ i ∈ range (j+3), (base i * γ)^e := by
    calc
      _ ≤ ((j+3:ℕ):ℝ) * (a^2*γ)^e :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right j 3) u.le
      _ = ∑ _i ∈ range (j+3), (a^2*γ)^e := by simp only [sum_const,card_range,nsmul_eq_mul]
      _ ≤ _ := sum_le_sum fun i h =>
        pow_le_pow_left₀ (mul_nonneg (sq_nonneg a) gp.le)
          (mul_le_mul_of_nonneg_right ((beta_gt j).le.trans (base_bounds j i h).1) gp.le) e
  exact ((div_lt_iff₀ u).mp hj).not_ge (low.trans ((le_abs_self _).trans top))

open MeasureTheory

variable {X : Type*} [MeasurableSpace X] {T : X → ℝ}

/-- Restrict to even steps so the argument of each test lies in
[0,1] even when the scaled observable T can be negative. -/
def sample (T : X → ℝ) (d e : ℕ) (f : ℝ → ℝ) (x : X) :=
  (T x)^e * f ((T x)^(d*2))

def sampleEval (ν : SignedMeasure X) (T : X → ℝ) (d e : ℕ) (f : ℝ → ℝ) :=
  2 * ∫ᵛ x, sample T d e f x ∂<•ν

omit [MeasurableSpace X] in
lemma sample_abs (d e : ℕ) (f : ℝ → ℝ) {x : X} (h : |T x| ≤ 1) :
    (T x)^(d*2) ∈ Set.Icc (0:ℝ) 1 ∧
    ‖sample T d e f x‖ ≤ |f ((T x)^(d*2))| := by
  have p : 0 ≤ (T x)^(d*2) := by rw [pow_mul]; exact sq_nonneg _
  have q : (T x)^(d*2) ≤ 1 := by
    rw [← abs_of_nonneg p,abs_pow]
    exact pow_le_one₀ (abs_nonneg _) h
  refine ⟨⟨p,q⟩,?_⟩
  rw [Real.norm_eq_abs,sample,abs_mul,abs_pow]
  exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) h)

lemma sample_integrable (ν : SignedMeasure X) (ht : Measurable T)
    (hb : ∀ᵐ x : X ∂ν.variation, |T x| ≤ 1)
    (d e : ℕ) {f : ℝ → ℝ} (hf : Continuous f) :
    ν.Integrable (sample T d e f) := by
  let : IsFiniteMeasure ν.variation := by
    rw [← ν.totalVariation_eq_variation]
    infer_instance
  obtain ⟨M,hM⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).bddAbove_image hf.abs.continuousOn
  have h : Measurable (sample T d e f) :=
    (ht.pow_const e).mul (hf.measurable.comp (ht.pow_const (d*2)))
  refine (integrable_const M).mono' h.aestronglyMeasurable ?_
  filter_upwards [hb] with x a
  obtain ⟨l,v⟩ := sample_abs d e f a
  exact v.trans (hM ⟨_,l,rfl⟩)

lemma sample_law (ν : SignedMeasure X) (ht : Measurable T)
    (hb : ∀ᵐ x : X ∂ν.variation, |T x| ≤ 1)
    (d e : ℕ) : TestLaw (sampleEval ν T d e) where
  zero k i := by simp [sampleEval,sample,probe]
  step k i m := by
    have b := sample_integrable ν ht hb d e
      (show Continuous (monoPow (i+k)) from continuous_id.pow _)
    have c := sample_integrable ν ht hb d e (continuous_test k i m)
    have g := sample_integrable ν ht hb d e (continuous_test k (i+k) m)
    have p : sample T d e (probe k i (m+1)) = fun x =>
        sample T d e (monoPow (i+k)) x + sample T d e (probe k i m) x
          - sample T d e (probe k (i+k) m) x := by
      funext x
      simp only [sample,probe_step,mul_sub,mul_add]
    have s : ν.Integrable (fun x =>
        sample T d e (monoPow (i+k)) x + sample T d e (probe k i m) x) := b.add c
    unfold sampleEval
    rw [p, VectorMeasure.integral_fun_sub s g, VectorMeasure.integral_fun_add b c]
    ring

lemma sample_bound (ν : SignedMeasure X)
    (hb : ∀ᵐ x : X ∂ν.variation, |T x| ≤ 1) (d e k m : ℕ) :
    |sampleEval ν T d e (probe k 0 m)| ≤ 2*ν.totalVariation.real Set.univ := by
  let : IsFiniteMeasure ν.variation := by
    rw [← ν.totalVariation_eq_variation]
    infer_instance
  let B : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := (ContinuousLinearMap.lsmul ℝ ℝ).flip
  have nb : ‖B‖ = 1 := by
    unfold B
    rw [ContinuousLinearMap.opNorm_flip,ContinuousLinearMap.opNorm_lsmul]
  have h : ∀ᵐ x : X ∂ν.variation, ‖sample T d e (probe k 0 m) x‖ ≤ 1 := by
    filter_upwards [hb] with x a
    obtain ⟨l,v⟩ := sample_abs d e (probe k 0 m) a
    have b := probe_unit l.1 l.2 k m
    exact v.trans ((abs_of_nonneg b.1).trans_le b.2)
  have v := VectorMeasure.norm_integral_le_of_norm_le_const (μ:=ν) (B:=B)
    (f:=sample T d e (probe k 0 m)) h
  rw [Real.norm_eq_abs,nb,one_mul,one_mul] at v
  rw [sampleEval, abs_mul, abs_of_pos (show (0:ℝ)<2 by norm_num),ν.totalVariation_eq_variation]
  exact mul_le_mul_of_nonneg_left v (by norm_num)

lemma sample_mono (ν : SignedMeasure X) (T : X → ℝ) (R : ℝ) (d e i : ℕ) :
    sampleEval ν (fun x => T x/R) d e (monoPow i) =
      2*(∫ᵛ x, T x ^ (d*2*i+e) ∂<•ν) / R^(d*2*i+e) := by
  let B : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := (ContinuousLinearMap.lsmul ℝ ℝ).flip
  have u := VectorMeasure.integral_fun_smul ν B (R^(d*2*i+e))⁻¹ (fun x => T x ^ (d*2*i+e))
  simp only [smul_eq_mul] at u
  have p : sample (fun x => T x/R) d e (monoPow i) =
      fun x => (R^(d*2*i+e))⁻¹ * T x ^ (d*2*i+e) := by
    funext x
    simp only [sample,monoPow,← pow_mul]
    rw [mul_comm,← pow_add,div_pow,div_eq_mul_inv,mul_comm]
  rw [sampleEval,p,u,div_eq_mul_inv]
  ring

/-- Arbitrarily large bounded support is allowed. Even if only the
moments on one arithmetic progression are prescribed from some point
on, no essentially bounded measurable real observable and finite
signed measure have these moments. -/
theorem no_signed_progression (ν : SignedMeasure X) (ht : Measurable T)
    {B : ℝ} (hb : ∀ᵐ x : X ∂ν.variation, |T x| ≤ B) {d : ℕ} (hd : 0 < d) (e : ℕ) :
    ¬ ∀ᶠ m : ℕ in atTop, (∫ᵛ x, T x ^ (d*m+e) ∂<•ν) = rate (d*m+e) := by
  intro mom
  let R := max B φ
  have r : φ ≤ R := le_max_right B φ
  have p := Real.goldenRatio_pos.trans_le r
  have h : ∀ᵐ x : X ∂ν.variation, |T x / R| ≤ 1 := by
    filter_upwards [hb] with x b
    rw [abs_div,abs_of_pos p]
    exact (div_le_one p).mpr (b.trans (le_max_left _ _))
  apply no_bounded_progression (sample_law ν (ht.div_const R) h d e)
    (sample_bound ν h d e) (div_pos Real.goldenRatio_pos p) ((div_le_one p).mpr r)
    (Nat.mul_pos hd (by decide : 0 < 2)) e
  obtain ⟨N,w⟩ := eventually_atTop.mp mom
  filter_upwards [eventually_ge_atTop N] with i hi
  have z := w (2*i) (hi.trans (Nat.le_mul_of_pos_left _ (by decide)))
  rw [← Nat.mul_assoc] at z
  rw [sample_mono,z,div_pow φ R,← mul_div_assoc,div_mul_cancel₀ _ (pow_pos Real.goldenRatio_pos _).ne']

/-- The same impossibility in terms of the defining asymptotic
equivalence, for every initial pair in the nonnegative quadrant
other than the origin. -/
theorem no_asymptotic_progression (ν : SignedMeasure X) (ht : Measurable T)
    {B : ℝ} (hb : ∀ᵐ x : X ∂ν.variation, |T x| ≤ B) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hp : 0 < x+y) {d : ℕ} (hd : 0 < d) (e : ℕ) :
    ¬ ∀ᶠ m : ℕ in atTop,
      AsymptoticRate x y (d*m+e) (∫ᵛ t, T t ^ (d*m+e) ∂<•ν) := by
  intro h
  exact no_signed_progression ν ht hb hd e (h.mono fun _ a => rate_eq hx hy hp a)

end SternPressure
end
