module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.LobeTriangles.FixedExponent
public import Math.Geometry.LobeTriangles.Precision48

/-!
# Bounds for the polynomial integrals

Pascal's identity gives upper and lower polynomials without a
monotonicity assumption on the first binomial coefficients. The
quantities below also bound the integrals for the scaled tail.
-/
@[expose] public section
noncomputable section
namespace Lobe.Fixed.IntegerOpt
open Set Real MeasureTheory
open scoped Interval

def part (n m : ℕ) (u : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (m+1), (n.choose i : ℝ)*(-u)^i

lemma part_zero (n : ℕ) (u : ℝ) : part n 0 u = 1 := by simp [part]

lemma part_start (m : ℕ) (u : ℝ) : part 0 m u = 1 := by
  simp [part, Finset.sum_range_succ']

lemma part_succ (n m : ℕ) (u : ℝ) :
    part (n+1) (m+1) u = part n (m+1) u - u*part n m u := by
  unfold part
  rw [Finset.sum_range_succ', Finset.sum_range_succ' (fun i => (n.choose i : ℝ)*(-u)^i) (m+1)]
  simp only [Nat.choose_succ_succ,Nat.cast_add,add_mul,Finset.sum_add_distrib,Finset.mul_sum,
    Nat.choose_zero_right,Nat.cast_one,pow_zero,one_mul]
  have he (i : ℕ) : (n.choose i:ℝ)*(-u)^(i+1) = -(u*((n.choose i:ℝ)*(-u)^i)) := by
    rw [pow_succ]
    ring
  simp_rw [he,Finset.sum_neg_distrib]
  rw [add_assoc,sub_eq_neg_add]

lemma alternating {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (n m : ℕ) :
    0 ≤ (-1:ℝ)^m * (part n m u - (1-u)^n) := by
  induction n generalizing m with
  | zero => simp [part_start]
  | succ n ih =>
    cases m with
    | zero => simp only [part_zero,pow_zero,one_mul,sub_nonneg]
              exact pow_le_one₀ (sub_nonneg.mpr hu.2) (sub_le_self _ hu.1)
    | succ m =>
      rw [part_succ,pow_succ (1-u)]
      have h := ih (m+1)
      rw [pow_succ (-1)] at h ⊢
      linarith only [h,mul_nonneg hu.1 (ih m)]

open Lobe.Dual.Profile (even_int)

def integral (n j : ℕ) (a b : ℝ) : ℝ :=
  ∫ x in (-1:ℝ)..1, x^(2*j) * cap n a b x

def factor (k : ℕ) (a : ℝ) : ℝ :=
  2/↑(2*k+1) - a*(2/↑(2*(k+1)+1))

def total (n m j : ℕ) (a b : ℝ) :=
  ∑ i ∈ Finset.range (m+1), ((n.choose i:ℝ)*(-b)^i)*factor (j+i) a

def trunk (n m j : ℕ) (a b x : ℝ) :=
  x^(2*j)*(1-a*x^2)*part n m (b*x^2)

def leaf (n i j : ℕ) (a b x : ℝ) :=
  ((n.choose i : ℝ)*(-b)^i) * (x^(2*(j+i))-a*x^(2*(j+i+1)))

lemma leaf_int (n i j : ℕ) (a b : ℝ) :
    (∫ x in (-1:ℝ)..1, leaf n i j a b x) = ((n.choose i:ℝ)*(-b)^i)*factor (j+i) a := by
  unfold leaf factor
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub,
    intervalIntegral.integral_const_mul,even_int,even_int]
  · exact Continuous.intervalIntegrable (by fun_prop) _ _
  exact Continuous.intervalIntegrable (by fun_prop) _ _

lemma as_sum (n m j : ℕ) (a b x : ℝ) :
    trunk n m j a b x = ∑ i ∈ Finset.range (m+1), leaf n i j a b x := by
  rw [trunk,part,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [leaf,← neg_mul,mul_pow,pow_mul,mul_add,pow_add]
  ring

lemma trunk_int (n m j : ℕ) (a b : ℝ) :
    (∫ x in (-1:ℝ)..1, trunk n m j a b x) = total n m j a b := by
  simp_rw [as_sum]
  rw [intervalIntegral.integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ => leaf_int n i j a b
  intro i _
  exact Continuous.intervalIntegrable (by unfold leaf;fun_prop) _ _

lemma signed_error (n m j : ℕ) {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1)
    (hb : b ∈ Icc (0:ℝ) 1) :
    0 ≤ (-1:ℝ)^m * (total n m j a b - integral n j a b) := by
  have hi : IntervalIntegrable (trunk n m j a b) volume (-1) 1 :=
    Continuous.intervalIntegrable (by unfold trunk part; fun_prop) _ _
  have hk : IntervalIntegrable (fun x : ℝ => x^(2*j)*cap n a b x) volume (-1) 1 :=
    Continuous.intervalIntegrable (by unfold cap; fun_prop) _ _
  rw [← trunk_int,integral,← intervalIntegral.integral_sub hi hk,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_nonneg (by norm_num)
  intro x hx
  have hs : x^2 ≤ 1 := by nlinarith [hx.1,hx.2]
  have hu : b*x^2 ∈ Icc (0:ℝ) 1 :=
    ⟨mul_nonneg hb.1 (sq_nonneg _),(mul_le_of_le_one_right hb.1 hs).trans hb.2⟩
  have hp : 0 ≤ x^(2*j)*(1-a*x^2) := by
    rw [pow_mul]
    exact mul_nonneg (pow_nonneg (sq_nonneg _) _) (sub_nonneg.mpr
      ((mul_le_of_le_one_right ha.1 hs).trans ha.2))
  unfold trunk cap
  linear_combination mul_nonneg hp (alternating hu n m)

lemma lower (n j : ℕ) {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    total n 43 j a b ≤ integral n j a b := by
  have h := signed_error n 43 j ha hb
  norm_num at h
  linarith

lemma upper (n j : ℕ) {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    integral n j a b ≤ total n 44 j a b := by
  have h := signed_error n 44 j ha hb
  norm_num at h
  linarith

open Lobe.Dual

def sqPow (x : V) (n : ℕ) : {v : V // v.v = x.v^n} :=
  Nat.binaryRec (motive := fun i => {v : V // v.v = x.v^i})
    ⟨1,by simp⟩
    (fun b k r => by
      obtain ⟨v,hv⟩ := r
      cases b
      · exact ⟨v*v,by simp only [V.mul_v,hv,Nat.bit_false,two_mul,pow_add]⟩
      · exact ⟨v*v*x,by rw [V.mul_v,V.mul_v,hv,Nat.bit_true,pow_succ,two_mul,pow_add]⟩) n

def power (x : V) (n : ℕ) := (sqPow x n).1
@[simp] lemma power_v (x : V) (n : ℕ) : (power x n).v = x.v^n := (sqPow x n).2

def coeff (n : ℕ) (b : V) : ℕ → V
  | 0 => 1
  | i+1 => (coeff n b i * (V.num (n-i) * (-b))).shrink (i+1)

lemma coeff_v (n : ℕ) (b : V) (i : ℕ) : (coeff n b i).v = (n.choose i : ℝ)*(-b.v)^i := by
  induction i with
  | zero => simp [coeff]
  | succ i ih =>
    rw [coeff,V.shrink_v,V.mul_v,V.mul_v,V.neg_v,V.num_v,ih,pow_succ]
    have he : (n.choose (i+1):ℝ)*((i+1:ℕ):ℝ) = (n.choose i:ℝ)*↑(n-i) := by
      exact_mod_cast Nat.choose_succ_right_eq n i
    rw [div_eq_iff (by positivity : ((i+1:ℕ):ℝ) ≠ 0)]
    linear_combination - ((-b.v)^i*(-b.v))*he

def boundV (n m j : ℕ) (a b : V) :=
  V.sum (fun i => coeff n b i *
    ((2:V).shrink (2*(j+i)+1) - a*(2:V).shrink (2*(j+i+1)+1))) (m+1)

lemma boundV_v (n m j : ℕ) (a b : V) :
    (boundV n m j a b).v = total n m j a.v b.v := by
  simp only [boundV,total,factor,V.sum_v,V.mul_v,coeff_v,V.sub_v,V.shrink_v,V.v2]

end Lobe.Fixed.IntegerOpt
end
