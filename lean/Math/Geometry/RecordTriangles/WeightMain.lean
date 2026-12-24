module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.WeightTransfer
public import Math.Geometry.RecordTriangles.RangeBridge
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Normalizing the main term

Here the letter A can be any monotone function satisfying the area
bounds of the paper. Its values away from split indices can be defined
by erasing all nonsplit primes.
-/

@[expose] public section
namespace LatticeTriangles.Weight
open Finset
open ArithmeticFunction
open scoped ArithmeticFunction.sigma

set_option autoImplicit false

open Real
open LatticeDivisors

variable {A : ℕ → ℝ} {n : ℕ}

/-- A union of rotated unit squares has normalized area between
one and the normalized area of their common circumscribed disk.
These inequalities and monotonicity are the only inputs used here. -/
def Admissible (A : ℕ → ℝ) : Prop :=
  (∀ n, 0 < n → 1 ≤ A n ∧ A n ≤ π / ((2:ℕ):ℝ)) ∧
    ∀ m n, 0 < n → m ∣ n → A m ≤ A n

noncomputable def zetaTwo : ℝ := π^2/6

theorem zeta_bounds : 0 < zetaTwo ∧ zetaTwo < 5/3 := by
  have h := pi_lt_d4
  have h₀ := pi_pos
  unfold zetaTwo
  constructor
  · positivity
  · nlinarith

theorem Admissible.bounds (ha : Admissible A) : AreaBounds A := by
  exact ⟨fun d hd => ⟨(ha.1 d hd).1,le_trans (ha.1 d hd).2 (by norm_num; linarith only [pi_lt_d4])⟩,
    ha.2⟩

theorem average_range (ha : Admissible A) (hn : 0 < n) :
    1 ≤ average A n ∧ average A n ≤ π / ((2:ℕ):ℝ) := by
  refine ⟨(average_bounds ha.bounds hn).1,?_⟩
  rw [average,div_le_iff₀ (by positivity : (0:ℝ) < n),mul_comm,← totient_total n,
    sum_mul,weightedSum]
  exact sum_le_sum fun d hd =>
    mul_le_mul_of_nonneg_left (ha.1 d (Nat.pos_of_mem_divisors hd)).2 (by positivity)

theorem lower (ha : Admissible A) (hn : 0 < n) :
    9/10 < mainWeight A zetaTwo n := by
  rw [mainWeight,lt_div_iff₀ zeta_bounds.1]
  linarith only [zeta_bounds.2,W_even ha.bounds hn]

/-- Extract an earlier multiple of six with at least six percent gain
from the exact integer witness, before estimating any error terms. -/
theorem gain (ha : Admissible A) (hn : 0 < n) (hw : Witness n) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ 6 ∣ m ∧
      53*(n:ℝ)^2*W A (2*n) ≤ 50*(m:ℝ)^2*W A (2*m) := by
  obtain ⟨b,s,v,u,k,rfl,hb,hs,hv,hk,hks,hu,hd,hc,h6,hB,hnum⟩ := hw
  have hm : 0 < b*k*v := mul_pos (mul_pos hb hk) hv
  refine ⟨b*k*v,hm,mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hks hb) hv,h6,?_⟩
  have hr := replacement ha.bounds zero_lt_one hb hs hv hk hu hd hc
  simp only [mainWeight,div_one] at hr
  have hu₀ := (nonsplit_choices hu).1
  have hcost : 53*(s:ℝ)*u*S (b*s) ≤ 50*(k:ℝ)^2*S (b*u) := by exact_mod_cast hnum
  have hpn := W_pos ha.bounds (show 0 < 2*(b*s*v) by omega)
  push_cast
  exact OMA.R_oeis_a372916_R1_H2_R1.scale_gain _ _ _ _ _ _ _ _ _
    (by positivity) (by positivity) (by positivity) hpn.le hcost hr

end LatticeTriangles.Weight
