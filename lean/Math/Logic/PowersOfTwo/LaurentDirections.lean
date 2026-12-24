module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Logic.PowersOfTwo.IntegerBinary
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.Algebra.Polynomial.Eval.Coeff

/-!
# Laurent powers of one transcendental number

For each finite set of exponents, shift all of them by the same integer
to obtain a polynomial with distinct degrees.
-/

@[expose] public section
noncomputable section
namespace MonoidTrace
open FirstOrder FirstOrder.Language OMA.S_mo_484017
set_option autoImplicit false

variable {ι κ : Type} {D : Submonoid ℂ}

open Polynomial

theorem laurent_independent {t : ℂ} (ht : Transcendental ℚ t) :
    LinearIndependent ℚ (fun i : ℤ => t ^ i) := by
  rw [linearIndependent_iff']
  intro s g h i hi
  obtain ⟨k,hk⟩ := Binary.shift s
  let n := Binary.liftIndex k
  let p : ℚ[X] := ∑ j ∈ s, monomial (n j) (g j)
  have hz : aeval t p = 0 := by
    have a : aeval t p = (∑ j ∈ s, g j • t ^ j) * t ^ k := by
      rw [Finset.sum_mul]
      unfold p
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j hj
      unfold n
      rw [aeval_monomial,← zpow_natCast,Binary.liftIndex,
        Int.toNat_of_nonneg (hk j hj),zpow_add₀ ht.ne_zero,Algebra.smul_def,mul_assoc]
    rw [a,h,zero_mul]
  have hp : p = 0 := transcendental_iff.mp ht p hz
  have hc : p.coeff (n i) = g i := by
    unfold p
    rw [finsetSum_coeff,Finset.sum_eq_single_of_mem i hi,coeff_monomial,ite_eq_left rfl]
    intro j hj hji
    rw [coeff_monomial,ite_eq_right (fun e => hji (Binary.lift_inj hk hj hi e))]
  rw [← hc,hp,coeff_zero]

end MonoidTrace
end
