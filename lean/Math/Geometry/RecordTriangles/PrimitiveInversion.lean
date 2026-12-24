module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.PrimitiveWindow
public import Math.Geometry.RecordTriangles.PrimitiveError

/-!
# The exact inversion for quarter counts
-/

@[expose] public section
namespace LatticeTriangles.Primitive

open Finset Real ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
set_option autoImplicit false

variable {q : ℝ × ℝ → ℝ} {R : ℝ}

theorem indicator {z : ℤ × ℤ} (hz : z ∈ nonzeroPoints q R) :
    (∑ i ∈ Icc 1 ⌊√2 * R⌋₊, if i ∣ z.1.gcd z.2 then (μ i:ℝ) else 0) =
      if z.1.gcd z.2 = 1 then 1 else 0 := by
  have hn : z.1.gcd z.2 ≠ 0 := fun h => (mem_erase.mp hz).1 <|
    Prod.ext (Int.gcd_eq_zero_iff.mp h).1 (Int.gcd_eq_zero_iff.mp h).2
  have hf : (Icc 1 ⌊√2 * R⌋₊).filter (fun i => i ∣ z.1.gcd z.2) =
      (z.1.gcd z.2).divisors := by
    ext i
    rw [mem_filter,mem_Icc,Nat.mem_divisors]
    exact ⟨fun h => ⟨h.2,hn⟩,fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 (Nat.pos_of_ne_zero hn),
      gcd_le hz h.1⟩,h.1⟩⟩
  rw [← sum_filter,hf]
  have h := congrArg (fun f : ArithmeticFunction ℝ => f (z.1.gcd z.2))
    (coe_moebius_mul_coe_zeta (R := ℝ))
  simpa only [coe_mul_zeta_apply,intCoe_apply,one_apply] using h

theorem inversion (hq : Gauge q) (R : ℝ) :
    primitiveCount q R = estimate (latticeCount q) R := by
  let T := nonzeroPoints q R
  let b := Icc 1 ⌊√2 * R⌋₊
  have h (i : ℕ) (hi : i ∈ b) :
      (μ i:ℝ) * latticeCount q (R/i) =
      (∑ z ∈ T, if i ∣ z.1.gcd z.2 then (μ i:ℝ) else 0) / 4 := by
    have hi' : 0 < i := (mem_Icc.mp hi).1
    rw [latticeCount,multiple_count hq R hi',← sum_filter,sum_const,nsmul_eq_mul]
    unfold T
    ring
  rw [estimate,Nat.cast_ofNat,sum_congr rfl h,← sum_div,sum_comm]
  have he : (∑ z ∈ T, ∑ i ∈ b, if i ∣ z.1.gcd z.2 then (μ i:ℝ) else 0) =
      (∑ z ∈ T, if z.1.gcd z.2 = 1 then (1:ℝ) else 0) :=
    sum_congr rfl fun _ hz => indicator hz
  rw [he,sum_boole]
  rfl

end LatticeTriangles.Primitive
