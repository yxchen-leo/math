module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.PolygonContents

/-!
# Uniform error for each primitive polygon count

Multiplying the count by the period gives the same leading term in
all three cases. The periodic remainders are bounded separately.
-/

@[expose] public section
namespace LatticeTriangles.Sieve
open Real Finset Primitive Weight OMA.R_oeis_a372916_R1_H2_R1
open scoped ArithmeticFunction.Moebius
set_option autoImplicit false
variable {p n d : ℕ}

theorem quotient_interval (n : ℕ) (hd : 0 < d) :
    ((n/d:ℕ):ℝ) ≤ (n:ℝ)/d ∧ (n:ℝ)/d < ((n/d:ℕ):ℝ)+1 := by
  have hp : (0:ℝ) < d := by positivity
  rw [le_div_iff₀ hp,div_lt_iff₀ hp]
  exact ⟨by exact_mod_cast Nat.div_mul_le_self n d,by
    exact_mod_cast (show n < (n/d+1)*d by
      rw [add_mul,one_mul,mul_comm (n/d)]
      have := Nat.mod_add_div n d
      have := Nat.mod_lt n hd
      omega)⟩

theorem lattice_error (hp : Supported p) (n : ℕ) (hd : 0 < d) :
    |(periodSize p:ℝ) * total p (n/d) - ((n:ℝ)/d)^2| ≤ (n:ℝ)/d + allowance p := by
  let b := n/d
  let r := b % periodSize p
  have he : (periodSize p:ℝ) * total p b + debit p r = (b:ℝ)*b + b + bonus p r := by
    exact_mod_cast total_scaled hp b
  obtain ⟨hb,hc⟩ := residue_bound hp r
  have hb' : (bonus p r:ℝ) ≤ allowance p := by exact_mod_cast hb
  have hc' : (debit p r:ℝ) ≤ allowance p := by exact_mod_cast hc
  have hq : (b:ℝ) ≤ (n:ℝ)/d ∧ (n:ℝ)/d < (b:ℝ)+1 := quotient_interval n hd
  have h₁ := pow_le_pow_left₀ (by positivity) hq.1 2
  have h₂ := mul_le_mul_of_nonneg_right hq.2.le (by positivity : (0:ℝ) ≤ (n:ℝ)/d)
  have h₃ := mul_le_mul_of_nonneg_left hq.2.le (by positivity : (0:ℝ) ≤ b)
  change |(periodSize p:ℝ) * total p b - ((n:ℝ)/d)^2| ≤ _
  rw [abs_le]
  constructor
  · linarith only [he,hc',h₂,h₃,Nat.cast_nonneg (α := ℝ) (bonus p r)]
  · linarith only [he,hb',h₁,hq.1,Nat.cast_nonneg (α := ℝ) (debit p r)]

theorem bounded_harmonic (hn : 0 < n) (hu : n ≤ 5000000) :
    (∑ i ∈ Icc 1 n, (i:ℝ)⁻¹) ≤ 17 := by
  have h := harmonic_le_one_add_log n
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at h
  have hl := log_le_log (by positivity : (0:ℝ) < n)
    (show (n:ℝ) ≤ 2^23 by exact_mod_cast hu.trans (by decide : 5000000 ≤ 2^23))
  rw [log_pow] at hl
  norm_num at hl
  linarith only [hl,h,log_two_lt_d9]

theorem polygon_error (hp : Supported p) (hn : 0 < n) (hu : n ≤ 5000000) :
    |(periodSize p:ℝ)* J p n - (n:ℝ)^2 * (1/zetaTwo)| ≤
      (18+(allowance p:ℝ))*n := by
  let M := ∑ i ∈ Icc 1 n, (μ i:ℝ)/(i:ℝ)^2
  have htail : |(n:ℝ)^2*M-(n:ℝ)^2*(1/zetaTwo)| ≤ (n:ℝ) := by
    rw [← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _)]
    refine le_trans (mul_le_mul_of_nonneg_left (zeta_tail hn) (sq_nonneg (n:ℝ))) ?_
    have hn' : (n:ℝ) ≠ 0 := by positivity
    field_simp
    exact le_rfl
  refine le_trans (abs_sub_le _ ((n:ℝ)^2*M) _) ?_
  have hmain : |(periodSize p:ℝ)* J p n - (n:ℝ)^2*M| ≤
      ∑ i ∈ Icc 1 n, ((n:ℝ) * (i:ℝ)⁻¹ + allowance p) := by
    unfold M
    rw [primitive_sum,mul_sum,mul_sum,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
    rw [show (periodSize p:ℝ)*((μ i:ℝ) * total p (n/i)) -
      (n:ℝ)^2*((μ i:ℝ)/(i:ℝ)^2) =
      (μ i:ℝ) * ((periodSize p:ℝ)*total p (n/i)-((n:ℝ)/i)^2) by ring,abs_mul]
    have he := mul_le_mul_of_nonneg_right (mu_le i)
      (abs_nonneg ((periodSize p:ℝ)*total p (n/i)-((n:ℝ)/i)^2))
    rw [one_mul] at he
    simpa only [div_eq_mul_inv] using he.trans (lattice_error hp n (mem_Icc.mp hi).1)
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel] at hmain
  have hh := mul_le_mul_of_nonneg_left (bounded_harmonic hn hu) (Nat.cast_nonneg (α := ℝ) n)
  linarith only [hh,hmain,htail]

theorem density :
    (607:ℝ)/1000 ≤ 1/zetaTwo ∧ 1/zetaTwo ≤ (609:ℝ)/1000 := by
  rw [le_div_iff₀ zeta_bounds.1,div_le_iff₀ zeta_bounds.1,zetaTwo]
  constructor <;> nlinarith only [pi_lt_d4,pi_gt_d4]

end LatticeTriangles.Sieve
end
