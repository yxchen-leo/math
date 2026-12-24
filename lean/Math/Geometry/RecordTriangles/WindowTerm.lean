module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.AreaKernel

/-!
# The Möbius expansion for rotated windows

The arguments u and v encode divisors from the two conjugate families
of split Gaussian primes. The turn of the window can depend on both
divisors. The identities for the area and the absolute weight do not
depend on the turn.
-/

@[expose] public section
namespace LatticeTriangles.Inversion
open Finset Real Weight Squares ArithmeticFunction
open scoped ArithmeticFunction.Moebius
set_option autoImplicit false
variable {d f u v g n : ℕ}

noncomputable def muSplit (u : ℕ) : ℤ :=
  if core u = 1 then μ u else 0

theorem cast_muSplit (u : ℕ) : (muSplit u:ℝ) = signed u := by
  simp only [muSplit, signed_apply]
  split <;> simp

theorem unsigned_value (u : ℕ) :
    unsigned u = |signed u| / √(u:ℝ) := by
  rw [unsigned_apply,radial_apply,signed_apply]
  split
  · ring
  · simp

abbrev Turns := ℕ → ℕ → Circle

noncomputable def term (θ : Turns) (f u v g : ℕ) : WindowTerm :=
  ⟨f,u*v,g,θ u v,muSplit u * muSplit v⟩

theorem term_valid (θ : Turns) (hf : f ∈ (splitPart (2*n)).divisors)
    (hu : u ∈ (2*n/f).divisors) (hv : v ∈ (2*n/f/u).divisors)
    (hg : g ∈ (2*n/f/u/v).divisors) : (term θ f u v g).Valid n :=
  ⟨Nat.dvd_of_mem_divisors hf,
    mul_pos (Nat.pos_of_mem_divisors hu) (Nat.pos_of_mem_divisors hv),
    Nat.pos_of_mem_divisors hg⟩

theorem term_cost (θ : Turns) (f u v g : ℕ) :
    (term θ f u v g).cost = 1 / √(f:ℝ) * (unsigned u * unsigned v) := by
  simp only [WindowTerm.cost,term,Int.cast_mul,cast_muSplit,Nat.cast_mul,abs_mul,
    Real.sqrt_mul (by positivity : (0:ℝ) ≤ f),
    Real.sqrt_mul (by positivity : (0:ℝ) ≤ u),unsigned_value]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem factor_index (hd : 0 < d) (hf : f ∈ (splitPart d).divisors)
    (hu : u ∈ (d/f).divisors) (hv : v ∈ (d/f/u).divisors)
    (hg : g ∈ (d/f/u/v).divisors) :
    f*(u*(v*(g*(d/f/u/v/g)))) = d ∧ 0 < d/f/u/v/g := by
  constructor
  · rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hg),
      Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hv),
      Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hu),
      Nat.mul_div_cancel' ((Nat.dvd_of_mem_divisors hf).trans (split_dvd hd))]
  · exact Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hg).2)
      (Nat.dvd_of_mem_divisors hg)) (Nat.pos_of_mem_divisors hg)

theorem term_center (θ : Turns) (hd : 0 < d) (hf : f ∈ (splitPart d).divisors)
    (hu : u ∈ (d/f).divisors) (hv : v ∈ (d/f/u).divisors)
    (hg : g ∈ (d/f/u/v).divisors) :
    (term θ f u v g).center =
      splitArea f * (signed u * (signed v * (allDiv g * linear (d/f/u/v/g)))) /
        ((d:ℝ)*zetaTwo) := by
  obtain ⟨h,hq⟩ := factor_index hd hf hu hv hg
  have h₁ := Nat.pos_of_mem_divisors hf
  have h₂ := Nat.pos_of_mem_divisors hu
  have h₃ := Nat.pos_of_mem_divisors hv
  have h₄ := Nat.pos_of_mem_divisors hg
  have h₅ := zeta_bounds.1
  have e : (f:ℝ) * (u*(v*(g*((d/f/u/v/g:ℕ):ℝ)))) = d := by exact_mod_cast h
  simp only [WindowTerm.center,term,mainBlock,Int.cast_mul,cast_muSplit,Nat.cast_mul,
    allDiv_apply h₄,one_mul,linear_apply]
  rw [← e]
  field_simp

end LatticeTriangles.Inversion
end
