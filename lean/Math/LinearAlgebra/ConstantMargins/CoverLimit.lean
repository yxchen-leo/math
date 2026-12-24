module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.LinearAlgebra.ConstantMargins.Support
public import Math.LinearAlgebra.ConstantMargins.TailLimit
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
namespace Margin
open Finset
set_option autoImplicit false

variable {k m n l : ℕ}
variable {X : Fin k → Fin k → ℝ}

open Filter Set Topology

/-- A lower bound attained in the limit gives the infimum on each positive tail. -/
theorem tail_inf {u : ℕ → ℝ} {b : ℝ} {L : ℕ} (lim : Tendsto u atTop (𝓝 b))
    (lo : ∀ i, L ≤ i → b ≤ u i) : sInf (u '' Ici L) = b :=
  have base : b ∈ lowerBounds (u '' Ici L) :=
    fun _ ⟨i,hi,e⟩ => (lo i hi).trans_eq e
  le_antisymm
    (ge_of_tendsto lim ((eventually_ge_atTop L).mono fun i hi =>
      csInf_le ⟨b,base⟩ ⟨i,hi,rfl⟩))
    (le_csInf ⟨u L,L,self_mem_Ici,rfl⟩ base)

theorem degree_exp (pos : 0 < evaluate n X) :
    degreeRoot X n = Real.exp (Real.log (evaluate n X) / n) :=
  (Real.rpow_def_of_pos pos _).trans (congrArg Real.exp (div_eq_mul_inv _ _).symm)

private theorem log_floor (hx : ∀ i j, 0 ≤ X i j)
    {p : Equiv.Perm (Fin k)} (hp : supports X p) (hn : 0 < n) :
    Real.log (∏ i, X i (p i)) ≤ Real.log (evaluate n X) / n :=
  have hh := prod_pos (s := univ) fun i _ => (hx i _).lt_of_ne (hp i).symm
  (le_div_iff₀ (Nat.cast_pos.mpr hn)).mpr
    (by simpa [Real.log_pow, mul_comm] using
      Real.log_le_log (pow_pos hh n) (matching_bound hx p n))

private theorem with_matching {L : ℕ} (hL : 0 < L) (hx : ∀ i j, 0 ≤ X i j)
    {p : Equiv.Perm (Fin k)} (hp : supports X p)
    (hi : ∀ i j, L ≤ i → L ≤ j → evaluate (i+j) X ≤ evaluate i X * evaluate j X) :
    ∃ b : ℝ, Tendsto (degreeRoot X) atTop (𝓝 b) ∧ ∀ i, L ≤ i → b ≤ degreeRoot X i :=
  let u := fun i : ℕ => Real.log (evaluate i X) / i
  have floor : BddBelow (u '' Ici L) :=
    ⟨_,fun _ ⟨_,h,e⟩ => (log_floor hx hp (hL.trans_le h)).trans_eq e⟩
  have eq : ∀ i, L ≤ i → degreeRoot X i = Real.exp (u i) :=
    fun _ hi => degree_exp ((positive_iff (hL.trans_le hi) hx).mpr ⟨p,hp⟩)
  have limit := TailLimit.log_limit (fun i => evaluate i X) L hL (∏ i, X i (p i))
    (prod_pos fun i _ => (hx i _).lt_of_ne (hp i).symm) (fun i _ => matching_bound hx p i) hi
  ⟨Real.exp (sInf (u '' Ici L)),
    limit.rexp.congr' ((eventually_ge_atTop L).mono fun i hi => (eq i hi).symm),
    fun i hi => (Real.exp_le_exp.mpr (csInf_le floor ⟨i,hi,rfl⟩)).trans_eq (eq i hi).symm⟩

private theorem no_matching {L : ℕ} (hL : 0 < L) (hs : ¬∃ p, supports X p) :
    ∃ b : ℝ, Tendsto (degreeRoot X) atTop (𝓝 b) ∧ ∀ i, L ≤ i → b ≤ degreeRoot X i :=
  have eq : ∀ i, L ≤ i → degreeRoot X i = 0 := fun i hi =>
    have nz : (i : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hL.trans_le hi)).ne'
    by rw [degreeRoot, zero_eval (hL.trans_le hi) hs, Real.zero_rpow (inv_ne_zero nz)]
  ⟨0,tendsto_const_nhds.congr' ((eventually_ge_atTop L).mono fun i hi => (eq i hi).symm),
    fun i hi => (eq i hi).ge⟩

/-- Eventual coefficient comparisons imply convergence to the infimum of that tail. -/
theorem from_coefficients {L : ℕ} (hL : 0 < L) (hx : ∀ i j, 0 ≤ X i j)
    (h : ∀ i j, L ≤ i → L ≤ j → ∀ C, hasMargins (i+j) C → monomial X C ≠ 0 →
      ((i+j).choose i : ℚ) ^ (2*(k : ℤ) - (k : ℤ)^2) ≤ total i (i+j) C) :
    Tendsto (degreeRoot X) atTop (𝓝 (sInf (degreeRoot X '' Ici L))) :=
  have hi := fun i j hu hv => pointwise i j X hx (h i j hu hv)
  have ex := (Classical.em (∃ p, supports X p)).elim
    (fun ⟨_,hp⟩ => with_matching hL hx hp hi) (no_matching hL)
  let ⟨_,ht,lo⟩ := ex
  (tail_inf ht lo).symm ▸ ht

/-- In orders one and two the argument applies starting at every positive index. -/
theorem limit_small (hk : 0 < k) (hk' : k ≤ 2) (hx : ∀ i j, 0 ≤ X i j) {L : ℕ} (hL : 0 < L) :
    Tendsto (degreeRoot X) atTop (𝓝 (sInf (degreeRoot X '' Ici L))) :=
  from_coefficients hL hx fun _ _ hi hj C hc _ =>
    smallOrders _ _ _ hk hk' (hL.trans_le hi) (Nat.lt_add_of_pos_right (hL.trans_le hj)) C hc

/-- Independent limit argument assuming the pointwise bound and finite limsup formula. -/
theorem from_limsup (X : Fin k → Fin k → ℝ) (b : ℝ)
    (lo : ∀ n, 0 < n → b ≤ degreeRoot X n)
    (bounded : IsBoundedUnder (· ≤ ·) atTop (degreeRoot X))
    (hs : limsup (degreeRoot X) atTop = b) :
    Tendsto (degreeRoot X) atTop (𝓝 b) ∧
      ∀ L : ℕ, 0 < L → sInf (degreeRoot X '' Ici L) = b :=
  have lim : Tendsto (degreeRoot X) atTop (𝓝 b) :=
    tendsto_order.mpr
      ⟨fun _ he => (eventually_ge_atTop 1).mono fun n hn => he.trans_le (lo n hn),
       fun _ he => eventually_lt_of_limsup_lt (hs.trans_lt he) bounded⟩
  ⟨lim,fun _ hL => tail_inf lim (fun i hi => lo i (hL.trans_le hi))⟩
end Margin
