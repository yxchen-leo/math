module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Data.Nat.Choose.Basic

/-!
# A convex majorant for tilted binomial coefficients

The logarithm of choose(x+y,x) q^y is a partial sum of the kernel
log q + log (t+1) - log t at the points t = j/x, 1 ≤ j ≤ y.
Replacing negative values by zero majorizes every such partial sum.
-/

@[expose] public section
noncomputable section
namespace Margin.Tilt
open Finset Real
set_option autoImplicit false

variable {m n r x y : ℕ} {q : ℝ}


def raw (q t : ℝ) := log q + log (t+1) - log t
def clipped (q t : ℝ) := max 0 (raw q t)

theorem gradient (q : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (raw q) (-(t*(t+1))⁻¹) t := by
  have hd := (((hasDerivAt_id' t).add_const 1).log (by linarith : t+1 ≠ 0)).const_add (log q)
  have e : -(t*(t+1))⁻¹ = 1/(t+1)-t⁻¹ := by field_simp;ring
  rw [e]
  exact hd.sub (Real.hasDerivAt_log ht.ne')

theorem convex (q : ℝ) : ConvexOn ℝ (Set.Ioi 0) (clipped q) := by
  have hd : DifferentiableOn ℝ (raw q) (Set.Ioi 0) :=
    fun _ ht => (gradient q ht).differentiableAt.differentiableWithinAt
  have hh : ConvexOn ℝ (Set.Ioi 0) (raw q) := by
    refine MonotoneOn.convexOn_of_deriv (convex_Ioi _) hd.continuousOn
      (hd.mono interior_subset) ?_
    rw [isOpen_Ioi.interior_eq]
    intro t ht u hu h
    rw [(gradient q ht).deriv,(gradient q hu).deriv]
    have ht' : 0 < t := ht
    have hu' : 0 < u := hu
    apply neg_le_neg
    rw [← one_div,← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  exact (convexOn_const 0 (convex_Ioi (0:ℝ))).sup hh

theorem strict_kernel (q : ℝ) : StrictAntiOn (raw q) (Set.Ioi 0) := by
  intro t ht u hu h
  have ht' : 0 < t := ht
  have hu' : 0 < u := hu
  have hh : (u+1)/u < (t+1)/t := by
    rw [div_lt_div_iff₀ hu' ht']
    linarith
  have he := Real.log_lt_log (by positivity) hh
  rw [Real.log_div (by positivity) hu'.ne',Real.log_div (by positivity) ht'.ne'] at he
  unfold raw
  linarith only [he]

theorem decreasing (q : ℝ) : AntitoneOn (clipped q) (Set.Ioi 0) := by
  intro t ht u hu h
  exact max_le_max le_rfl ((strict_kernel q).antitoneOn ht hu h)

theorem strict_clip (q : ℝ) {t u : ℝ} (ht : 0 < t) (h : t < u) (hv : 0 < raw q t) :
    clipped q u < clipped q t := by
  rw [clipped,clipped,max_eq_right hv.le]
  exact max_lt hv (strict_kernel q ht (ht.trans h) h)

theorem kernel_at (hq : 0 < q) (hx : 0 < x) (hy : 0 < y) :
    raw q (y/x) = log (q * ((x:ℝ)+y)/y) := by
  have h : 0 < (x:ℝ) := Nat.cast_pos.mpr hx
  have h' : 0 < (y:ℝ) := Nat.cast_pos.mpr hy
  rw [raw,← Real.log_mul hq.ne' (by positivity),← Real.log_div (by positivity) (by positivity)]
  congr 1
  field_simp
  ring

end Margin.Tilt
