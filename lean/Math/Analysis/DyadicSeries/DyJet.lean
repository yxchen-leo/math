module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Analysis.DyadicSeries.DyBernstein
public import Math.Analysis.DyadicSeries.DyRows

/-!
# Computing the endpoint derivatives

The accumulated quantities are the last product and its derivative
and the partial sum and its derivative. We include the empty product.
-/

@[expose] public section
noncomputable section
open Real Filter Finset Topology MeasureTheory
namespace MO94143.Dyadic.Correction

variable {x y : ℝ} {s k : ℕ}

open Bounds

def cutCore (i : ℕ) (x : ℝ) := finiteCore x (i+1)

theorem cut_succ (i : ℕ) :
    cutCore (i+1) = cutCore i + qterm (i+1) := by
  funext x
  exact sum_range_succ _ _

theorem qterm_deriv (i : ℕ) (x : ℝ) :
    deriv (qterm (i+1)) x =
      (1-exp (-shrink 64 i*x))*deriv (qterm i) x +
        shrink 64 i * exp (-shrink 64 i*x)*qterm i x := by
  have hl := (((hasDerivAt_id' x).const_mul (-shrink 64 i)).exp).const_sub 1
  have h := (qterm_smooth i (r:=1) x).differentiableAt (by decide)
  rw [qterm_succ]
  exact (h.hasDerivAt.mul hl).deriv.trans (by ring)

theorem cut_deriv (i : ℕ) (x : ℝ) :
    deriv (cutCore (i+1)) x = deriv (cutCore i) x + deriv (qterm (i+1)) x := by
  rw [cut_succ]
  exact deriv_add ((core_smooth (i+1) (r:=1) x).differentiableAt (by decide))
    ((qterm_smooth (i+1) (r:=1) x).differentiableAt (by decide))

theorem H_deriv (hx : 0 < x) :
    deriv H x = deriv (cutCore 19) x - 1/(x*log 2) := by
  have h : DifferentiableAt ℝ (cutCore 19) x :=
    (core_smooth 20 (r:=1) x).differentiableAt (by decide)
  have he := (h.hasDerivAt.sub_const 6).sub ((Real.hasDerivAt_log hx.ne').div_const (log 2))
  exact he.deriv.trans (by ring)

def jetScale (i : ℕ) : V := V.num (2^(19-i)) / 16384

def jetExp (a : V) (i : ℕ) : V := squareSteps ((-a/16384).smallExp) (19-i)

theorem jet_scale {i : ℕ} (hi : i < 19) : (jetScale i).v = shrink 64 i := by
  have eq : (2:ℝ)^(19-i)*2^(i+1) = 2^20 := by rw [← pow_add,show 19-i+(i+1)=20 by omega]
  rw [jetScale,V.div_v,V.num_v,V.nat_v,shrink]
  push_cast
  field_simp
  linarith only [eq]

theorem jet_exp (a : V) {i : ℕ} (hi : i < 19) :
    (jetExp a i).v = exp (-shrink 64 i*a.v) := by
  rw [jetExp,square_value,V.smallExp_v,V.div_v,V.neg_v,← Real.exp_nat_mul,
    ← jet_scale hi,jetScale,V.div_v,V.num_v]
  congr 1
  ring

structure JetState where
  p : V
  d : V
  total : V
  slope : V

def jetRun (a : V) : ℕ → JetState
  | 0 => ⟨1,0,1,0⟩
  | i+1 =>
    let v := jetRun a i
    let e := jetExp a i
    let p := (1-e)*v.p
    let d := (1-e)*v.d+jetScale i*e*v.p
    ⟨p,d,v.total+p,v.slope+d⟩

theorem jet_run (a : V) {i : ℕ} (hi : i ≤ 19) :
    let z := jetRun a i
    z.p.v = qterm i a.v ∧ z.d.v = deriv (qterm i) a.v ∧
    z.total.v = cutCore i a.v ∧ z.slope.v = deriv (cutCore i) a.v := by
  induction i with
  | zero =>
    have h : cutCore 0 = fun _ => 1 := by funext x; simp [cutCore,finiteCore,P]
    simp only [h,show qterm 0 = (fun _ => 1) by rfl,jetRun,V.one_v,V.zero_v,deriv_const,
      and_self]
  | succ i ih =>
    obtain ⟨hp,hd,ht,hs⟩ := ih (by omega)
    have h : i < 19 := hi
    simp only [jetRun,V.mul_v,V.sub_v,V.add_v,V.one_v,hp,hd,ht,hs,jet_scale h,jet_exp _ h,
      cut_deriv,qterm_deriv]
    rw [cut_succ,qterm_succ]
    simp only [Pi.add_apply,Pi.mul_apply,leaf,mul_comm (qterm i a.v),and_self]
end MO94143.Dyadic.Correction
