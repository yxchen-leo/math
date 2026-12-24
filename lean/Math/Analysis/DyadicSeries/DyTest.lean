module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Analysis.DyadicSeries.DyTable

/-!
# Soundness of the decimal test

Both endpoints leave a margin of 10^(-16) for the two infinite tails.
Only the rounded data of the initial interval enter the comparison.
-/

@[expose] public section
noncomputable section
open Real Filter Finset Topology MeasureTheory
namespace MO94143.Dyadic.Correction

variable {x y : ℝ} {s k : ℕ}

open Bounds

def tableValue (b r e : ℕ) (u t : V) : V :=
  V.num (b*2^r)*((tablePrefix b r 80).2 - V.num e - (run u t 48).b + 6)

def tableTest (b r e : ℕ) (u : V) (n : ℕ) : Bool :=
  let m := tableValue b r e u unknown
  (dec (n*10^13+10000)).lt m && m.lt (dec ((n+1)*10^13-10000))

theorem estimate_row {b r e n : ℕ} {u : V} (hs : 1 ≤ b*2^r) (hu : b*2^r ≤ 2048)
    (hx : x ∈ Set.Icc (1:ℝ) 2) (he : (↑(b*2^r:ℕ):ℝ) = 2^e*x)
    (ha : u.v = x/2^42) (ok : tableTest b r e u n) :
    n/10^7 < scaledResidual (b*2^r) ∧ scaledResidual (b*2^r) < (n+1:ℝ)/10^7 := by
  have hp : 0 < u.v := by rw [ha];exact div_pos (zero_lt_one.trans_le hx.1) (by norm_num)
  obtain ⟨hp',hq⟩ := B_bounds hp.le
  have ht : |B u.v-1| ≤ u.v := abs_le.mpr ⟨by linarith,by linarith⟩
  obtain ⟨t,h₁,h₂⟩ := normalized_error ht
  let v := V.ball t h₁
  have hb : B u.v = 1+u.v*v.v := by rw [show v.v = t from rfl];linarith
  have hb' := (run_valid u v hp hb 48).2.2.1
  have hv : grow u.v 48 = 64*x := by rw [grow,ha];ring
  rw [hv] at hb'
  have hz := (run_same u (show Same v unknown from ball_same _ _) 48).2.2.1
  have hs' : Same (tableValue b r e u v) (tableValue b r e u unknown) :=
    (Same.refl _).mul (((Same.refl _).sub hz).add (.refl _))
  rw [tableTest,Bool.and_eq_true] at ok
  have hl := V.lt_of (((Same.refl _).lt hs').trans ok.1)
  have hh := V.lt_of ((hs'.lt (.refl _)).trans ok.2)
  have hnum : 10000 ≤ (n+1)*10^13 := by omega
  have hv₆ : (6:V).v = 6 := by change (↑(6:ℕ):ℝ)=6;norm_num
  simp only [tableValue,V.mul_v,V.sub_v,V.add_v,V.num_v,dec_val,hv₆,
    (prefix_value b r 80).2,hb',Nat.cast_sub hnum] at hl hh
  have hr := abs_le.mp (sample_error hs hu hx he)
  push_cast at hl hh hr
  refine ⟨?_,?_⟩ <;> linarith only [hl,hh,hr.1,hr.2]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5500000 in
theorem check_8 : tableTest 1 3 3 unitStart 11882053 := by decide +kernel
end MO94143.Dyadic.Correction
