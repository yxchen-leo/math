module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Analysis.DyadicSeries.DyCover

/-!
# The two rounded witnesses from Section 5

The input coordinates are dyadic rationals with denominator 2^160.
The interval arithmetic includes the downward rounding of each decimal.
-/

@[expose] public section
noncomputable section
open Real Filter Finset Topology MeasureTheory
namespace MO94143.Dyadic.Correction

variable {x y : ℝ} {s k : ℕ}

open Bounds

theorem coordinate_error (n : ℕ) :
    |(coordinate n - (n:ℝ)/10^16)*unitN| ≤ 1000 := by
  obtain ⟨hl,hu⟩ := V.quotb (n*2^160) (10^16) (by norm_num)
  push_cast at hl hu
  rw [coordinate,unitN]
  push_cast
  exact abs_le.mpr ⟨by linarith only [hu],by linarith only [hl]⟩

def location (n : ℕ) : V :=
  (V.num n / V.num (10^16)).blur 1000 (coordinate n) (by
    intro _
    rw [V.div_v,V.num_v,V.num_v,Nat.cast_pow,Nat.cast_ofNat]
    exact coordinate_error n)

def probe (l u : V) (n : ℕ) : Bool :=
  withinBox (l+pad) (u-pad) (endpoint (location n)).1

theorem probe_sound {n : ℕ} (hx : coordinate n ∈ Set.Icc (1:ℝ) 2)
    {l u : V} (h : probe l u n) :
    l.v < F (coordinate n) ∧ F (coordinate n) < u.v := by
  have hp := within_box h
  have ha : (location n).v = coordinate n := rfl
  have he := endpoint_values (a:=location n) (by rw [ha];exact hx.1)
  rw [he.1,ha,V.add_v,V.sub_v,pad_eq] at hp
  have hq := abs_lt.mp (H_error hx)
  exact ⟨by linarith only [hp.1,hq.1],by linarith only [hp.2,hq.2]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5500000 in
theorem probe_tests :
    probe leftEnd (dec 62949466975834344089) 16393337362476138 ∧
    probe (dec 62951249321033706246) rightEnd 11591839018252066 := by decide +kernel

theorem hermite_witnesses :
    let xm := coordinate 16393337362476138
    let xp := coordinate 11591839018252066
    xm ∈ Set.Icc (1:ℝ) 2 ∧ xp ∈ Set.Icc (1:ℝ) 2 ∧
      F xm < 62949466975834344089/10^20 ∧ 62951249321033706246/10^20 < F xp := by
  have hm : coordinate 16393337362476138 ∈ Set.Icc (1:ℝ) 2 := by
    norm_num [coordinate,Set.mem_Icc]
  have hp : coordinate 11591839018252066 ∈ Set.Icc (1:ℝ) 2 := by
    norm_num [coordinate,Set.mem_Icc]
  have ha := (probe_sound hm probe_tests.1).2
  have hb := (probe_sound hp probe_tests.2).1
  refine ⟨hm,hp,?_,?_⟩
  · norm_num only [dec_val,Nat.cast_ofNat] at ha ⊢
    exact ha
  · norm_num only [dec_val,Nat.cast_ofNat] at hb ⊢
    exact hb
end MO94143.Dyadic.Correction
