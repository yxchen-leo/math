module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Analysis.DyadicSeries.DyLimits
public import Math.Analysis.DyadicSeries.DyAccuracy

/-!
# Rigorous enclosures for the six scaled residuals

The exact logarithms cancel at a dyadic multiple of x. We compare
a finite prefix of S with B at 64x, evaluated with the arithmetic
used for the first correction term.
-/

@[expose] public section
noncomputable section
open Real Filter Finset Topology MeasureTheory
namespace MO94143.Dyadic.Correction

variable {x y : ℝ} {s k : ℕ}

open Bounds

theorem term_cap (s n : ℕ) :
    term s (n+1) ≤ s*(2:ℝ)⁻¹^(n+1) := by
  have h₁ : (2 : ℝ)⁻¹ ^ (n+1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h₂ := one_add_mul_le_pow (show -2 ≤ -((2:ℝ)⁻¹ ^ (n+1)) by linarith) s
  rw [term_next]
  refine (mul_le_of_le_one_left (sub_nonneg.mpr (defect_unit s (n+1)).2)
    (term_unit s n).2).trans ?_
  unfold defect
  rw [sub_eq_add_neg 1 ((2 : ℝ)⁻¹ ^ (n+1))]
  linarith

theorem series_cap (hs : 1 ≤ s) (k : ℕ) :
    0 ≤ series s - ∑ i ∈ range (k+1), term s i ∧
    series s - (∑ i ∈ range (k+1), term s i) ≤ s*(2:ℝ)⁻¹^k := by
  have ht := summable_terms hs
  rw [series,← ht.sum_add_tsum_nat_add (k+1),add_sub_cancel_left]
  refine ⟨tsum_nonneg (fun i => (term_unit s _).1),?_⟩
  have hh : ∀ n : ℕ, term s (n+(k+1)) ≤ (s*(2:ℝ)⁻¹^(k+1))*(2:ℝ)⁻¹^n := by
    intro n
    rw [mul_assoc,← pow_add,add_comm (k+1) n,← Nat.add_assoc]
    exact term_cap s (n+k)
  have h := hasSum_le hh ((summable_nat_add_iff _).mpr ht).hasSum
    (sum_geom.hasSum.mul_left (s*(2:ℝ)⁻¹^(k+1)))
  rw [geo_eq,pow_succ] at h
  exact h.trans_eq (by ring)

theorem sample_error (hs : 1 ≤ s) (hu : s ≤ 2048) (hx : x ∈ Set.Icc (1:ℝ) 2)
    {r : ℕ} (he : (s:ℝ) = 2^r*x) :
    |scaledResidual s - s*((∑ i ∈ range 81, term s i)-r-B (64*x)+6)| ≤ 1/10^16 := by
  have hl := loss_tiny hx.1 hx.2
  have hn := (loss_bounds (show 0 < 64*x by linarith [hx.1])).1
  have ht := series_cap hs 80
  have hp := zero_lt_one.trans_le hx.1
  have hh : log s / log 2 = r+log x/log 2 := by
    have hz := Real.log_pos (by norm_num : (1:ℝ) < 2)
    rw [he,Real.log_mul (by positivity) hp.ne',Real.log_pow,add_div,mul_div_cancel_right₀ _ hz.ne']
  have hc : F s = F x := by rw [he,periodic_pow hp]
  have hs' : (s:ℝ) ≤ 2048 := by exact_mod_cast hu
  rw [scaledResidual,offset,hh,hc,F_doubled hp,← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg s)]
  calc
    _ ≤ 2048*((2048:ℝ)*(2:ℝ)⁻¹^80+258/10^27) := by
      apply mul_le_mul hs' _ (abs_nonneg _) (by norm_num)
      refine abs_le.mpr ⟨?_,?_⟩ <;> linarith only [ht.1,ht.2,hs',hn,hl]
    _ ≤ 1/10^16 := by norm_num

def squareSteps (a : V) : ℕ → V
  | 0 => a
  | r+1 => let b := squareSteps a r; b*b

theorem square_value (a : V) (r : ℕ) :
    (squareSteps a r).v = a.v^(2^r) := by
  induction r with
  | zero => simp [squareSteps]
  | succ r ih => simp only [squareSteps,V.mul_v,ih,pow_succ 2 r,pow_mul,sq]

def tablePrefix (b r : ℕ) : ℕ → V × V
  | 0 => (1,1)
  | i+1 =>
    let p := tablePrefix b r i
    let t := p.1*(1 - squareSteps ((1-1/V.num (2^(i+1)))^b) r)
    (t,p.2+t)

theorem prefix_value (b r k : ℕ) :
    let s := b*2^r
    (tablePrefix b r k).1.v = term s k ∧
      (tablePrefix b r k).2.v = ∑ i ∈ range (k+1), term s i := by
  induction k with
  | zero => simp [tablePrefix]
  | succ k ih =>
    obtain ⟨hm,hn⟩ := ih
    simp only [tablePrefix,V.mul_v,V.sub_v,V.one_v,square_value,V.pow_v,V.div_v,V.num_v,
      V.add_v,hm,hn,term_next,defect,Nat.cast_pow,Nat.cast_ofNat,one_div,inv_pow,
      pow_mul,sum_range_succ _ (k+1),and_self]
end MO94143.Dyadic.Correction
