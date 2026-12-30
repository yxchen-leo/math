/-
Developed by Chen Yanxi (@yxchen-leo) with OpenAI Codex.
Ported and extended from Left to Solve, PR #416684 (b2cf4b7c1c159aa7f17e7a892832dfd81b4f7642).
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Apache-2.0. See notices/left-to-solve/SOURCE.md for the statement and the changes.
-/
module

public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Push

/-!
# Uniform upper bounds and fixed-class limits for von Mangoldt weights

A bound for finite subsets of an arbitrary residue class above the modulus is uniform in both
the residue and the modulus. In a fixed reduced class, one can retain only primes above any
cutoff and approach the residue at one from below. This module is independent of the
recurrence of A381466.
-/

@[expose] public section

open Finset

namespace PrimeClassWeights

section
-- Use logarithmic prime weights near s = 1. No prime number theorem with varying modulus is
-- assumed.
open Real Filter Topology ArithmeticFunction ArithmeticFunction.vonMangoldt
noncomputable section
def wt (s : ℝ) (n : ℕ) := 1/(n:ℝ)^s
def pm (s : ℝ) (n : ℕ) := vonMangoldt n * wt s n
def lw (s : ℝ) (n : ℕ) := Real.log n * wt s n
def Z (s : ℝ) := ∑' n, wt s n
def Mang (s : ℝ) := ∑' n, pm s n

variable {s : ℝ} {n m : ℕ}

theorem wt_nonneg (s : ℝ) (n : ℕ) : 0 ≤ wt s n := by unfold wt; positivity
theorem pm_nonneg (s : ℝ) (n : ℕ) : 0 ≤ pm s n :=
  mul_nonneg vonMangoldt_nonneg (wt_nonneg s n)
theorem lw_nonneg (s : ℝ) (n : ℕ) : 0 ≤ lw s n :=
  mul_nonneg (log_natCast_nonneg n) (wt_nonneg s n)
theorem Z_nonneg (s : ℝ) : 0 ≤ Z s := tsum_nonneg (wt_nonneg s)
theorem Mang_nonneg (s : ℝ) : 0 ≤ Mang s := tsum_nonneg (pm_nonneg s)
theorem wt_one (s : ℝ) : wt s 1 = 1 := by simp [wt]
theorem wt_zero (hs : 1 < s) : wt s 0 = 0 := by
  simp [wt,Real.zero_rpow (show s ≠ 0 by linarith)]
theorem wt_mul (s : ℝ) (m n : ℕ) : wt s (m*n) = wt s m*wt s n := by
  rw [wt,wt,wt,Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity)]
  ring

theorem wt_le (hs : 1 < s) (hn : 0 < n) : wt s n ≤ 1/(n:ℝ) := by
  apply one_div_le_one_div_of_le (by positivity)
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  exact Real.self_le_rpow_of_one_le h hs.le

theorem wt_anti (hs : 1 < s) (hm : 0 < m) (h : m ≤ n) : wt s n ≤ wt s m := by
  apply one_div_le_one_div_of_le (by positivity)
  exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast h) (by linarith)

theorem wt_sum (hs : 1 < s) : Summable (wt s) :=
  Real.summable_one_div_nat_rpow.mpr hs

theorem rc_sum {q : ℕ} (a : ZMod q) (hs : 1 < s) :
    Summable fun n => residueClass a n / (n:ℝ)^s :=
  LSeries.summable_real_of_abscissaOfAbsConv_lt
    ((abscissaOfAbsConv_residueClass_le_one a).trans_lt (by exact_mod_cast hs))

theorem pm_sum (hs : 1 < s) : Summable (pm s) := by
  refine (rc_sum (1 : ZMod 1) hs).congr fun n => ?_
  rw [pm,wt,←mul_div_assoc,mul_one]
  unfold residueClass
  rw [Set.indicator_of_mem (show n ∈ {k : ℕ | (k : ZMod 1) = 1} from Subsingleton.elim _ _)]

end
end

section
-- The residue at one for a fixed reduced progression, from the Mathlib Dirichlet L-series
-- results.
open Real Filter Topology ArithmeticFunction ArithmeticFunction.vonMangoldt
noncomputable section
theorem class_series {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) {s : ℝ} (hs : 1 < s) :
    (s-1)*(∑' n, residueClass a n / (n:ℝ)^s) =
       (s-1)*(LFunctionResidueClassAux a s).re + (q.totient:ℝ)⁻¹ := by
  have he : (LFunctionResidueClassAux a s).re =
      (∑' n, residueClass a n / (n:ℝ)^s) - (q.totient:ℝ)⁻¹/(s-1) := by
    have h₀ : (s:ℂ) ∈ {z : ℂ | 1 < z.re} := hs
    have h₁ : LSeries (fun n => (residueClass a n:ℂ)) s =
        ((∑' n, residueClass a n / (n:ℝ)^s : ℝ):ℂ) := by
      rw [LSeries, Complex.ofReal_tsum]
      refine tsum_congr fun n => ?_
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      rw [LSeries.term_of_ne_zero hn, Complex.ofReal_div,Complex.ofReal_cpow
        (Nat.cast_nonneg n)]
      simp
    rw [eqOn_LFunctionResidueClassAux ha h₀]
    simp only [h₁]
    have hj : (↑q.totient : ℂ)⁻¹ / ((s:ℂ)-1) =
        (((q.totient:ℝ)⁻¹/(s-1):ℝ):ℂ) := by push_cast; rfl
    rw [hj,Complex.sub_re]
    rfl
  rw [he]
  have h : s-1 ≠ 0 := by linarith
  field_simp
  ring

theorem class_limit {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) :
    Tendsto (fun s : ℝ => (s-1)*(∑' n, residueClass a n / (n:ℝ)^s))
      (𝓝[>] 1) (𝓝 (q.totient:ℝ)⁻¹) := by
  have hc : Tendsto (fun s : ℝ => (s:ℂ)) (𝓝[>] 1) (𝓝[{z : ℂ | 1 ≤ z.re}] 1) := by
    rw [← Complex.ofReal_one]
    exact Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin
      (fun _ hs => show (1:ℝ) ≤ _ from le_of_lt hs)
  have hx := (continuousOn_LFunctionResidueClassAux a) 1
    (show (1:ℂ) ∈ {z : ℂ | 1 ≤ z.re} from by simp)
  have hu : Tendsto (fun s : ℝ => (LFunctionResidueClassAux a s).re)
      (𝓝[>] 1) (𝓝 (LFunctionResidueClassAux a 1).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp (hx.tendsto.comp hc)
  have hd : Tendsto (fun s : ℝ => s-1) (𝓝[>] 1) (𝓝 0) := by
    have h : Tendsto (fun s : ℝ => s-1) (𝓝[>] 1) (𝓝 (1-1)) :=
      tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.sub tendsto_const_nhds)
    simpa only [sub_self] using h
  have hw := (hd.mul hu).add_const (q.totient:ℝ)⁻¹
  rw [zero_mul,zero_add] at hw
  apply hw.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (class_series ha hs).symm

theorem near_bounds : ∀ᶠ s : ℝ in 𝓝[>] 1,
    1 < s ∧ s ≤ 2 ∧ (s-1)*Z s ≤ 2 ∧ (s-1)*Mang s ≤ 2 := by
  have hm : Tendsto (fun s : ℝ => (s-1)*Mang s) (𝓝[>] 1) (𝓝 1) := by
    have he := class_limit (isUnit_one : IsUnit (1 : ZMod 1))
    simp only [Nat.totient_one,Nat.cast_one,inv_one] at he
    apply he.congr'
    filter_upwards with s
    refine congrArg (fun x => (s-1)*x) (tsum_congr fun n => ?_)
    rw [pm,wt,←mul_div_assoc,mul_one]
    unfold residueClass
    rw [Set.indicator_of_mem (show n ∈ {k : ℕ | (k : ZMod 1) = 1} from Subsingleton.elim _ _)]
  filter_upwards [self_mem_nhdsWithin, Ioc_mem_nhdsGT (by norm_num : (1:ℝ)<2),
    tendsto_sub_mul_tsum_nat_rpow.eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2)),
    hm.eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2))]
    with s h₁ h₂ h₃ h₄
  exact ⟨h₁,h₂.2,h₃.le,h₄.le⟩

end
end

section
-- Prime powers other than primes and an arbitrary finite initial segment make a bounded
-- contribution.
open Real Filter Topology ArithmeticFunction ArithmeticFunction.vonMangoldt
noncomputable section
def lost {Q : ℕ} (a : ZMod Q) (N n : ℕ) : ℝ :=
  (if n.Prime then 0 else residueClass a n)/(n:ℝ) +
  (if n ≤ N then residueClass a n/(n:ℝ) else 0)

theorem lost_sum {Q : ℕ} (a : ZMod Q) (N : ℕ) : Summable (lost a N) := by
  unfold lost
  apply (summable_residueClass_non_primes_div a).add
  exact summable_of_ne_finset_zero (s := range (N+1)) (fun n hn => by
    rw [mem_range] at hn
    simp [show ¬n ≤ N by omega])

theorem lost_nonneg {Q : ℕ} (a : ZMod Q) (N n : ℕ) : 0 ≤ lost a N n := by
  have := residueClass_nonneg a n
  unfold lost
  split_ifs <;> positivity

theorem keep_estimate {s : ℝ} (hs : 1 < s) (a Q N n : ℕ) :
    residueClass (a : ZMod Q) n / (n:ℝ)^s ≤
      (if N < n ∧ n.Prime ∧ n ≡ a [MOD Q] then pm s n else 0) +
      lost (a : ZMod Q) N n := by
  by_cases h : N < n ∧ n.Prime ∧ n ≡ a [MOD Q]
  · rw [ite_eq_left h,pm,wt,←mul_div_assoc,mul_one]
    refine le_add_of_le_of_nonneg ?_ (lost_nonneg _ _ _)
    exact div_le_div_of_nonneg_right (residueClass_le _ _) (by positivity)
  rw [ite_eq_right h,zero_add]
  by_cases hp : n ≡ a [MOD Q]
  · have hu : residueClass (a : ZMod Q) n / (n:ℝ)^s ≤
        residueClass (a : ZMod Q) n / (n:ℝ) := by
      rcases eq_zero_or_pos n with rfl|hn
      · simp
      exact div_le_div_of_nonneg_left (residueClass_nonneg _ _) (by positivity)
        (Real.self_le_rpow_of_one_le (by exact_mod_cast hn) hs.le)
    have hh : n ≤ N ∨ ¬n.Prime := by by_contra! hh; exact h ⟨hh.1,hh.2,hp⟩
    apply hu.trans
    have hn := residueClass_nonneg (a : ZMod Q) n
    unfold lost
    rcases hh with h₁ | h₁
    · rw [ite_eq_left h₁]
      exact le_add_of_nonneg_left (by split <;> positivity)
    rw [ite_eq_right h₁]
    exact le_add_of_nonneg_right (by split <;> positivity)
  have he : residueClass (a : ZMod Q) n = 0 := Set.indicator_of_notMem
    (show n ∉ {k : ℕ | (k : ZMod Q) = a} from
      fun hn => hp ((ZMod.natCast_eq_natCast_iff _ _ _).mp hn)) _
  rw [he,zero_div]
  exact lost_nonneg _ _ _

theorem plentiful {Q a : ℕ} (hq : 0 < Q) (ha : a.Coprime Q) (N : ℕ) :
    ∀ᶠ s : ℝ in 𝓝[>] 1, ∃ S : Finset ℕ,
      (∀ n ∈ S, N < n ∧ n.Prime ∧ n ≡ a [MOD Q]) ∧
      (2*(Q:ℝ))⁻¹ / (s-1) < ∑ n ∈ S, pm s n := by
  let : NeZero Q := ⟨hq.ne'⟩
  let b : ZMod Q := a
  let E := ∑' n, lost b N n
  have hd : Tendsto (fun s : ℝ => (s-1)*E) (𝓝[>] 1) (𝓝 0) := by
    have h : Tendsto (fun s : ℝ => s-1) (𝓝[>] 1) (𝓝 (1-1)) :=
      tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.sub tendsto_const_nhds)
    simpa only [sub_self,zero_mul] using h.mul_const E
  have hl := (class_limit (show IsUnit b from (ZMod.isUnit_iff_coprime _ _).mpr ha)).sub hd
  rw [sub_zero] at hl
  have ht : (2*(Q:ℝ))⁻¹ < (Q.totient:ℝ)⁻¹ := by
    have hu := Nat.totient_pos.mpr hq
    exact (inv_lt_inv₀ (by positivity) (by positivity)).mpr
      (by exact_mod_cast (show Q.totient < 2*Q by have := Nat.totient_le Q; omega))
  filter_upwards [self_mem_nhdsWithin, hl.eventually (lt_mem_nhds ht)] with s hs h₀
  have hs' : 1 < s := hs
  have hc : (2*(Q:ℝ))⁻¹ / (s-1) + E < ∑' n, residueClass b n / (n:ℝ)^s := by
    rw [← lt_sub_iff_add_lt,div_lt_iff₀ (by linarith : 0 < s-1),mul_comm _ (s-1), mul_sub (s-1)]
    exact h₀
  by_contra! hn
  apply hc.not_ge
  refine Real.tsum_le_of_sum_le (fun n => div_nonneg (residueClass_nonneg _ _)
    (by positivity)) ?_
  intro S
  have hu := hn (S.filter fun n => N < n ∧ n.Prime ∧ n ≡ a [MOD Q])
    (fun _ h => (mem_filter.mp h).2)
  rw [sum_filter] at hu
  refine (sum_le_sum fun n _ => keep_estimate hs' a Q N n).trans ?_
  rw [sum_add_distrib]
  exact add_le_add hu ((lost_sum b N).sum_le_tsum S (fun n _ => lost_nonneg _ _ n))

theorem class_weight_above {Q a : ℕ} (hq : 0 < Q) (ha : a.Coprime Q) (N : ℕ)
    {δ : ℝ} (ht : δ < (Q.totient:ℝ)⁻¹) :
    ∀ᶠ s : ℝ in 𝓝[>] 1, ∃ S : Finset ℕ,
      (∀ n ∈ S, N < n ∧ n.Prime ∧ n ≡ a [MOD Q]) ∧
      δ / (s-1) < ∑ n ∈ S, pm s n := by
  let : NeZero Q := ⟨hq.ne'⟩
  let b : ZMod Q := a
  let E := ∑' n, lost b N n
  have hd : Tendsto (fun s : ℝ => (s-1)*E) (𝓝[>] 1) (𝓝 0) := by
    have h : Tendsto (fun s : ℝ => s-1) (𝓝[>] 1) (𝓝 (1-1)) :=
      tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.sub tendsto_const_nhds)
    simpa only [sub_self,zero_mul] using h.mul_const E
  have hl := (class_limit (show IsUnit b from (ZMod.isUnit_iff_coprime _ _).mpr ha)).sub hd
  rw [sub_zero] at hl
  filter_upwards [self_mem_nhdsWithin, hl.eventually (lt_mem_nhds ht)] with s hs h₀
  have hs' : 1 < s := hs
  have hc : δ / (s-1) + E < ∑' n, residueClass b n / (n:ℝ)^s := by
    rw [← lt_sub_iff_add_lt,div_lt_iff₀ (by linarith : 0 < s-1),mul_comm _ (s-1), mul_sub (s-1)]
    exact h₀
  by_contra! hn
  apply hc.not_ge
  refine Real.tsum_le_of_sum_le (fun n => div_nonneg (residueClass_nonneg _ _)
    (by positivity)) ?_
  intro S
  have hu := hn (S.filter fun n => N < n ∧ n.Prime ∧ n ≡ a [MOD Q])
    (fun _ h => (mem_filter.mp h).2)
  rw [sum_filter] at hu
  refine (sum_le_sum fun n _ => keep_estimate hs' a Q N n).trans ?_
  rw [sum_add_distrib]
  exact add_le_add hu ((lost_sum b N).sum_le_tsum S (fun n _ => lost_nonneg _ _ n))

end
end

section
-- For a finite set of integers, decompose the logarithm as the sum of von Mangoldt over
-- divisors. A pair (d,m) contributes to d*m.
open Real Filter Topology ArithmeticFunction ArithmeticFunction.vonMangoldt
noncomputable section
def pairWt (s : ℝ) (u : ℕ × ℕ) := pm s u.1 * wt s u.2

def cells (S : Finset ℕ) := S.biUnion Nat.divisorsAntidiagonal

theorem decompose (S : Finset ℕ) (s : ℝ) :
    ∑ n ∈ S, lw s n = ∑ u ∈ cells S, pairWt s u := by
  have hd : (S : Set ℕ).PairwiseDisjoint Nat.divisorsAntidiagonal := by
    intro n _ m _ h
    exact disjoint_left.mpr fun u hn hm =>
      h ((Nat.mem_divisorsAntidiagonal.mp hn).1.symm.trans
        (Nat.mem_divisorsAntidiagonal.mp hm).1)
  rw [cells,sum_biUnion hd]
  refine sum_congr rfl (fun n _ => ?_)
  unfold pairWt
  rw [Nat.sum_divisorsAntidiagonal (fun a b => pm s a * wt s b)]
  rw [lw,←vonMangoldt_sum,sum_mul]
  refine sum_congr rfl (fun d hd => ?_)
  rw [pm,mul_assoc,←wt_mul, Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1]

theorem pairWt_nonneg (s : ℝ) (u : ℕ × ℕ) : 0 ≤ pairWt s u :=
  mul_nonneg (pm_nonneg _ _) (wt_nonneg _ _)

theorem packed (s : ℝ) (P : Finset (ℕ × ℕ)) (S : Finset ℕ)
    (h : ∀ u ∈ P, u.1*u.2 ∈ S ∧ u.1*u.2 ≠ 0) :
    ∑ u ∈ P, pairWt s u ≤ ∑ n ∈ S, lw s n := by
  rw [decompose]
  apply sum_le_sum_of_subset_of_nonneg _ (fun u _ _ => pairWt_nonneg s u)
  intro u hu
  exact mem_biUnion.mpr ⟨_,(h u hu).1,Nat.mem_divisorsAntidiagonal.mpr
    ⟨rfl,(h u hu).2⟩⟩

theorem log_total (S : Finset ℕ) {s : ℝ} (hs : 1 < s) :
    ∑ n ∈ S, lw s n ≤ Mang s * Z s := by
  rw [decompose]
  let P := cells S
  have hi : P ⊆ P.image Prod.fst ×ˢ P.image Prod.snd := by
    intro u hu
    exact mem_product.mpr ⟨mem_image_of_mem _ hu,mem_image_of_mem _ hu⟩
  apply (sum_le_sum_of_subset_of_nonneg hi (fun u _ _ => pairWt_nonneg s u)).trans
  rw [sum_product]
  change ∑ d ∈ P.image Prod.fst, ∑ m ∈ P.image Prod.snd, pm s d*wt s m ≤ _
  rw [←sum_mul_sum]
  exact mul_le_mul ((pm_sum hs).sum_le_tsum _ fun n _ => pm_nonneg s n)
    ((wt_sum hs).sum_le_tsum _ fun n _ => wt_nonneg s n)
    (sum_nonneg fun n _ => wt_nonneg s n) (Mang_nonneg s)

end
end

section
-- A progression contains at most one integer per block [j*Q,(j+1)*Q). This bounds its
-- logarithmic sum from above.
open Real Filter Topology ArithmeticFunction ArithmeticFunction.vonMangoldt
noncomputable section
variable {s : ℝ} {n Q a : ℕ}

theorem log_block (hs : 1 < s) (hq : 0 < Q) (hn : Q ≤ n) :
    lw s n ≤ wt s Q * (Real.log (2*Q:ℝ)*wt s (n/Q)+lw s (n/Q)) := by
  let j := n/Q
  have hj : 1 ≤ j := Nat.div_pos hn hq
  have he : n < (j+1)*Q := (Nat.div_lt_iff_lt_mul hq).mp (Nat.lt_succ_self _)
  have hx : n ≤ 2*Q*j := calc
    _ ≤ (j+1)*Q := he.le
    _ ≤ (2*j)*Q := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ac_rfl
  have hp := hq.trans_le hn
  have hu : Real.log n ≤ Real.log (2*Q:ℝ)+Real.log j := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hx)
  have hw : wt s n ≤ wt s Q * wt s j := by
    rw [←wt_mul,mul_comm]
    exact wt_anti hs (Nat.mul_pos hj hq) (Nat.div_mul_le_self n Q)
  calc
    _ ≤ (Real.log (2*Q:ℝ)+Real.log j) * (wt s Q*wt s j) :=
      mul_le_mul hu hw (wt_nonneg _ _) ((log_natCast_nonneg _).trans hu)
    _ = _ := by unfold lw; unfold j; ring

theorem log_progression (hs : 1 < s) (hq : 0 < Q)
    (S : Finset ℕ) (ha : ∀ n ∈ S, Q ≤ n ∧ n ≡ a [MOD Q]) :
    ∑ n ∈ S, lw s n ≤ wt s Q * ((Real.log (2*Q:ℝ)+Mang s)*Z s) := by
  have hinj : Set.InjOn (fun n => n/Q) (S : Set ℕ) := by
    intro x hx y hy he
    have hv : x%Q=y%Q := (ha x hx).2.trans (ha y hy).2.symm
    calc
      _ = Q*(x/Q)+x%Q := (Nat.div_add_mod _ _).symm
      _ = _ := by rw [show x/Q=y/Q from he,hv,Nat.div_add_mod]
  have hlog : 0 ≤ Real.log (2*Q:ℝ) := Real.log_nonneg (by
    exact_mod_cast (show 1 ≤ 2*Q by omega))
  apply (sum_le_sum (fun n hn => log_block hs hq (ha n hn).1)).trans
  rw [←mul_sum,sum_add_distrib,←mul_sum,add_mul _ (Mang s)]
  apply mul_le_mul_of_nonneg_left _ (wt_nonneg _ _)
  have h₁ := (wt_sum hs).sum_le_tsum (S.image fun n => n/Q) (fun n _ => wt_nonneg s n)
  have h₂ := log_total (S.image fun n => n/Q) hs
  rw [sum_image hinj] at h₁ h₂
  exact add_le_add (mul_le_mul_of_nonneg_left h₁ hlog) h₂

end
end

section
-- For each d coprime to Q, choose a factor m in each block such that d*m is in the prescribed
-- progression.
open Real Filter Topology ArithmeticFunction ArithmeticFunction.vonMangoldt
noncomputable section
theorem residue_exists {Q d : ℕ} (hq : 0 < Q) (hd : d.Coprime Q) (a : ℕ) :
    ∃ w : ℕ, w < Q ∧ d*w ≡ a [MOD Q] := by
  obtain ⟨z,hz,h⟩ := Nat.chineseRemainder hd 0 a
  obtain ⟨u,rfl⟩ := Nat.modEq_zero_iff_dvd.mp hz
  exact ⟨u%Q,Nat.mod_lt _ hq,((Nat.mod_modEq _ _).mul_left d).trans h⟩

def unitResidue (Q a d : ℕ) : ℕ :=
  if h : 0 < Q ∧ d.Coprime Q then (residue_exists h.1 h.2 a).choose else 0

def slot (Q a d j : ℕ) := (j+1)*Q + unitResidue Q a d

theorem slot_facts {Q d : ℕ} (hq : 0 < Q) (hd : d.Coprime Q) (a j : ℕ) :
    Q ≤ slot Q a d j ∧ slot Q a d j ≤ Q*(j+2) ∧ d*slot Q a d j ≡ a [MOD Q] := by
  have h₁ : unitResidue Q a d < Q ∧ d * unitResidue Q a d ≡ a [MOD Q] := by
    rw [unitResidue,dite_eq_left (And.intro hq hd)]
    exact (residue_exists hq hd a).choose_spec
  unfold slot
  refine ⟨?_,?_,?_⟩
  · rw [add_mul,one_mul]
    omega
  · rw [mul_add Q, mul_comm j.succ Q]
    rw [Nat.succ_eq_add_one,mul_add Q,mul_one]
    omega
  rw [mul_add,←mul_assoc]
  exact (Nat.ModEq.add (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left Q (d*(j+1))))
    h₁.2).trans (by rw [zero_add])

def tile (Q a : ℕ) (u : ℕ × ℕ) := (u.1,slot Q a u.1 u.2)

theorem tile_inj {Q : ℕ} (hq : 0 < Q) (a : ℕ) : Function.Injective (tile Q a) := by
  rintro ⟨d,j⟩ ⟨d',j'⟩ he
  simp only [tile,slot,Prod.mk.injEq] at he
  obtain ⟨rfl,he⟩ := he
  have := Nat.eq_of_mul_eq_mul_right hq (Nat.add_right_cancel he)
  exact Prod.ext rfl (Nat.add_right_cancel this)

end
end

section
-- Count the pairs just constructed alongside (p,1). Their second coordinates keep the two
-- families disjoint.
open Real Filter Topology ArithmeticFunction ArithmeticFunction.vonMangoldt
noncomputable section
def loadPairs (Q a : ℕ) (S D J : Finset ℕ) :=
  S.image (fun x => (x,1)) ∪ (D ×ˢ J).image (tile Q a)

variable {Q a : ℕ} {s : ℝ} {S D J : Finset ℕ}

theorem load_lower (hs : 1 < s) (hq : 1 < Q)
    (hD : ∀ n ∈ D, n.Coprime Q) (a : ℕ) (S J : Finset ℕ) :
    (∑ n ∈ S, pm s n) + wt s Q*((∑ n ∈ D, pm s n)* ∑ j ∈ J, wt s (j+2)) ≤
      ∑ u ∈ loadPairs Q a S D J, pairWt s u := by
  have hu : Disjoint (S.image (fun x => (x,1))) ((D ×ˢ J).image (tile Q a)) := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨n,_,rfl⟩ := mem_image.mp hx
    obtain ⟨⟨d,j⟩,hd,he⟩ := mem_image.mp hy
    have hh : slot Q a d j = 1 := congrArg Prod.snd he
    have := (slot_facts (by omega) (hD d (mem_product.mp hd).1) a j).1
    omega
  rw [loadPairs,sum_union hu,sum_image (show Set.InjOn (fun x : ℕ => (x,(1:ℕ))) (S : Set ℕ)
    from fun _ _ _ _ h => congrArg Prod.fst h),sum_image (tile_inj (by omega : 0<Q) a).injOn]
  apply add_le_add
  · exact le_of_eq (by simp [pairWt,wt_one])
  rw [sum_mul_sum,mul_sum,sum_product]
  refine sum_le_sum fun d hd => ?_
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  have hb := slot_facts (by omega) (hD d hd) a j
  have hw := wt_anti hs (by omega : 0 < slot Q a d j) hb.2.1
  rw [wt_mul] at hw
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hw (pm_nonneg s d)

theorem load_facts (hq : 1 < Q)
    (hS : ∀ n ∈ S, Q < n ∧ n ≡ a [MOD Q])
    (hD : ∀ n ∈ D, 0 < n ∧ n.Coprime Q) {u : ℕ × ℕ} (hu : u ∈ loadPairs Q a S D J) :
    Q ≤ u.1*u.2 ∧ u.1*u.2 ≡ a [MOD Q] := by
  rcases mem_union.mp hu with h|h
  · obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    simp only [mul_one]
    exact ⟨(hS p hp).1.le,(hS p hp).2⟩
  obtain ⟨⟨d,j⟩,hd,rfl⟩ := mem_image.mp h
  obtain ⟨hp,hc⟩ := hD d (mem_product.mp hd).1
  obtain ⟨hx,_,hy⟩ := slot_facts (by omega) hc a j
  exact ⟨hx.trans (Nat.le_mul_of_pos_left _ hp),hy⟩

theorem fill (hs : 1 < s) (hq : 1 < Q)
    (hS : ∀ n ∈ S, Q < n ∧ n ≡ a [MOD Q])
    (hD : ∀ n ∈ D, 0 < n ∧ n.Coprime Q) (J : Finset ℕ) :
    (∑ n ∈ S, pm s n) + wt s Q*((∑ n ∈ D, pm s n)* ∑ j ∈ J, wt s (j+2)) ≤
      wt s Q*((Real.log (2*Q:ℝ)+Mang s)*Z s) := by
  let P := loadPairs Q a S D J
  let X := P.image fun u => u.1*u.2
  refine (load_lower hs hq (fun n hn => (hD n hn).2) a S J).trans ?_
  apply (packed s P X ?_).trans (log_progression (a := a) hs (by omega) X ?_)
  · intro u hu
    exact ⟨mem_image_of_mem _ hu, (lt_of_lt_of_le (by omega : 0 < Q)
      (load_facts hq hS hD hu).1).ne'⟩
  intro n hn
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hn
  exact load_facts hq hS hD hu

end
end

section
-- The contribution of nonunits is at most 2*log Q. A prime power of exponent i with base
-- dividing Q divides Q^i and is at least 2^i.
open Real Filter Topology ArithmeticFunction ArithmeticFunction.vonMangoldt
noncomputable section
theorem sum_cover {ι κ : Type*} [DecidableEq ι] (S : Finset ι) (I : Finset κ)
    (F : κ → Finset ι) (w : ι → ℝ) (hw : ∀ a, 0 ≤ w a)
    (h : ∀ a ∈ S, w a ≠ 0 → ∃ i ∈ I, a ∈ F i) :
    ∑ a ∈ S, w a ≤ ∑ i ∈ I, ∑ a ∈ F i, w a := by
  have hn (a : ι) (i : κ) : 0 ≤ if a ∈ F i then w a else 0 := by
    split
    · exact hw _
    exact le_rfl
  calc
    _ ≤ ∑ a ∈ S, ∑ i ∈ I, if a ∈ F i then w a else 0 := by
      refine sum_le_sum fun a ha => ?_
      by_cases hz : w a = 0
      · exact hz.le.trans (sum_nonneg fun i _ => hn _ i)
      obtain ⟨i,hi,he⟩ := h a ha hz
      have hu := single_le_sum (s := I) (f := fun j => if a ∈ F j then w a else 0)
        (fun j _ => hn a j) hi
      rwa [ite_eq_left he] at hu
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun i _ => ?_
      rw [←sum_filter]
      exact sum_le_sum_of_subset_of_nonneg (fun a ha => (mem_filter.mp ha).2)
        (fun _ _ _ => hw _)

def layer (Q i : ℕ) := (Q^i).divisors.filter (fun d => 2^i ≤ d)

theorem in_layer {s : ℝ} {Q d : ℕ} (hq : 0 < Q) (hc : ¬d.Coprime Q)
    (hd : pm s d ≠ 0) : ∃ i < d, d ∈ layer Q i := by
  have hv := vonMangoldt_ne_zero_iff.mp (left_ne_zero_of_mul hd)
  obtain ⟨p,i,hp,_,rfl⟩ := (isPrimePow_nat_iff d).mp hv
  have he : p ∣ Q := by
    by_contra hn
    exact hc ((hp.coprime_iff_not_dvd.mpr hn).pow_left i)
  have hl := Nat.pow_le_pow_left hp.two_le i
  refine ⟨i,(Nat.lt_pow_self (by decide : 1 < 2)).trans_le hl,?_⟩
  exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨pow_dvd_pow_of_dvd he _,by positivity⟩,hl⟩

theorem layer_mass {s : ℝ} (hs : 1 < s) (Q i : ℕ) :
    ∑ n ∈ layer Q i, pm s n ≤ (i:ℝ)*(1/2)^i * Real.log Q := by
  calc
    _ ≤ ∑ n ∈ layer Q i, vonMangoldt n * (1/2)^i := by
      refine sum_le_sum fun n hn => mul_le_mul_of_nonneg_left ?_ vonMangoldt_nonneg
      have he := (mem_filter.mp hn).2
      have hn' := lt_of_lt_of_le (by positivity : 0 < 2^i) he
      apply (wt_le hs hn').trans
      rw [div_pow,one_pow]
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast he)
    _ = (∑ n ∈ layer Q i, vonMangoldt n) * (1/2)^i := (sum_mul _ _ _).symm
    _ ≤ (∑ n ∈ (Q^i).divisors, vonMangoldt n) * (1/2)^i :=
      mul_le_mul_of_nonneg_right (sum_le_sum_of_subset_of_nonneg
        (filter_subset _ _) (fun _ _ _ => vonMangoldt_nonneg)) (by positivity)
    _ = _ := by rw [vonMangoldt_sum,Nat.cast_pow,Real.log_pow]; ring

theorem nonunits {s : ℝ} (hs : 1 < s) {Q : ℕ} (hq : 0 < Q) (N : ℕ) :
    ∑ n ∈ range N with ¬n.Coprime Q, pm s n ≤ 2 * Real.log Q := by
  have hw : HasSum (fun i : ℕ => (i:ℝ)*(1/2)^i) 2 := by
    convert hasSum_coe_mul_geometric_of_norm_lt_one
      (by norm_num : ‖(1/2:ℝ)‖ < 1) using 1
    norm_num
  apply (sum_cover _ (range N) (layer Q) (pm s) (pm_nonneg s) ?_).trans
  · apply (sum_le_sum (fun i _ => layer_mass hs Q i)).trans
    rw [←sum_mul]
    exact mul_le_mul_of_nonneg_right ((hw.summable.sum_le_tsum _ (fun _ _ =>
      by positivity)).trans_eq hw.tsum_eq) (Real.log_natCast_nonneg Q)
  intro n hn h
  obtain ⟨hl,he⟩ := mem_filter.mp hn
  obtain ⟨i,hi,h₀⟩ := in_layer hq he h
  exact ⟨i,mem_range.mpr (hi.trans (mem_range.mp hl)),h₀⟩

end
end

section
-- Passing to the limit cancels the product of two singular sums. This gives a uniform bound for
-- all moduli simultaneously.
open Real Filter Topology ArithmeticFunction ArithmeticFunction.vonMangoldt
noncomputable section
variable {s : ℝ} {Q a : ℕ} {S : Finset ℕ}

theorem load_limit (hs : 1 < s) (hq : 1 < Q)
    (hS : ∀ n ∈ S, Q < n ∧ n ≡ a [MOD Q]) :
    (∑ n ∈ S, pm s n) + wt s Q *
      ((Mang s-2*Real.log Q)*(Z s-1)) ≤
    wt s Q*((Real.log (2*Q:ℝ)+Mang s)*Z s) := by
  have hZ : HasSum (fun j : ℕ => wt s (j+2)) (Z s-1) := by
    rw [hasSum_nat_add_iff 2,show ∑ i ∈ range 2, wt s i = 1 by
      rw [sum_range_succ,sum_range_one,wt_zero hs,wt_one,zero_add],sub_add_cancel]
    exact (wt_sum hs).hasSum
  have hM : HasSum (pm s) (Mang s) := (pm_sum hs).hasSum
  have h := (((hM.tendsto_sum_nat.sub_const (2*Real.log Q)).mul
    hZ.tendsto_sum_nat).const_mul (wt s Q)).const_add (∑ n ∈ S, pm s n)
  refine le_of_tendsto h (Eventually.of_forall fun N => ?_)
  let D := (range N).filter (fun n : ℕ => n.Coprime Q)
  have hl : ∑ n ∈ range N, pm s n - 2*Real.log Q ≤ ∑ n ∈ D, pm s n := by
    have hne := nonunits hs (by omega : 0 < Q) N
    have he := sum_filter_add_sum_filter_not (range N) (fun n => n.Coprime Q) (pm s)
    unfold D
    linarith
  have hd : ∀ d ∈ D, 0 < d ∧ d.Coprime Q := by
    intro d hd
    have hc := (mem_filter.mp hd).2
    refine ⟨?_,hc⟩
    by_contra! h₀
    rw [Nat.eq_zero_of_le_zero h₀,Nat.coprime_zero_left] at hc
    omega
  exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hl (sum_nonneg fun j _ => wt_nonneg s (j+2)))
    (wt_nonneg s Q))) (fill hs hq hS hd (range N))

theorem progression_bound (hs : 1 < s) (h₁ : (s-1)*Z s ≤ 2) (h₂ : (s-1)*Mang s ≤ 2)
    (hq : 1 < Q) (hS : ∀ n ∈ S, Q < n ∧ n ≡ a [MOD Q]) :
    (s-1)*(∑ n ∈ S, pm s n) ≤ (6+6*Real.log Q)/Q := by
  have hc := load_limit hs hq hS
  have hl : (∑ n ∈ S, pm s n) ≤
      wt s Q * ((2+3*Real.log Q)*Z s + Mang s) := by
    rw [Real.log_mul (by norm_num) (by positivity)] at hc
    have hh := Real.log_le_self (by norm_num : (0:ℝ) ≤ 2)
    have hd := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh (Z_nonneg s))
      (wt_nonneg s Q)
    have he := mul_nonneg (wt_nonneg s Q) (Real.log_natCast_nonneg Q)
    linarith only [hc,hd,he]
  have hp : 0 ≤ 2+3*Real.log Q := by have := Real.log_natCast_nonneg Q; linarith
  apply (mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ s-1)).trans
  rw [mul_left_comm]
  calc
    _ ≤ wt s Q * (6+6*Real.log Q) := by
      apply mul_le_mul_of_nonneg_left _ (wt_nonneg _ _)
      linarith only [mul_le_mul_of_nonneg_left h₁ hp,h₂]
    _ ≤ (1/(Q:ℝ)) * (6+6*Real.log Q) :=
      mul_le_mul_of_nonneg_right (wt_le hs (by omega))
        (by have := Real.log_natCast_nonneg Q; linarith)
    _ = _ := by ring

end
end

end PrimeClassWeights
