/-
Developed by Chen Yanxi (@yxchen-leo) with OpenAI Codex.
Ported and extended from Left to Solve, PR #416684 (b2cf4b7c1c159aa7f17e7a892832dfd81b4f7642).
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Apache-2.0. See notices/left-to-solve/SOURCE.md for the statement and the changes.
-/
module

public import Math.NumberTheory.OEISA396785.Infinitude

/-!
# Missing primes in the division steps of A381466

Iterating the least larger member exhausts A396785. Any product of two members is an addition
step. A fixed congruence class contains enough missing primes for the inverse power series
over the increasing enumeration to converge exactly for exponents greater than one.
-/

@[expose] public section

open Finset

open PrimeClassWeights

namespace OEISA396785

section
theorem exists_larger (p : ℕ) : ∃ q, p < q ∧ InSeq q := by
  obtain ⟨q,hq,hp⟩ := infinite.exists_gt p
  exact ⟨q,hp,hq⟩

def nextMember (p : ℕ) : ℕ := nextAfter p (exists_larger p)

theorem nextMember_spec (p : ℕ) : p < nextMember p ∧ InSeq (nextMember p) ∧
    ∀ q, p < q → InSeq q → nextMember p ≤ q :=
  nextAfter_spec p (exists_larger p)

theorem strictly_more (p : ℕ) (_ : InSeq p) : ∃ q : ℕ, p < q ∧ InSeq q :=
  ⟨nextMember p,(nextMember_spec p).1,(nextMember_spec p).2.1⟩
end

end OEISA396785

namespace OEISA396785

def term : ℕ → ℕ
  | 0 => nextMember 0
  | i+1 => nextMember (term i)

theorem term_mem (n : ℕ) : InSeq (term n) := by
  cases n with
  | zero => exact (nextMember_spec 0).2.1
  | succ i => exact (nextMember_spec (term i)).2.1

theorem term_mono : StrictMono term :=
  strictMono_nat_of_lt_succ fun i => (nextMember_spec (term i)).1

theorem term_above (n : ℕ) : n < term n := by
  induction n with
  | zero => exact (nextMember_spec 0).1
  | succ i ih => exact (Nat.succ_le_of_lt ih).trans_lt (term_mono (Nat.lt_succ_self i))

theorem term_all {p : ℕ} (hp : InSeq p) : ∃! i, term i = p := by
  have hex : ∃ n, p ≤ term n := ⟨p,(term_above _).le⟩
  refine ⟨Nat.find hex,?_,?_⟩
  · have h₀ := Nat.find_spec hex
    have hmin : ∀ i, i < Nat.find hex → term i < p :=
      fun i hi => lt_of_not_ge (Nat.find_min hex hi)
    generalize Nat.find hex = n at h₀ hmin ⊢
    refine Nat.le_antisymm ?_ h₀
    cases n with
    | zero => exact (nextMember_spec 0).2.2 p hp.1.pos hp
    | succ i => exact (nextMember_spec (term i)).2.2 p (hmin i (Nat.lt_succ_self _)) hp
  · intro i hi
    have h := Nat.find_min' hex hi.ge
    have hu := Nat.find_spec hex
    exact Nat.le_antisymm (term_mono.le_iff_le.mp (hi.le.trans hu)) h

theorem term_range : Set.range term = {p | InSeq p} := by
  ext p
  exact ⟨by rintro ⟨i,rfl⟩; exact term_mem i, fun hp => (term_all hp).exists⟩

theorem product_addition {p q : ℕ} (hp : InSeq p) (hq : InSeq q) : d (p*q) = 1 := by
  have h : 0 < p*q := Nat.mul_pos hp.1.pos hq.1.pos
  have h₁ := d_pos h
  by_contra he
  have hd : 1 < d (p*q) := by omega
  have hm := restored h hd
  have hw := above (p*q)
  have hp' := hp.1.dvd_mul.mp (hm.symm ▸ dvd_mul_right p q : p ∣ d (p*q)*b (p*q))
  rcases hp' with ⟨x,hx⟩ | ⟨x,hx⟩
  · rw [hx,mul_assoc] at hm
    have hq' := Nat.eq_of_mul_eq_mul_left hp.1.pos hm
    have hz : b (p*q) ∣ q := (dvd_mul_left _ _).trans (dvd_of_eq hq')
    exact hq.2 p hp.1.one_lt (((Nat.dvd_prime hq.1).mp hz).resolve_left hw.ne')
  · rw [hx,mul_left_comm] at hm
    have hq' := Nat.eq_of_mul_eq_mul_left hp.1.pos hm
    have hz : d (p*q) ∣ q := (dvd_mul_right _ _).trans (dvd_of_eq hq')
    have ht := ((Nat.dvd_prime hq.1).mp hz).resolve_left hd.ne'
    have hh := restored h hd
    rw [ht, mul_comm p q] at hh
    exact hp.2 q hq.1.one_lt (Nat.eq_of_mul_eq_mul_left hq.1.pos hh)

theorem odd {p : ℕ} (hp : InSeq p) : Odd p := by
  apply hp.1.odd_of_ne_two
  rintro rfl
  exact hp.2 2 (by decide) (by decide)

theorem many_odd_semiprimes :
    Set.Infinite {n : ℕ | Odd n ∧ d n = 1 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ n = p*q} := by
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨p,hl,hp⟩ := exists_larger N
  let q := nextMember p
  have hq : InSeq q := (nextMember_spec p).2.1
  exact ⟨p*q,⟨(odd hp).mul (odd hq),product_addition hp hq,
    p,q,hp.1,hq.1,(nextMember_spec p).1,rfl⟩,
    hl.trans_le (Nat.le_mul_of_pos_right _ hq.1.pos)⟩

end OEISA396785

open Finset
namespace OEISA396785
open Real Filter Topology ArithmeticFunction ArithmeticFunction.vonMangoldt
noncomputable section

theorem three_quarters {Q a : ℕ} (hq : 0 < Q) (ha : a.Coprime Q) (N : ℕ) :
    ∀ᶠ s : ℝ in 𝓝[>] 1, ∃ S : Finset ℕ,
      (∀ n ∈ S, N < n ∧ n.Prime ∧ n ≡ a [MOD Q]) ∧ 3/4 < ∑ n ∈ S, pay Q s n := by
  have hq' : (0:ℝ) < Q := by exact_mod_cast hq
  have hφ : (0:ℝ) < Q.totient := by exact_mod_cast (Nat.totient_pos.mpr hq)
  have ht : (3/4)/(Q:ℝ) < (Q.totient:ℝ)⁻¹ := by
    rw [←one_div,div_lt_div_iff₀ hq' hφ]
    have hu : (Q.totient:ℝ) ≤ Q := by exact_mod_cast Nat.totient_le Q
    linarith
  filter_upwards [self_mem_nhdsWithin,class_weight_above hq ha N ht] with s hs he
  obtain ⟨S,hS,hl⟩ := he
  refine ⟨S,hS,?_⟩
  have hs' : 1 < s := hs
  rw [div_lt_iff₀ (sub_pos.mpr hs'),div_lt_iff₀ hq'] at hl
  unfold pay
  rw [←mul_sum,←mul_sum]
  calc
    _ < ((∑ n ∈ S, pm s n)*(s-1))*(Q:ℝ) := hl
    _ = _ := by ring

theorem abundant :
    ∃ a M : ℕ, 1 < M ∧ a.Coprime M ∧ ∀ N : ℕ,
      ∀ᶠ s : ℝ in 𝓝[>] 1, ∃ S : Finset ℕ,
        (∀ n ∈ S, N < n ∧ n ≡ a [MOD M] ∧ InSeq n) ∧
        1/4 < ∑ n ∈ S, pay M s n := by
  classical
  obtain ⟨C,_,hc⟩ := large_modulus
  obtain ⟨A,hA⟩ := count_table
  obtain ⟨T,hT,htail⟩ := choose_tail (mul_nonneg (Nat.cast_nonneg A) (price_pos C).le)
  obtain ⟨a,U,V,f,hM⟩ := base_exists T
  have hm : 1 < U*V := by rw [hM]; exact one_lt_base (by omega)
  refine ⟨a,U*V,hm,f.base_coprime,?_⟩
  intro N
  filter_upwards [often,three_quarters (by omega : 0 < U*V) f.base_coprime
    (max N (max ((U*V)^32) (6*T^40+300)))] with s hs he
  obtain ⟨S,hS,hl⟩ := he
  have hh : ∑ n ∈ S.filter (fun n => ¬InSeq n), pay (U*V) s n < 1/2 := by
    apply upper hT htail hc hA f hM hs
    intro p hp
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hp
    obtain ⟨hx,hp',ha⟩ := hS p h₁
    exact ⟨by omega,ha,by omega,hp',h₂⟩
  refine ⟨S.filter InSeq,?_,?_⟩
  · intro n hn
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hn
    obtain ⟨hx,_,ha⟩ := hS n h₁
    exact ⟨by omega,ha,h₂⟩
  have hw := sum_filter_add_sum_filter_not S InSeq (pay (U*V) s)
  linarith only [hw,hl,hh]

theorem pay_le_reciprocal {M n : ℕ} {s : ℝ} (hs : 1 < s) (hn : 0 < n) :
    pay M s n ≤ (M:ℝ) * (1/(n:ℝ)) := by
  have hn' : 0 < (n:ℝ) := by positivity
  have ho : 0 < (n:ℝ)^(s-1) := by positivity
  have hr : (s-1)*Real.log n ≤ (n:ℝ)^(s-1) := by
    rw [←Real.log_rpow hn']
    exact Real.log_le_self ho.le
  have he : (n:ℝ)^s = (n:ℝ)^(s-1) * n := by
    rw [←Real.rpow_add_one hn'.ne',sub_add_cancel]
  unfold pay pm wt
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ = (s-1)*vonMangoldt n / (n:ℝ)^s := by ring
    _ ≤ (n:ℝ)^(s-1)/(n:ℝ)^s := by
      exact div_le_div_of_nonneg_right
        ((mul_le_mul_of_nonneg_left vonMangoldt_le_log (sub_nonneg.mpr hs.le)).trans hr)
        (by positivity)
    _ = 1/(n:ℝ) := by rw [he]; field_simp

theorem reciprocal_tail :
    ∃ a M : ℕ, 1 < M ∧ a.Coprime M ∧ ∀ N : ℕ, ∃ S : Finset ℕ,
      (∀ n ∈ S, N < n ∧ n ≡ a [MOD M] ∧ InSeq n) ∧
      1/(4*(M:ℝ)) < ∑ n ∈ S, 1/(n:ℝ) := by
  obtain ⟨a,M,hM,ha,h⟩ := abundant
  refine ⟨a,M,hM,ha,fun N => ?_⟩
  obtain ⟨s,hs,S,hS,hw⟩ := (often.and (h N)).exists
  refine ⟨S,hS,?_⟩
  have hl : (1:ℝ)/4 < (M:ℝ) * ∑ n ∈ S, 1/(n:ℝ) := by
    rw [mul_sum]
    exact hw.trans_le (sum_le_sum fun n hn => pay_le_reciprocal hs.lo (hS n hn).2.2.1.pos)
  have hp : 0 < M := by omega
  rw [←div_div,div_lt_iff₀ (show (0:ℝ) < M by positivity), mul_comm _ (M:ℝ)]
  exact hl

theorem reciprocal_not_summable :
    ¬ Summable (fun n : ℕ => if member n then 1/(n:ℝ) else 0) := by
  obtain ⟨a,M,hM,_ha,h⟩ := reciprocal_tail
  let f := fun n : ℕ => if member n then 1/(n:ℝ) else 0
  intro hf
  have hf' : Summable f := hf
  have hp : 0 < M := by omega
  have hδ : (0:ℝ) < 1/(4*(M:ℝ)) := by positivity
  obtain ⟨N,hN⟩ := (hf'.hasSum.tendsto_sum_nat.eventually
    (lt_mem_nhds (sub_lt_self (∑' n, f n) hδ))).exists
  obtain ⟨S,hS,hlarge⟩ := h N
  have hd : Disjoint (range N) S :=
    disjoint_left.mpr fun n hn hm => (mem_range.mp hn).not_ge (hS n hm).1.le
  have hu := hf'.sum_le_tsum (range N ∪ S) (fun n _ => by unfold f; split <;> positivity)
  have he : ∑ n ∈ S, f n = ∑ n ∈ S, 1/(n:ℝ) := by
    refine sum_congr rfl fun n hn => ?_
    simp [f,(member_correct n).mpr (hS n hn).2.2]
  rw [sum_union hd,he] at hu
  change (∑' n, f n)-1/(4*(M:ℝ)) < ∑ n ∈ range N, f n at hN
  linarith only [hN,hu,hlarge]

end
end OEISA396785

namespace OEISA396785
theorem term_reciprocal_not_summable :
    ¬ Summable (fun i : ℕ => 1 / (term i : ℝ)) := by
  let f := fun n : ℕ => if member n then 1/(n:ℝ) else 0
  have h₀ : ∀ n ∉ Set.range term, f n = 0 := by
    intro n hn
    rw [term_range] at hn
    change ¬InSeq n at hn
    simp [f, member_correct, hn]
  have he : f ∘ term = fun i : ℕ => 1 / (term i : ℝ) := by
    funext i
    simp [Function.comp,f,member_correct,term_mem]
  intro h
  rw [←he] at h
  exact reciprocal_not_summable ((term_mono.injective.summable_iff h₀).mp h)

theorem term_summable_iff (s : ℝ) :
    Summable (fun i : ℕ => 1 / (term i : ℝ)^s) ↔ 1 < s := by
  refine ⟨fun h => ?_, fun h => (Real.summable_one_div_nat_rpow.mpr h).comp_injective
    term_mono.injective⟩
  by_contra! hs
  refine term_reciprocal_not_summable
    (Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_) h)
  have hp : (1:ℝ) ≤ term i := by exact_mod_cast (term_mem i).1.pos
  have ht : 0 < (term i:ℝ) := by linarith
  have hl := Real.rpow_le_rpow_of_exponent_le hp hs
  rw [Real.rpow_one] at hl
  exact one_div_le_one_div_of_le (by positivity) hl

/-- A least strictly larger member exists above every natural bound. -/
theorem least_greater (N : ℕ) :
    ∃ q : ℕ, N < q ∧ InSeq q ∧ ∀ p : ℕ, N < p → InSeq p → q ≤ p :=
  ⟨nextMember N,nextMember_spec N⟩

/-- An increasing enumeration of all members with the exact convergence range. -/
theorem enumeration :
    ∃ u : ℕ → ℕ, StrictMono u ∧ Set.range u = {p | InSeq p} ∧
      ∀ s : ℝ, Summable (fun i : ℕ => 1 / (u i : ℝ)^s) ↔ 1 < s :=
  ⟨term,term_mono,term_range,term_summable_iff⟩

end OEISA396785
