/-
Developed by Chen Yanxi (@yxchen-leo) with OpenAI Codex.
Ported and extended from Left to Solve, PR #416684 (b2cf4b7c1c159aa7f17e7a892832dfd81b4f7642).
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Apache-2.0. See notices/left-to-solve/SOURCE.md for the statement and the changes.
-/
module

public import Math.NumberTheory.OEISA396785.Records
public import Math.Library.NumberTheory.PrimeClassWeights

/-!
# Infinitely many primes avoid every division step of A381466

For s near one from above, the bound for each record after normalization is O(t^(-30)). The
number of records at each scale makes the sum over large scales small. This leaves missing
primes in a fixed reduced arithmetic progression above every cutoff.
-/

@[expose] public section

open Finset

open PrimeClassWeights

namespace OEISA396785

section
-- Allow the one small member of a progression separately, using p > M^32 and t^32 <= bottom*p.
open Real Filter Topology ArithmeticFunction ArithmeticFunction.vonMangoldt
noncomputable section
theorem log_denom {X Y : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    X * Real.log Y ≤ X^2+Y := by
  have h₀ := Real.log_le_self (Real.sqrt_nonneg Y)
  rw [Real.log_sqrt hy] at h₀
  nlinarith only [mul_le_mul_of_nonneg_left h₀ hx,Real.sq_sqrt hy,sq_nonneg (X-Real.sqrt Y)]

theorem high_loss {M D t C : ℕ} (hm : 0 < M) (hd : 0 < D) (ht : 0 < t)
    (hc : t^120 ≤ C*D) (hl : Real.log M ≤ 200*(t:ℝ)^80) :
    (M:ℝ)*t^30 * ((6+6*Real.log (↑(M*D):ℝ))/(↑(M*D):ℝ)) ≤
      6*(202*(C:ℝ)+1) := by
  have h₁ : (1:ℝ) ≤ t := by exact_mod_cast ht
  have h₂ : (t:ℝ)^120 ≤ (C:ℝ)*D := by exact_mod_cast hc
  have h₃ : (t:ℝ)^30*(1+Real.log M) ≤ 201*(C:ℝ)*D := by
    calc
      _ ≤ (t:ℝ)^30*(201*(t:ℝ)^80) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith only [hl,one_le_pow₀ h₁ (n := 80)]
      _ = 201*(t:ℝ)^110 := by ring
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ h₁
          (by decide : 110 ≤ 120)).trans h₂) (by norm_num)
  have h₄ : (t:ℝ)^30*Real.log D ≤ (C:ℝ)*D+D := by
    apply (log_denom (by positivity) (by positivity)).trans
    rw [←pow_mul]
    exact add_le_add ((pow_le_pow_right₀ h₁ (by decide : 30*2 ≤ 120)).trans h₂) le_rfl
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity),←mul_div_assoc]
  apply (div_le_iff₀ (by positivity)).mpr
  have hh := mul_le_mul_of_nonneg_left (add_le_add h₃ h₄) (show (0:ℝ) ≤ M by positivity)
  linarith only [hh]

theorem low_log {p M t : ℕ} (ht : 0 < t) (hm : 0 < M)
    (h : M^32 < p) (he : t^32 ≤ bottom*p) :
    (M:ℝ)*t^30 * Real.log p ≤ 32*(bottom:ℝ)*p := by
  have hp : 0 < p := by omega
  have hb : 1 ≤ bottom := Nat.mul_pos (by decide) scale_pos
  have hi : p*(M*t^30)^32 ≤ (bottom*p)^32 := calc
    _ = M^32*(t^32)^30*p := by ring
    _ ≤ p*(bottom*p)^30*p := Nat.mul_le_mul_right _
      (Nat.mul_le_mul h.le (Nat.pow_le_pow_left he 30))
    _ = p^2*(bottom*p)^30 := by ring
    _ ≤ (bottom*p)^2*(bottom*p)^30 :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left p hb) _)
    _ = _ := (pow_add _ 2 30).symm
  have hr : (p:ℝ) ≤ ((bottom:ℝ)*p/((M:ℝ)*t^30))^32 := by
    rw [div_pow,le_div_iff₀ (by positivity)]
    exact_mod_cast hi
  have hx := Real.log_le_log (by positivity) hr
  rw [Real.log_pow] at hx
  have hu := hx.trans (mul_le_mul_of_nonneg_left (Real.log_le_self (by positivity))
    (by positivity))
  rw [←mul_div_assoc,le_div_iff₀ (by positivity)] at hu
  rw [mul_comm, mul_assoc (32:ℝ)]
  push_cast at hu
  exact hu

theorem low_loss {p M t : ℕ} {s : ℝ} (hs : 1 < s) (hs' : s ≤ 2)
    (ht : 0 < t) (hm : 0 < M) (h : M^32 < p) (he : t^32 ≤ bottom*p) :
    (M:ℝ)*t^30*((s-1)*pm s p) ≤ 32*(bottom:ℝ) := by
  have hp : 0 < p := by omega
  have hh : (s-1)*pm s p ≤ Real.log p / p := calc
    _ ≤ pm s p := mul_le_of_le_one_left (pm_nonneg s p) (by linarith)
    _ ≤ Real.log p * (1/(p:ℝ)) := mul_le_mul vonMangoldt_le_log (wt_le hs hp)
      (wt_nonneg s p) (Real.log_natCast_nonneg p)
    _ = _ := by ring
  apply (mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ (M:ℝ)*t^30)).trans
  rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
  exact low_log ht hm h he

end
end

section
-- The total weight of one record after normalization by M*(s-1) is O(t^(-30)).
open Real Filter Topology ArithmeticFunction ArithmeticFunction.vonMangoldt
noncomputable section
def pay (M : ℕ) (s : ℝ) (p : ℕ) := (M:ℝ)*((s-1)*pm s p)

theorem pay_nonneg (M : ℕ) {s : ℝ} (hs : 1 < s) (p : ℕ) : 0 ≤ pay M s p :=
  mul_nonneg (by positivity) (mul_nonneg (by linarith) (pm_nonneg s p))

def price (C : ℕ) := 6*(202*(C:ℝ)+1)+32*(bottom:ℝ)

theorem price_pos (C : ℕ) : 0 < price C := by unfold price; positivity

structure Near (s : ℝ) : Prop where
  lo : 1 < s
  hi : s ≤ 2
  z : (s-1)*Z s ≤ 2
  l : (s-1)*Mang s ≤ 2

theorem often : ∀ᶠ s : ℝ in 𝓝[>] 1, Near s := by
  filter_upwards [near_bounds] with s hs
  exact ⟨hs.1,hs.2.1,hs.2.2.1,hs.2.2.2⟩

theorem small_members {M D t : ℕ} {s : ℝ} {S : Finset ℕ} (h : Near s) (hm : 0 < M)
    (ht : 0 < t) (h₁ : ∀ p ∈ S, M^32 < p ∧ t^32 ≤ bottom*p ∧ p ≤ M*D)
    (h₂ : ∀ p ∈ S, ∀ q ∈ S, p ≡ q [MOD M*D]) :
    (M:ℝ)*t^30*((s-1)*(∑ p ∈ S, pm s p)) ≤ 32*(bottom:ℝ) := by
  rcases S.eq_empty_or_nonempty with he | ⟨p,hp⟩
  · rw [he,sum_empty,mul_zero,mul_zero]
    positivity
  have ha := h₁ p hp
  rw [sum_eq_single_of_mem p hp]
  · exact low_loss h.lo h.hi ht hm ha.1 ha.2.1
  intro q hq hn
  have hb := h₁ q hq
  have he := Nat.ModEq.sub_right (by omega : 1 ≤ p) (by omega : 1 ≤ q)
    (h₂ p hp q hq)
  have := he.eq_of_lt_of_lt (by omega) (by omega)
  omega

theorem cluster_bound {M D t C : ℕ} {s : ℝ} {S : Finset ℕ} (h : Near s)
    (hm : 1 < M) (hd : 0 < D) (ht : 0 < t)
    (hc : t^120 ≤ C*D) (hl : Real.log M ≤ 200*(t:ℝ)^80)
    (h₁ : ∀ p ∈ S, M^32 < p ∧ t^32 ≤ bottom*p)
    (h₂ : ∀ p ∈ S, ∀ q ∈ S, p ≡ q [MOD M*D]) :
    (∑ p ∈ S, pay M s p) ≤ price C/(t:ℝ)^30 := by
  have hm' : 0 < M := by omega
  have hq : 1 < M*D := hm.trans_le (Nat.le_mul_of_pos_right _ hd)
  rcases S.eq_empty_or_nonempty with he|⟨a,ha⟩
  · rw [he,sum_empty]
    exact div_nonneg (price_pos C).le (by positivity)
  let A := S.filter fun p => M*D < p
  let B := S.filter fun p => ¬M*D < p
  have hx : ∀ p ∈ A, M*D < p ∧ p ≡ a [MOD M*D] :=
    fun p hp => ⟨(mem_filter.mp hp).2,h₂ p (mem_filter.mp hp).1 a ha⟩
  have hu := (mul_le_mul_of_nonneg_left (progression_bound h.lo h.z h.l hq hx)
    (show 0 ≤ (M:ℝ)*t^30 by positivity)).trans (high_loss hm' hd ht hc hl)
  have hv : ∀ p ∈ B, M^32 < p ∧ t^32 ≤ bottom*p ∧ p ≤ M*D := by
    intro p hp
    obtain ⟨hS,hp'⟩ := mem_filter.mp hp
    exact ⟨(h₁ p hS).1,(h₁ p hS).2,le_of_not_gt hp'⟩
  have hw := small_members h hm' ht hv (fun p hp q hq' =>
    h₂ p (mem_filter.mp hp).1 q (mem_filter.mp hq').1)
  rw [le_div_iff₀ (by positivity)]
  unfold pay
  rw [←mul_sum,←mul_sum,←sum_filter_add_sum_filter_not S (fun p => M*D < p)]
  apply le_trans _ (add_le_add hu hw)
  unfold A B
  exact le_of_eq (by ring)

end
end

section
-- Summing O(t^26) records leaves a convergent fourth-power tail.
open Real Filter Topology ArithmeticFunction ArithmeticFunction.vonMangoldt
noncomputable section
def enclosed (t : ℕ) (p : ℕ) := ∃ z ∈ table t, occurs t z p

def gapEstimate (C : ℕ) : Prop :=
  ∀ {p U V t : ℕ} {z : Record}, Class p U V → occurs t z p → t^120 ≤ C*modulus (U*V) z

theorem for_record {M C U V a t : ℕ} {s : ℝ} {S : Finset ℕ} {z : Record}
    (h : Near s) (hc : gapEstimate C) (f : Class a U V) (hM : M=U*V)
    (hm : 1 < M) (ht : 0 < t) (hl : Real.log M ≤ 200*(t:ℝ)^80)
    (hS : ∀ p ∈ S, M^32 < p ∧ p ≡ a [MOD M] ∧ occurs t z p) :
    (∑ p ∈ S, pay M s p) ≤ price C/(t:ℝ)^30 := by
  subst M
  rcases S.eq_empty_or_nonempty with he | ⟨x,hx⟩
  · rw [he,sum_empty]
    exact div_nonneg (price_pos C).le (by positivity)
  obtain ⟨_,hg,hz⟩ := hS x hx
  refine cluster_bound h hm (hz.pos _) ht (hc (f.shift hg) hz) hl ?_ ?_
  · exact fun p hp => ⟨(hS p hp).1,(hS p hp).2.2.1⟩
  intro p hp q hq
  obtain ⟨_,h₁,h₂⟩ := hS p hp
  obtain ⟨_,h₃,h₄⟩ := hS q hq
  exact h₂.congr h₄ (h₁.trans h₃.symm)

theorem for_band {M C A U V a t : ℕ} {s : ℝ} {S : Finset ℕ}
    (h : Near s) (hc : gapEstimate C) (f : Class a U V) (hM : M=U*V)
    (hm : 1 < M) (ht : 0 < t) (hl : Real.log M ≤ 200*(t:ℝ)^80)
    (hA : (table t).card ≤ A*t^26)
    (hS : ∀ p ∈ S, M^32 < p ∧ p ≡ a [MOD M] ∧ enclosed t p) :
    (∑ p ∈ S, pay M s p) ≤ ((A:ℝ)*price C)*(1/(t:ℝ)^4) := by
  classical
  let F (z : Record) := S.filter (occurs t z)
  have hg : ∀ p ∈ S, pay M s p ≠ 0 → ∃ z ∈ table t, p ∈ F z := by
    intro p hp _
    obtain ⟨z,hz,hp'⟩ := (hS p hp).2.2
    exact ⟨z,hz,mem_filter.mpr ⟨hp,hp'⟩⟩
  refine (sum_cover S _ _ _ (pay_nonneg M h.lo) hg).trans ?_
  calc
    _ ≤ ∑ _z ∈ table t, price C/(t:ℝ)^30 := by
      refine sum_le_sum fun z _ => for_record (z := z) h hc f hM hm ht hl ?_
      intro p hp
      obtain ⟨hp,he⟩ := mem_filter.mp hp
      exact ⟨(hS p hp).1,(hS p hp).2.1,he⟩
    _ = ((table t).card : ℝ) * (price C/(t:ℝ)^30) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ((A:ℝ)*t^26)*(price C/(t:ℝ)^30) := mul_le_mul_of_nonneg_right
      (by exact_mod_cast hA) (div_nonneg (price_pos C).le (by positivity))
    _ = _ := by field_simp

end
end

section
open Real Filter Topology ArithmeticFunction ArithmeticFunction.vonMangoldt
noncomputable section
def tailSmall (K : ℝ) (T : ℕ) : Prop :=
  ∀ I : Finset ℕ, (∀ t ∈ I, T ≤ t) → ∑ t ∈ I, K * (1/(t:ℝ)^4) < 1/2

theorem choose_tail {K : ℝ} (hK : 0 ≤ K) : ∃ T : ℕ, 8^64 ≤ T ∧ tailSmall K T := by
  let f := fun n : ℕ => K * (1/(n:ℝ)^4)
  have hf : Summable f :=
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 4)).mul_left K
  have ht := hf.hasSum.tendsto_sum_nat.eventually
    (lt_mem_nhds (show (∑' n, f n)-1/2 < ∑' n, f n by linarith))
  obtain ⟨T,h₀,h₁⟩ := ((eventually_ge_atTop (8^64)).and ht).exists
  refine ⟨T,h₀,fun I hI => ?_⟩
  have hd : Disjoint (range T) I :=
    disjoint_left.mpr fun n hn hi => (mem_range.mp hn).not_ge (hI n hi)
  have hh := hf.sum_le_tsum (range T ∪ I) (fun n _ => by unfold f; positivity)
  rw [sum_union hd] at hh
  change (∑' n, f n)-1/2 < ∑ n ∈ range T, f n at h₁
  change ∑ n ∈ I, f n < 1/2
  linarith only [h₁,hh]

theorem finite_bands {T : ℕ} {S : Finset ℕ}
    (hS : ∀ p ∈ S, ∃ t ≥ T, enclosed t p) :
    ∃ I : Finset ℕ, (∀ t ∈ I, T ≤ t) ∧ ∀ p ∈ S, ∃ t ∈ I, enclosed t p := by
  induction S using Finset.induction_on with
  | empty => exact ⟨∅,by simp⟩
  | @insert x S hx ih =>
    obtain ⟨t,ht,he⟩ := hS x (mem_insert_self _ _)
    obtain ⟨I,hI,hw⟩ := ih (fun p hp => hS p (mem_insert_of_mem hp))
    refine ⟨insert t I,?_,?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl | h
      · exact ht
      exact hI _ h
    intro p hp
    rcases mem_insert.mp hp with rfl|h
    · exact ⟨t,mem_insert_self _ _,he⟩
    obtain ⟨j,hj,hp'⟩ := hw p h
    exact ⟨j,mem_insert_of_mem hj,hp'⟩

end
end

section
-- Once the threshold T is chosen, the total weight of hits above a fixed initial cutoff is
-- strictly less than one half.
open Real Filter Topology ArithmeticFunction ArithmeticFunction.vonMangoldt
noncomputable section
theorem one_lt_base {T : ℕ} (ht : 0 < T) : 1 < base T := by
  have : 1 < 10*T^40 := by have h := one_le_pow₀ (show 1 ≤ T from ht) (n := 40); omega
  exact (Nat.one_lt_factorial.mpr this).trans_le (Nat.le_self_pow (by decide) _)

theorem upper {T C A U V a : ℕ} {s : ℝ} {S : Finset ℕ}
    (hT : 8^64 ≤ T) (htail : tailSmall ((A:ℝ)*price C) T)
    (hc : gapEstimate C) (hA : ∀ t : ℕ, 0 < t → (table t).card ≤ A*t^26)
    (f : Class a U V) (hM : U*V=base T) (h : Near s)
    (hS : ∀ p ∈ S, (U*V)^32 < p ∧ p ≡ a [MOD U*V] ∧
      6*T^40+300 < p ∧ p.Prime ∧ ¬InSeq p) :
    ∑ p ∈ S, pay (U*V) s p < 1/2 := by
  classical
  have ht : 0 < T := by omega
  have hm : 1 < U*V := hM.symm ▸ one_lt_base ht
  have he : ∀ p ∈ S, ∃ t ≥ T, enclosed t p := by
    intro p hp
    obtain ⟨_,ha,hl,hp',hs⟩ := hS p hp
    exact cover hT (f.context hM ht ha hl) hp' hs
  obtain ⟨I,hI,hu⟩ := finite_bands he
  let F (t : ℕ) := S.filter (enclosed t)
  have hw : ∀ p ∈ S, pay (U*V) s p ≠ 0 → ∃ t ∈ I, p ∈ F t := by
    intro p hp _
    obtain ⟨t,hi,he⟩ := hu p hp
    exact ⟨t,hi,mem_filter.mpr ⟨hp,he⟩⟩
  apply (sum_cover S I F _ (pay_nonneg _ h.lo) hw).trans_lt
  apply lt_of_le_of_lt _ (htail I hI)
  refine sum_le_sum fun t hi => ?_
  have h₀ := hI t hi
  have h₁ := ht.trans_le h₀
  have hl : Real.log (U*V : ℕ) ≤ 200*(t:ℝ)^80 := by
    rw [hM]
    exact (base_log ht).trans (by gcongr)
  refine for_band h hc f rfl hm h₁ hl (hA t h₁) ?_
  intro p hp
  obtain ⟨hp,hp'⟩ := mem_filter.mp hp
  exact ⟨(hS p hp).1,(hS p hp).2.1,hp'⟩

end
end

section
-- Large primes in the base class have more weight than all the possible hits. This holds beyond
-- every prescribed cutoff.
open Real Filter Topology ArithmeticFunction ArithmeticFunction.vonMangoldt
noncomputable section
theorem enough {s : ℝ} {M : ℕ} {S : Finset ℕ} (h : Near s) (hm : 0 < M)
    (hs : (2*(M:ℝ))⁻¹ / (s-1) < ∑ n ∈ S, pm s n) :
    1/2 < ∑ n ∈ S, pay M s n := by
  have h₀ := sub_pos.mpr h.lo
  rw [div_lt_iff₀ h₀] at hs
  unfold pay
  rw [←mul_sum,←mul_sum]
  calc
    _ = (M:ℝ) * (2*(M:ℝ))⁻¹ := by field_simp
    _ < _ := mul_lt_mul_of_pos_left (hs.trans_eq (mul_comm _ _)) (by positivity)

theorem concentrated : ∃ T a : ℕ, 8^64 ≤ T ∧ a.Coprime (base T) ∧
    ∀ N : ℕ, ∃ p > N, p ≡ a [MOD base T] ∧ InSeq p := by
  obtain ⟨C,_,hc⟩ := large_modulus
  obtain ⟨A,hA⟩ := count_table
  obtain ⟨T,hT,htail⟩ := choose_tail (mul_nonneg (Nat.cast_nonneg A) (price_pos C).le)
  obtain ⟨a,U,V,f,hM⟩ := base_exists T
  refine ⟨T,a,hT,by rw [←hM]; exact f.base_coprime,?_⟩
  intro N
  have hm : 0 < U*V := by rw [hM]; exact base_pos T
  obtain ⟨s,hs,S,hS,hl⟩ := (often.and (plentiful hm f.base_coprime
    (max N (max ((U*V)^32) (6*T^40+300))))).exists
  by_contra! hx
  have hu := upper (S := S) hT htail hc hA f hM hs
  apply (enough hs hm hl).not_ge
  apply le_of_lt
  apply hu
  intro p hp
  obtain ⟨ht,hp',ha⟩ := hS p hp
  exact ⟨by omega,ha,by omega,hp',hx p (by omega) (by rwa [←hM])⟩

theorem infinite : Set.Infinite {p : ℕ | InSeq p} := by
  obtain ⟨_,_,_,_,h⟩ := concentrated
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨p,hp,_,he⟩ := h N
  exact ⟨p,he,hp⟩

end
end

end OEISA396785
