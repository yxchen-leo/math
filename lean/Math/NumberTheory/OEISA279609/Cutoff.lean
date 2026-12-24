module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.NumberTheory.OEISA279609.Finite
public import Math.NumberTheory.OEISA279609.Enumeration
public import Math.NumberTheory.OEISA279609.Extended

@[expose] public section

/-!
# Exact cutoff and separation

One extra prime from the extended certificate bounds every unused layer.
The interlacing of maximizers does not need any hypothesis about ties
following the verified prefix.
-/
namespace A279609Cutoff
open A279609Certificate A279609Trace A279609StepProof A279609Terminal
open A279609Product Real CA279609 A279609Enumeration OMA.S_oeis_a279609

noncomputable def tau := log (1+1/(65536:ℝ)) / log 65536

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem split :
    A279609Extended.factors =
      multipliers.drop 2 ++ 65537 :: A279609Extended.factors.drop 6662 := by
  decide +kernel

private theorem after_steps {u : ℕ} (a b : List ℕ)
    (hs : Steps u (a ++ b)) : Steps (u*a.prod) b := by
  induction a generalizing u with
  | nil => simpa using hs
  | cons p ps ih =>
    rw [List.prod_cons,← Nat.mul_assoc]
    exact ih hs.2.2

theorem next_best : Best endpoint 65537 := by
  have hs := A279609Extended.steps
  rw [split] at hs
  have hh := after_steps _ _ hs
  have hv : endpoint = 12 * (multipliers.drop 2).prod := by
    unfold endpoint
    conv_lhs => rw [show multipliers = 3 :: 2 :: multipliers.drop 2 from rfl,
      List.prod_cons,List.prod_cons,← Nat.mul_assoc,← Nat.mul_assoc]
  rw [hv]
  exact hh.1

theorem terminal_ceiling :
    ∃ t : ℝ, t < tau ∧ ∀ q : ℕ, q.Prime → nextRate endpoint q ≤ t := by
  have hp := next_best.1
  refine ⟨nextRate endpoint 65537,?_,fun q hq => ?_⟩
  · simpa only [tau,Nat.cast_ofNat] using
      rate_beyond (by decide : 1 < 65536) hp (by decide) (endpoint.factorization 65537)
  · by_cases heq : q = 65537
    · subst q; exact le_rfl
    · exact (next_best.2 q hq heq).le

theorem last_above : tau < rate 2 18 := by
  have hs : ArithmeticFunction.sigma 1 (2^18) = 524287 := by
    rw [ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two]
    decide +kernel
  rw [rate_formula Nat.prime_two,hs]
  push_cast
  unfold tau
  have hlog : log 65536 = 16 * log 2 := by
    rw [show (65536:ℝ) = 2^16 by norm_num,log_pow]
    norm_num
  rw [hlog, div_mul_eq_div_div, div_lt_div_iff_of_pos_right (log_pos (by norm_num : (1:ℝ)<2))]
  have hl := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<1+1/(2*524287))
  have hu := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1+1/65536)
  linarith

def Above (u : ℕ) (t : ℝ) : List ℕ → Prop
  | [] => True
  | p :: ps => t < nextRate u p ∧ Above (u*p) t ps

private theorem above_last {t c : ℝ} {u p : ℕ} (ps : List ℕ)
    (ho : Ordered u c (ps ++ [p])) (hl : t < nextRate (u*ps.prod) p) :
    t < c ∧ Above u t (ps ++ [p]) := by
  induction ps generalizing u c with
  | nil =>
    rw [List.prod_nil,mul_one] at hl
    exact ⟨hl.trans ho.1, hl, trivial⟩
  | cons k ps ih =>
    rw [List.prod_cons,← Nat.mul_assoc] at hl
    have hh := ih ho.2 hl
    exact ⟨hh.1.trans ho.1,hh.1,hh.2⟩

theorem above (ho : Ordered 2 1 multipliers) : Above 2 tau multipliers := by
  have hs : multipliers.dropLast ++ [2] = multipliers :=
    List.dropLast_append_getLast? 2 (show 2 ∈ multipliers.getLast? by decide +kernel)
  have hv : 2 * multipliers.dropLast.prod * 2 = endpoint := by
    unfold endpoint
    conv_rhs => rw [← hs,List.prod_append,List.prod_cons,List.prod_nil,Nat.mul_one]
    exact Nat.mul_assoc _ _ _
  have hl := last_above
  rw [← penultimate_rate,← hv,Nat.mul_div_cancel _ (by decide : 0 < 2)] at hl
  rw [← hs] at ho ⊢
  exact (above_last _ ho hl).2

theorem tau_pos : 0 < tau := div_pos
  (log_pos (by norm_num)) (log_pos (by norm_num))

private theorem force_prefix (ps : List ℕ) {u n : ℕ} {e : ℝ}
    (hc : IsCA n) (_he : 0 < e) (hs : Supports e n)
    (hu : 2 ≤ u) (hd : u ∣ n) (ht : Steps u ps) (ha : Above u e ps) : u*ps.prod ∣ n := by
  induction ps generalizing u with
  | nil => simpa using hd
  | cons p ps ih =>
    have hle := Nat.le_of_dvd (Nat.zero_lt_of_lt hc.1) hd
    have hlt : u < n := hle.lt_of_ne (by
      intro hh
      subst u
      exact ha.1.not_ge (next_rate_le hc.1 hs ht.1.1))
    rw [List.prod_cons,← Nat.mul_assoc]
    exact ih (hu.trans (Nat.le_mul_of_pos_right _ ht.1.1.pos))
      (force_next (by omega) hc (by omega) hd hlt ht.1) ht.2.2 ha.2

private theorem above_mono {t e : ℝ} {u : ℕ} {ps : List ℕ}
    (h : Above u t ps) (he : e ≤ t) : Above u e ps := by
  induction ps generalizing u with
  | nil => trivial
  | cons p ps ih => exact ⟨he.trans_lt h.1,ih h.2⟩

theorem compulsory (ho : Ordered 2 1 multipliers) (ht : Steps 2 multipliers)
    {e : ℝ} {n : ℕ} (he : 0 < e) (heu : e ≤ tau) (hn : 1 < n) (hs : Supports e n) :
    endpoint ∣ n := by
  have hc := (ca_iff n).mpr ⟨hn,e,he,hs⟩
  exact force_prefix multipliers hc he hs le_rfl (two_dvd_ca hc) ht
    (above_mono (above ho) heu)

theorem at_cutoff (ho : Ordered 2 1 multipliers) (ht : Steps 2 multipliers)
    {n : ℕ} (hn : 1 < n) : Supports tau n ↔ n = endpoint := by
  have unique {k : ℕ} (hk : 1 < k) (h : Supports tau k) : k = endpoint := by
    have hd := compulsory ho ht tau_pos le_rfl hk h
    have h2 : 2 < endpoint := lt_of_lt_of_le (by rw [← Nat.one_shiftLeft]; decide +kernel) endpoint_ge
    obtain ⟨t, hlt, hall⟩ := terminal_ceiling
    have h3 := h2.trans_le (Nat.le_of_dvd (Nat.zero_lt_of_lt hk) hd)
    exact Nat.dvd_antisymm (divides_of_ceiling endpoint_pos h3 tau_pos h
      (fun q hq => (hall q hq).trans_lt hlt)) hd
  refine ⟨unique hn,?_⟩
  intro hne
  obtain ⟨m,hm,hs⟩ := A279609Converse.maximizers tau tau_pos
  have heq : m = n := (unique hm hs).trans hne.symm
  exact heq ▸ hs

/-- At any selected step, an open interval separates the winning rate
from both the cutoff and every other current rate. -/
def Separated (u : ℕ) : List ℕ → Prop
  | [] => True
  | p :: ps =>
    (∃ l r : ℝ, tau < l ∧ l < r ∧ r < nextRate u p ∧
      ∀ q : ℕ, q.Prime → q ≠ p → nextRate u q ≤ l) ∧ Separated (u*p) ps

private theorem separation {u : ℕ} {ps : List ℕ} {c : ℝ}
    (hu : 0 < u) (hs : Steps u ps) (ho : Ordered u c ps) (ht : Above u tau ps)
    (hf : ∀ q : ℕ, q.Prime → nextRate (u*ps.prod) q < tau) :
    Separated u ps := by
  induction ps generalizing u c with
  | nil => trivial
  | cons p ps ih =>
    rw [List.prod_cons,← Nat.mul_assoc] at hf
    have hp := hs.1.1
    refine ⟨?_, ih (Nat.mul_pos hu hp.pos) hs.2.2 ho.2 ht.2 hf⟩
    have aux : ∃ t, t < nextRate u p ∧ ∀ q : ℕ, q.Prime → nextRate (u*p) q ≤ t := by
      cases ps with
      | nil =>
        rw [List.prod_nil,mul_one] at hf
        exact ⟨tau,ht.1,fun q hq => (hf q hq).le⟩
      | cons k ps =>
        refine ⟨nextRate (u*p) k,ho.2.1,?_⟩
        intro q hq
        by_cases heq : q = k
        · subst q; exact le_rfl
        · exact (hs.2.2.1.2 q hq heq).le
    obtain ⟨t,hl,ht'⟩ := aux
    obtain ⟨l,hlo,hhi⟩ := exists_between (max_lt ht.1 hl)
    obtain ⟨r,hlr,hr⟩ := exists_between hhi
    refine ⟨l,r,(le_max_left _ _).trans_lt hlo,hlr,hr,?_⟩
    intro q hq hne
    rw [← other_rate hu hp hne]
    exact (ht' q hq).trans ((le_max_right _ _).trans hlo.le)

theorem equation15 : Separated 2 multipliers := by
  obtain ⟨t,ht,hq⟩ := terminal_ceiling
  exact separation (by decide) A279609Finite.steps A279609Finite.order
    (above A279609Finite.order) (fun q hp => (hq q hp).trans_lt ht)

theorem cutoff_unique {n : ℕ} (hn : 1 < n) : Supports tau n ↔ n = endpoint :=
  at_cutoff A279609Finite.order A279609Finite.steps hn

end A279609Cutoff

#print axioms A279609Cutoff.equation15
#print axioms A279609Cutoff.cutoff_unique
