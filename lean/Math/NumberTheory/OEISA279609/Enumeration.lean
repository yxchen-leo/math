module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.NumberTheory.OEISA279609.ReverseCore

@[expose] public section

/-!
# Exhaustion of the CA numbers in a certified interval

The lower bound on each occupied prime layer and the upper bound on each
unoccupied layer constrain every maximizer at a crossing. Both integers
at a crossing maximize the score, and no intervening integer does.
-/

namespace A279609Enumeration
open Real Finset CA279609 A279609Certificate A279609StepProof A279609Trace
open A279609Converse OMA.S_oeis_a279609 A279609Replay
open ArithmeticFunction (sigma)

def Next (m n : ℕ) : Prop :=
  IsCA m ∧ IsCA n ∧ m < n ∧ ∀ j, m < j → j < n → ¬ IsCA j

def Rise (m n : ℕ) : Prop := D m < D n ∨ (m = 6 ∧ n = 12)

def StrictRows (u : ℕ) : List ℕ → Prop
  | [] => True
  | p :: ps => Rise u (u*p) ∧ StrictRows (u*p) ps

theorem strict_rows (s : State) (ps cs : List ℕ) (hs : Sound s)
    (hpr : ∀ p ∈ ps, Nat.Prime p) (h : verify s ps cs = true) :
    StrictRows s.n ps := by
  induction ps generalizing s cs with
  | nil => exact trivial
  | cons p ps ih =>
    cases cs with
    | nil => simp [verify] at h
    | cons c cs =>
      rw [verify, Bool.and_eq_true] at h
      obtain ⟨hs',_,_,hlt⟩ := step_spec s p c hs (hpr p List.mem_cons_self) h.1
      exact ⟨Or.inl hlt, ih _ cs hs' (fun _ hq => hpr _ (List.mem_cons_of_mem _ hq)) h.2⟩

/-- Every prime layer beyond w is too expensive at the given parameter. -/
theorem divides_of_ceiling {e : ℝ} {n w : ℕ} (hw : 0 < w) (hn : 2 < n)
    (he : 0 < e) (hs : Supports e n)
    (hb : ∀ q : ℕ, q.Prime → nextRate w q < e) : n ∣ w := by
  apply (Nat.factorization_le_iff_dvd (by omega : n ≠ 0) hw.ne').mp
  intro q
  by_contra! h
  have hq := Nat.prime_of_mem_primeFactors
    (show q ∈ n.factorization.support from Finsupp.mem_support_iff.mpr (by omega))
  exact (hb q hq).not_ge (occupied_rate_ge hn he hs hq h)

theorem rate_pos {u p : ℕ} (hp : p.Prime) : 0 < nextRate u p := by
  rw [nextRate,rate_formula hp]
  have hp0 := hp.pos
  exact div_pos (log_pos (lt_add_of_pos_right _ (by positivity)))
    (log_pos (by exact_mod_cast hp.one_lt))

theorem tied {u p : ℕ} (hu : 0 < u) (hp : p.Prime) :
    score (nextRate u p) (u*p) = score (nextRate u p) u := by
  let v := ordCompl[p] u
  have hv : 0 < v := Nat.ordCompl_pos p hu.ne'
  have hc : Nat.Coprime p v := Nat.coprime_ordCompl hp hu.ne'
  have hval : p^(u.factorization p)*v = u := Nat.ordProj_mul_ordCompl_eq_self u p
  have hstep : p^(u.factorization p + 1)*v = u*p := by
    rw [pow_succ',mul_assoc,hval,mul_comm]
  have h := score_step hp hv hc (nextRate u p) (u.factorization p)
  rw [hstep,hval,nextRate,sub_self,zero_mul] at h
  exact sub_eq_zero.mp h

structure Reached (u : ℕ) (c : ℝ) : Prop where
  ca : IsCA u
  later : ∀ n, u < n → IsCA n → u ∣ n
  below : ∀ {n : ℕ} {e : ℝ}, 1 < n → 0 < e → Supports e n → e < c → u ∣ n

theorem start_two (hmax : HaveMax) (hb : ∀ q : ℕ, q.Prime → nextRate 2 q < 1) :
    Reached 2 1 := by
  obtain ⟨m,hm,hsm⟩ := hmax 1 one_pos
  have hm2 : m = 2 := by
    by_contra hne
    have hd := divides_of_ceiling (by decide : 0 < 2) (by omega : 2 < m) one_pos hsm hb
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  subst m
  exact ⟨(ca_iff _).mpr ⟨hm,1,one_pos,hsm⟩, fun _ _ h => two_dvd_ca h,
    fun hn he hs _ => two_dvd_ca ((ca_iff _).mpr ⟨hn,_,he,hs⟩)⟩

theorem crossing (hmax : HaveMax) {u p : ℕ} {c : ℝ} (hu : Reached u c)
    (hp : Best u p) (ht : nextRate u p < c)
    (hb : ∀ q : ℕ, q.Prime → nextRate (u*p) q < nextRate u p) :
    Next u (u*p) ∧ Reached (u*p) (nextRate u p) := by
  have hu1 := hu.ca.1
  have hu0 : 0 < u := by omega
  have hlt : u < u*p := by simpa using Nat.mul_lt_mul_of_pos_left hp.1.one_lt hu0
  have hlarge (n : ℕ) (hn : u < n) (hc : IsCA n) : u*p ∣ n :=
    force_next (by omega) hc hu0 (hu.later n hn hc) hn hp
  have he : 0 < nextRate u p := rate_pos hp.1
  obtain ⟨n,hn,hs⟩ := hmax _ he
  have hd := hu.below hn he hs ht
  have hun := Nat.le_of_dvd (by omega : 0 < n) hd
  have hs' : Supports (nextRate u p) (u*p) := by
    rcases hun.eq_or_lt with h | h
    · subst n
      exact fun k hk => (hs k hk).trans_eq (tied hu0 hp.1).symm
    · have h₁ := hlarge n h ((ca_iff _).mpr ⟨hn,_,he,hs⟩)
      have h₂ := divides_of_ceiling (by omega : 0 < u*p) (by omega : 2 < n) he hs hb
      rwa [Nat.dvd_antisymm h₁ h₂]
  have hca := (ca_iff _).mpr ⟨hu1.trans hlt,_,he,hs'⟩
  refine ⟨⟨hu.ca,hca,hlt,fun k huk hkp hk =>
    hkp.not_ge (Nat.le_of_dvd (by omega) (hlarge k huk hk))⟩,hca,
    fun k hk hc => hlarge k (hlt.trans hk) hc,?_⟩
  intro k f hk hf hfk hfe
  have hle := Nat.le_of_dvd (by omega : 0 < k) (hu.below hk hf hfk (hfe.trans ht))
  apply hlarge k _ ((ca_iff _).mpr ⟨hk,_,hf,hfk⟩)
  exact hle.lt_of_ne (by
    intro h
    subst k
    exact hfe.not_ge (next_rate_le hu1 hfk hp.1))

/-- The first comparison and maximality give all comparisons with unselected primes. -/
theorem below {u : ℕ} {ps : List ℕ} {c : ℝ}
    (ho : Ordered u c ps) (hs : Steps u ps) :
    ∀ q : ℕ, q.Prime → nextRate u q < c := by
  cases ps with
  | nil => exact ho
  | cons p ps =>
    intro q hq
    by_cases h : q = p
    · subst q; exact ho.1
    · exact (hs.1.2 q hq h).trans ho.1

theorem advance_reached (hmax : HaveMax) {u p : ℕ} {c : ℝ} {ps : List ℕ}
    (hu : Reached u c) (ho : Ordered u c (p::ps)) (hs : Steps u (p::ps)) :
    Next u (u*p) ∧ Reached (u*p) (nextRate u p) :=
  crossing hmax hu hs.1 ho.1
    (below ho.2 hs.2.2)

open scoped Classical in
noncomputable def segment (u v : ℕ) := (Icc u v).filter IsCA

@[simp] theorem mem_segment {k u v : ℕ} : k ∈ segment u v ↔ (u ≤ k ∧ k ≤ v) ∧ IsCA k := by
  simp [segment]

structure Exhausted (u v r : ℕ) : Prop where
  le : u ≤ v
  last : IsCA v
  later : ∀ n, v < n → IsCA n → v ∣ n
  count : (segment u v).card = r + 1
  rises : ∀ {m n : ℕ}, u ≤ m → n ≤ v → Next m n → Rise m n

theorem exhaust (hmax : HaveMax) {u : ℕ} {c : ℝ} {ps : List ℕ}
    (hu : Reached u c) (ho : Ordered u c ps) (hs : Steps u ps) (hr : StrictRows u ps) :
    Exhausted u (u * ps.prod) ps.length := by
  induction ps generalizing u c with
  | nil =>
    simp only [List.prod_nil, mul_one, List.length_nil]
    refine ⟨le_rfl,hu.ca,hu.later,?_,?_⟩
    · have h : segment u u = {u} := by
        ext k
        rw [mem_segment,mem_singleton]
        exact ⟨fun h => le_antisymm h.1.2 h.1.1,fun h => h.symm ▸ ⟨⟨le_rfl,le_rfl⟩,hu.ca⟩⟩
      simp [h]
    · intro m n h₁ h₂ h
      exact False.elim (h.2.2.1.not_ge (h₂.trans h₁))
  | cons p ps ih =>
    obtain ⟨hnext,hup⟩ := advance_reached hmax hu ho hs
    have hlt := hnext.2.2.1
    have h := ih hup ho.2 hs.2.2 hr.2
    rw [List.prod_cons, ← Nat.mul_assoc, List.length_cons]
    refine ⟨hlt.le.trans h.le,h.last,h.later,?_,?_⟩
    · have heq : segment u (u*p*ps.prod) = insert u (segment (u*p) (u*p*ps.prod)) := by
        ext k
        rw [mem_segment,mem_insert,mem_segment]
        constructor
        · rintro ⟨⟨huk,hkv⟩,hk⟩
          rcases huk.eq_or_lt with heq | hgt
          · exact Or.inl heq.symm
          · exact Or.inr ⟨⟨le_of_not_gt (fun hkp => hnext.2.2.2 k hgt hkp hk),hkv⟩,hk⟩
        · rintro (rfl | ⟨⟨hp,hkv⟩,hk⟩)
          · exact ⟨⟨le_rfl,hlt.le.trans h.le⟩,hu.ca⟩
          · exact ⟨⟨hlt.le.trans hp,hkv⟩,hk⟩
      have hmiss : u ∉ segment (u*p) (u*p*ps.prod) := fun hh =>
        hlt.not_ge (mem_segment.mp hh).1.1
      rw [heq,card_insert_of_notMem hmiss,h.count]
    · intro m n hum hnv hmn
      rcases hum.eq_or_lt with heq | hgt
      · subst m
        have hn := hmn.2.2.1
        have hn' := le_of_not_gt (fun hnp => hnext.2.2.2 n hn hnp hmn.2.1)
        have hpn := le_of_not_gt (fun hpn => hmn.2.2.2 _ hlt hpn hup.ca)
        rw [le_antisymm hpn hn']
        exact hr.1
      · exact h.rises (le_of_not_gt (fun hmp => hnext.2.2.2 m hgt hmp hmn.1)) hnv hmn

end A279609Enumeration
