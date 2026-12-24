module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.NumberTheory.OEISA279609.Cutoff
public import Math.NumberTheory.OEISA279609.Layers

@[expose] public section

/-! # All supporting parameters in the finite prefix -/
namespace A279609Path
open Real A279609Certificate A279609StepProof A279609Trace A279609Cutoff
open A279609Product CA279609 A279609Converse A279609Enumeration OMA.S_oeis_a279609

theorem first_lt : nextRate 2 3 < nextRate 1 2 := by
  rw [show nextRate 2 3 = nextRate 1 3 from by
    simpa only [one_mul] using other_rate (by decide : 0 < 1) Nat.prime_two
      (by decide : 3 ≠ 2)]
  exact best_one.2 _ (by decide) (by decide)

theorem first_above : tau < nextRate 2 3 :=
  (above A279609Finite.order).1

/-- Separation includes the first selection from the initially empty product. -/
theorem all_separated : Separated 1 (2::multipliers) := by
  obtain ⟨l,h₁,h₂⟩ := exists_between first_lt
  obtain ⟨r,h₃,h₄⟩ := exists_between h₂
  refine ⟨⟨l,r,first_above.trans h₁,h₃,h₄,?_⟩,A279609Cutoff.equation15⟩
  intro q hq hne
  rw [← other_rate (by decide : 0 < 1) Nat.prime_two hne,one_mul]
  by_cases h : q = 3
  · exact h.symm ▸ h₁.le
  · exact ((A279609Finite.steps.1.2 q hq h).trans h₁).le

/-- Soundness of the interval comparison (15), for arbitrary enclosures. -/
theorem interval_test {u p : ℕ} (hp : p.Prime) (lower upper : ℕ → ℝ) (t : ℝ)
    (hl : lower p ≤ nextRate u p) (ht : tau ≤ t)
    (hu : ∀ q : ℕ, q.Prime → q ≤ 65536 → nextRate u q ≤ upper q)
    (htest : t < lower p)
    (hsep : ∀ q : ℕ, q.Prime → q ≤ 65536 → q ≠ p → upper q < lower p) :
    tau < nextRate u p ∧ Best u p := by
  have hh := (ht.trans_lt htest).trans_le hl
  refine ⟨hh,hp,fun q hq hne => ?_⟩
  rcases le_or_gt q 65536 with h | h
  · exact ((hu _ hq h).trans_lt (hsep q hq h hne)).trans_le hl
  · have hb : nextRate u q < tau := by
      simpa only [tau,Nat.cast_ofNat] using rate_beyond (by decide : 1 < 65536) hq h
        (u.factorization q)
    exact hb.trans hh

def Only (u : ℕ) (l r : ℝ) : Prop :=
  ∀ e : ℝ, l < e → e < r → ∀ n : ℕ, 1 < n → (Supports e n ↔ n = u)

def Chart (u : ℕ) (c : ℝ) : List ℕ → Prop
  | [] => Only u tau c
  | p :: ps =>
    Only u (nextRate u p) c ∧
    (∀ n : ℕ, 1 < n → (Supports (nextRate u p) n ↔ n = u ∨ n = u*p)) ∧
    Chart (u*p) (nextRate u p) ps

private theorem only {u : ℕ} {t c : ℝ} (hu : Reached u c) (ht : 0 < t)
    (hb : ∀ q : ℕ, q.Prime → nextRate u q ≤ t) : Only u t c := by
  intro e he he'
  have he0 := ht.trans he
  have unique (n : ℕ) (hn : 1 < n) (h : Supports e n) : n = u := by
    have hd := hu.below hn he0 h he'
    have h₁ := hu.ca.1
    have h₂ := Nat.le_of_dvd (by omega : 0 < n) hd
    by_cases h₃ : 2 < n
    · exact Nat.dvd_antisymm (divides_of_ceiling (by omega) h₃ he0 h
        (fun q hq => (hb q hq).trans_lt he)) hd
    · omega
  intro n hn
  refine ⟨unique n hn,fun hh => ?_⟩
  obtain ⟨m,hm,hs⟩ := maximizers _ he0
  exact ((unique m hm hs).trans hh.symm) ▸ hs

private theorem chart {u : ℕ} {ps : List ℕ} {c : ℝ}
    (hu : Reached u c) (ho : Ordered u c ps) (hs : Steps u ps)
    (hf : ∀ q : ℕ, q.Prime → nextRate (u*ps.prod) q < tau) : Chart u c ps := by
  induction ps generalizing u c with
  | nil =>
    rw [List.prod_nil,mul_one] at hf
    exact only hu tau_pos (fun q hq => (hf q hq).le)
  | cons p ps ih =>
    rw [List.prod_cons,← Nat.mul_assoc] at hf
    obtain ⟨hn,hh⟩ := advance_reached maximizers hu ho hs
    have he : 0 < nextRate u p := rate_pos hs.1.1
    refine ⟨only hu he ?_,?_,ih hh ho.2 hs.2.2 hf⟩
    · intro q hq
      by_cases h : q = p
      · exact h.symm ▸ le_rfl
      · exact (hs.1.2 q hq h).le
    · have h₁ := hu.ca.1
      have h₂ := hn.2.2.1
      have both (n : ℕ) (h : 1 < n) (ha : Supports (nextRate u p) n) :
          n = u ∨ n = u*p := by
        have hle := Nat.le_of_dvd (by omega : 0 < n) (hu.below h he ha ho.1)
        rcases hle.eq_or_lt with hle | hle
        · exact Or.inl hle.symm
        have hd := divides_of_ceiling (by omega : 0 < u*p) (by omega) he ha
          (below ho.2 hs.2.2)
        have hdn := Nat.le_of_dvd (by omega : 0 < u*p) hd
        exact Or.inr (hdn.eq_or_lt.resolve_right (fun h' => hn.2.2.2 n hle h'
          ((ca_iff _).mpr ⟨h,_,he,ha⟩)))
      intro n h
      refine ⟨both n h,fun h' => ?_⟩
      obtain ⟨m,hm,h₃⟩ := maximizers _ he
      have heq := tied (by omega : 0 < u) hs.1.1
      intro k hk
      refine (h₃ k hk).trans_eq ?_
      rcases both m hm h₃ with rfl|rfl <;> rcases h' with rfl|rfl <;>
        first | rfl | exact heq | exact heq.symm

theorem prefix_chart : Chart 2 (nextRate 1 2) multipliers := by
  have h := start_two maximizers (below A279609Finite.order A279609Finite.steps)
  have hr : Reached 2 (nextRate 1 2) :=
    ⟨h.ca,h.later,fun hn he hs _ => two_dvd_ca ((ca_iff _).mpr ⟨hn,_,he,hs⟩)⟩
  obtain ⟨t,ht,hq⟩ := terminal_ceiling
  have ho : Ordered 2 (nextRate 1 2) multipliers := ⟨first_lt,A279609Finite.order.2⟩
  exact chart hr ho A279609Finite.steps (fun q hp => (hq q hp).trans_lt ht)

end A279609Path

#print axioms A279609Path.all_separated
#print axioms A279609Path.prefix_chart
