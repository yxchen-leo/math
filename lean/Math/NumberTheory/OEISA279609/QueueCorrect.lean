module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.NumberTheory.OEISA279609.QueueOrder
public import Math.NumberTheory.OEISA279609.QueueRates
public import Math.NumberTheory.OEISA279609.OEISAudit

@[expose] public section

namespace A279609Queue
open A279609Table A279609Product A279609Trace A279609Replay
open ArithmeticFunction (sigma)

/-- A backward argument controls primes that will not be selected for many
steps. The endpoint test supplies the base case. -/
theorem upper_bound {u b : ℕ} {ps : List ℕ} (hu : 0 < u)
    (hs : Ladder u b ps) (hf : Stops (u*ps.prod)) :
    ∀ q ∈ roster, (slot u q).hi + separation ≤ b := by
  induction ps generalizing u b with
  | nil =>
    exact fun q hq =>
      let h : Stops u := by simpa only [List.prod_nil, mul_one] using hf
      (Nat.add_le_add_right ((h q hq).le.trans fixed_bounds.1) _).trans_eq
        (show b = cutoff.2 + separation from hs).symm
  | cons p ps ih =>
    rw [List.prod_cons, ← Nat.mul_assoc] at hf
    exact fun q hq =>
      let hp := (mem_roster.mp hs.1).1
      if he : q = p then he.symm ▸ hs.2.1
      else
        let ht := ih (Nat.mul_pos hu hp.pos) hs.2.2.2.2 hf q hq
        let hl := ((Nat.le_add_right _ separation).trans hs.2.1)
        (slot_other hu hp he) ▸ ht.trans (hs.2.2.1.trans hl)

theorem wins_of_ladder {u b p : ℕ} {ps : List ℕ} (hu : 0 < u)
    (hs : Ladder u b (p :: ps)) (hf : Stops (u*(p :: ps).prod)) : Wins u p :=
  let hp := (mem_roster.mp hs.1).1
  let h : Stops (u*p*ps.prod) := by simpa only [List.prod_cons, ← Nat.mul_assoc] using hf
  ⟨hs.1, hs.2.2.1, hs.2.2.2.1, fun q hq he =>
    let ht := upper_bound (ps := ps) (b := (slot u p).lo)
      (Nat.mul_pos hu hp.pos) hs.2.2.2.2 h q hq
    (congrArg (fun x : Entry => x.hi + separation) (slot_other hu hp he)).symm.trans_le ht⟩

def leastGap : List ℕ → ℕ
  | [] => Q
  | _ :: _ => separation

private theorem min_step {u p q gap : ℕ} {next : Heap} {ps : List ℕ}
    (hw : Selected u p q gap next) (hs : Ladder (u*p) (slot u p).lo ps) :
    min gap (leastGap ps) = separation := by
  cases ps with
  | nil =>
    exact le_antisymm
      ((min_le_left _ _).trans (hw.exact_gap.trans_le
        ((Nat.sub_le_sub_left (le_max_left _ _) _).trans_eq
          ((congrArg (· - cutoff.2) (show (slot u p).lo = cutoff.2 + separation from hs)).trans
            (Nat.add_sub_cancel_left _ _)))))
      (le_min hw.minimum fixed_bounds.2.2)
  | cons _ _ => exact min_eq_right hw.minimum

private theorem run_step {u p gap : ℕ} {h r : Heap} (hu : 0 < u) (hp : p.Prime)
    (he : choose h = .emit (slot u p) gap r) (k : ℕ) :
    run (k+1) h u (sigma 1 u) =
      (run k r (u*p) (sigma 1 (u*p))).map (prepend p gap) := by
  simp only [run, he, slot_prime, Nat.mod_eq_zero_of_dvd (slot_divides hu hp),
    ite_true, show sigma 1 u / (slot u p).s * (p * (slot u p).s + 1) = sigma 1 (u*p)
      from sigma_update hu hp rfl]

/-- For every heap satisfying the invariant, a checked chain determines all
outputs and the exact fuel requirement. In the empty case the sentinel is Q. -/
theorem run_spec {u b : ℕ} {ps : List ℕ} {h : Heap} (hu : 0 < u)
    (hr : Represents u h) (hs : Ladder u b ps) (hf : Stops (u*ps.prod)) (fuel : ℕ) :
    run fuel h u (sigma 1 u) =
      if ps.length ≤ fuel then
        some ⟨ps, u*ps.prod, sigma 1 (u*ps.prod), leastGap ps⟩
      else none := by
  induction ps generalizing u b h fuel with
  | nil =>
    cases fuel
    all_goals simp [run, halt_of_stops hr (by simpa using hf), leastGap]
  | cons p ps ih =>
    obtain ⟨q,g,r,he,hw⟩ := emit_of_wins hu hr (wins_of_ladder hu hs hf)
    rw [List.prod_cons, ← Nat.mul_assoc] at hf ⊢
    cases fuel with
    | zero => simp [run, he]
    | succ k =>
      simp only [run_step hu (mem_roster.mp hs.1).1 he,
        ih (Nat.mul_pos hu (mem_roster.mp hs.1).1.pos) hw.next_state hs.2.2.2.2 hf k,
        List.length_cons, Nat.succ_le_succ_iff, apply_ite (Option.map _),
        Option.map_some, Option.map_none, prepend, show leastGap (p::ps) = separation from rfl,
        min_step hw hs.2.2.2.2]

/-- The finite list is the output of the executable priority queue. -/
theorem execution (fuel : ℕ) :
    enumerate fuel = if 6664 ≤ fuel then
      some ⟨2 :: multipliers, endpoint, sigma 1 endpoint, separation⟩ else none := by
  have hp : 1 * (2 :: multipliers).prod = endpoint :=
    by rw [one_mul, List.prod_cons, endpoint]
  have hrun := run_spec Nat.zero_lt_one initial_represents Audit.selected_order
    (show Stops (1 * (2 :: multipliers).prod) from hp.symm ▸ Audit.terminal_stop) fuel
  simpa only [enumerate, ArithmeticFunction.sigma_one, hp, List.length_cons, transition_count,
    Nat.reduceAdd, show leastGap (2::multipliers) = separation from rfl] using hrun

open A279609Enumeration A279609StepProof A279609Cutoff A279609Converse
open IndexAudit (c products reads firstProducts)

private theorem last_position (ps : List ℕ) {u j : ℕ} (h : reads j (products u ps)) :
    c (j + ps.length) = u * ps.prod := by
  induction ps generalizing u j with
  | nil => exact h.1.trans (mul_one u).symm
  | cons p ps ih =>
    simpa only [List.length_cons, List.prod_cons, ← Nat.mul_assoc, Nat.add_succ, Nat.succ_add]
      using (ih (j := j+1) (u := u*p) h.2)

private theorem ranked (i : ℕ) (hi : i < 6664) :
    ((2 :: multipliers).take (i+1)).prod = c i := by
  have htake := List.take_append_drop i multipliers
  have h := firstProducts (multipliers.take i) (multipliers.drop i) IndexAudit.start
    (start_two maximizers (below A279609Finite.order A279609Finite.steps))
    (htake.symm ▸ A279609Finite.order) (htake.symm ▸ A279609Finite.steps)
  simpa only [List.take_succ_cons, List.prod_cons, List.length_take, Nat.zero_add,
    transition_count, min_eq_left (show i ≤ 6663 from Nat.le_of_lt_succ hi)]
    using (last_position _ h).symm

/-- State-by-state specification. It follows the actual heap choices and the
integer update in `run`. At every prefix (including the empty and full ones)
the stored sum is correct and the heap represents the current product. -/
def Tracks : ℕ → ℕ → Heap → List ℕ → Prop
  | u, s, h, [] => s = sigma 1 u ∧ Represents u h ∧ choose h = .halt
  | u, s, h, p :: ps =>
    s = sigma 1 u ∧ Represents u h ∧
    ∃ q gap next, choose h = .emit (slot u p) gap next ∧
      Selected u p q gap next ∧ s % (slot u p).s = 0 ∧
      Tracks (u*p) (s / (slot u p).s * (p*(slot u p).s+1)) next ps

private theorem tracks_of_ladder {u b : ℕ} {ps : List ℕ} {h : Heap}
    (hu : 0 < u) (hr : Represents u h) (hs : Ladder u b ps)
    (hf : Stops (u*ps.prod)) : Tracks u (sigma 1 u) h ps := by
  induction ps generalizing u b h with
  | nil => exact ⟨rfl, hr, halt_of_stops hr (by simpa using hf)⟩
  | cons p ps ih =>
    obtain ⟨q,g,r,he,hw⟩ := emit_of_wins hu hr (wins_of_ladder hu hs hf)
    have hp := (mem_roster.mp hs.1).1
    rw [List.prod_cons, ← Nat.mul_assoc] at hf
    refine ⟨rfl, hr, q, g, r, he, hw, Nat.mod_eq_zero_of_dvd (slot_divides hu hp), ?_⟩
    rw [show sigma 1 u / (slot u p).s * (p * (slot u p).s + 1) = sigma 1 (u*p)
      from sigma_update hu hp rfl]
    exact ih (Nat.mul_pos hu hp.pos) hw.next_state hs.2.2.2.2 hf

private theorem tracks : Tracks 1 1 initialHeap (2 :: multipliers) := by
  have end_eq : 1 * (2 :: multipliers).prod = endpoint :=
    by rw [one_mul, List.prod_cons, endpoint]
  have ht := tracks_of_ladder Nat.zero_lt_one initial_represents Audit.selected_order
    (show Stops (1 * (2 :: multipliers).prod) from end_eq.symm ▸ Audit.terminal_stop)
  simpa only [ArithmeticFunction.sigma_one] using ht

/-- Mathematical correctness for the computed list, including comparisons
against primes outside the queue and every index of the CA enumeration. -/
theorem correctness :
    ∃ r : Result, enumerate 6664 = some r ∧ CorrectResult 1 r ∧
      r.factors.length = 6664 ∧
      (∀ i : ℕ, i < 6664 → (r.factors.take (i+1)).prod = c i) ∧
      Tracks 1 1 initialHeap r.factors ∧ Separated 1 r.factors ∧
      (∀ p : ℕ, p.Prime → nextRate r.n p < tau) ∧
      r.n = endpoint ∧ r.total = sigma 1 r.n ∧ r.least = 987584540354195445 ∧
      Exhausted 2 r.n 6663 :=
  let h := (execution 6664).trans (ite_eq_left (Nat.le_refl 6664))
  ⟨⟨2 :: multipliers, endpoint, sigma 1 endpoint, separation⟩, h, enumerate_sound h,
    by simp only [List.length_cons, transition_count],
    ranked, tracks, A279609Path.all_separated,
    terminal_ceiling.elim fun _ ht q hp => (ht.2 q hp).trans_lt ht.1,
    rfl, rfl, rfl, A279609Finite.prefix_exhausted⟩

end A279609Queue

#print axioms A279609Queue.upper_bound
#print axioms A279609Queue.wins_of_ladder
#print axioms A279609Queue.run_spec
#print axioms A279609Queue.execution
#print axioms A279609Queue.correctness
