module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.NumberTheory.OEISA279609.QueueInvariant
public import Math.NumberTheory.OEISA279609.Rounding
public import Math.NumberTheory.OEISA279609.SupportPath

@[expose] public section

/-! Integer priority enclosures and soundness of every successful queue run.
Neither the per-step argument nor the induction on fuel uses a trace. -/

namespace A279609Queue
open A279609Table A279609Replay
open ArithmeticFunction (sigma)

namespace Rates
open Real A279609Rounding

abbrev Encloses (a : Pair) (x : ℝ) := Holds Q a.1 a.2 x

theorem positive : (0 : ℝ) < Q := Nat.cast_pos.mpr (by decide)

private theorem lower (a b : ℕ) : ⌊(a:ℝ)/b⌋ = ↑(a/b) := by
  rw [Int.floor_div_natCast, Int.floor_natCast, Int.natCast_ediv]

private theorem up_bound (a : ℕ) {b : ℕ} (hb : 0 < b) :
    a ≤ b * up a b ∧ b * up a b < a + b := by
  have he : b * up a b + (a+b-1)%b = a+b-1 := Nat.div_add_mod _ _
  have hm := Nat.mod_lt (a+b-1) hb
  omega

private theorem upper (a : ℕ) {b : ℕ} (hb : 0 < b) : ⌈(a:ℝ)/b⌉ = ↑(up a b) := by
  rw [Int.ceil_eq_iff, Int.cast_natCast, lt_div_iff₀ (Nat.cast_pos.mpr hb),
    div_le_iff₀ (Nat.cast_pos.mpr hb)]
  rw [sub_mul, one_mul, sub_lt_iff_lt_add, mul_comm]
  exact_mod_cast (up_bound a hb).symm

variable {x y : ℝ} {s t : Pair}

private theorem rational (a : ℕ) {b : ℕ} (hb : 0 < b) : Encloses (rat a b) ((a:ℝ)/b) := by
  have h := rounded positive (le_refl ((a:ℝ)/b)) (le_refl _)
  simpa only [Encloses, rat, div_mul_eq_mul_div, mul_comm (Q:ℝ), ← Nat.cast_mul,
    lower, upper _ hb] using h

private theorem plus (hx : Encloses s x) (hy : Encloses t y) :
    Encloses (A279609Table.add s t) (x + y) := by
  simpa only [Encloses, A279609Table.add, Nat.cast_add] using A279609Rounding.add hx hy

private theorem mult (hx : Encloses s x) (hy : Encloses t y) :
    Encloses (mul s t) (x * y) := by
  have h := A279609Rounding.product positive hx hy (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  simpa only [Encloses, mul, Int.cast_natCast, ← Nat.cast_mul, lower,
    upper _ (show 0 < Q from by decide)] using h

private theorem times_rat (hx : Encloses s x) (a : ℕ) {b : ℕ} (hb : 0 < b) :
    Encloses (times s a b) (x * (a / (b:ℝ))) := by
  have h := A279609Rounding.scale positive hx (show (0:ℝ) ≤ a / (b:ℝ) from
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  simpa only [Encloses, times, Int.cast_natCast, ← mul_div_assoc, ← Nat.cast_mul,
    lower, upper _ hb] using h


private theorem ratio (hx : Encloses s x) (hy : Encloses t y) (h : 0 < t.1) :
    Encloses (s.1*Q/t.2, up (s.2*Q) t.1) (x/y) := by
  simpa only [Encloses, Int.cast_natCast, mul_comm (Q:ℝ), ← Nat.cast_mul,
    lower, upper _ h] using
    A279609Rounding.quotient positive hx hy (Int.natCast_nonneg _) (Int.natCast_pos.mpr h)

open A279609Numbers (L)

private theorem one_term (z : ℝ) (j : ℕ) :
    L (j+1) z = L j z + z^(2*j+1) * ((2:ℕ) / ((2*j+1:ℕ):ℝ)) := by
  simp only [L, Finset.sum_range_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
  ring

private theorem advance_power (z : ℝ) (j : ℕ) :
    z^(2*j+1) * (z*z) = z^(2*(j+1)+1) := by
  rw [← pow_two, ← pow_add, show 2*j+1+2 = 2*(j+1)+1 from by omega]

private theorem series {z r : ℝ} {sqz : Pair} (hz : Encloses sqz (z*z))
    (hr : 0 ≤ r ∧ r ≤ 1/(Q:ℝ)) (k j : ℕ) {term : Pair}
    (ht : Encloses term (z^(2*j+1))) :
    Encloses (logSeries sqz k j term) (L (j+k) z - L j z + r) := by
  induction k generalizing j term with
  | zero => simpa [Encloses, logSeries] using
      (show Holds (Q:ℝ) 0 1 r from ⟨by simpa using hr.1, by simpa using hr.2⟩)
  | succ k ih =>
    have h := plus (times_rat ht 2 (Nat.succ_pos (2*j))) (ih (j+1)
      (term := mul term sqz) (advance_power z j ▸ mult ht hz))
    convert h using 1
    · rfl
    · rw [one_term z j, show j+1+k = j+(k+1) from by omega, Nat.succ_eq_add_one]
      ring

private theorem log_ratio {a b : ℝ} (hb : 0 < b) (hl : b ≤ a) (hu : a ≤ 2*b) :
    let z := (a-b)/(a+b)
    0 ≤ z ∧ z ≤ 1/3 ∧ (1+z)/(1-z) = a/b :=
  let h : 0 < a+b := add_pos (hb.trans_le hl) hb
  let z := (a-b)/(a+b)
  let hz : z ≤ 1/3 := (div_le_iff₀ h).mpr (by linarith)
  ⟨div_nonneg (sub_nonneg.mpr hl) h.le,hz,
    (div_eq_div_iff (show 1-z ≠ 0 from by linarith) hb.ne').mpr (by
      dsimp [z]
      field_simp
      ring)⟩

private theorem mantissa {a b : ℕ} (hb : 0 < b) (hl : b ≤ a) (hu : a ≤ 2*b) :
    Encloses (mant a b) (log ((a:ℝ)/b)) := by
  let z := ((a:ℝ)-b)/(a+b)
  have ht : Encloses (rat (a-b) (a+b)) z := by
    simpa only [z, Nat.cast_sub hl, Nat.cast_add] using
      rational (a-b) (show 0 < a+b from Nat.add_pos_right _ hb)
  exact
    let h := log_ratio (Nat.cast_pos.mpr hb) (Nat.cast_le.mpr hl) (by exact_mod_cast hu)
    let hi := A279609Intervals.equation16 h.1 h.2.1
    let e := congrArg Real.log h.2.2
    let r := log ((a:ℝ)/b) - L 40 z
    let hr : 0 ≤ r ∧ r ≤ 1/(Q:ℝ) := by
      rw [e] at hi
      exact ⟨hi.1, (hi.2.1.trans hi.2.2.1).trans
        (by simpa only [show Q = 2^96 by decide, Nat.cast_pow, Nat.cast_ofNat]
          using hi.2.2.2.le)⟩
    let hm := series (mult ht ht) hr 40 0 (term := rat (a-b) (a+b))
      (by simpa only [mul_zero, zero_add, pow_one] using ht)
    by simpa only [r, zero_add, show L 0 z = 0 from by simp [L], sub_zero,
      add_sub_cancel, add_sub_cancel_left, mant] using hm

private theorem log_two : Encloses logTwo (log 2) := by
  simpa only [Nat.cast_one, Nat.cast_ofNat, div_one, logTwo] using
    (mantissa (a := 2) (b := 1) (by decide) (by decide) (by decide))

private theorem positive_denominator {p : ℕ} (hp : 1 < p) : 0 < (logq p 1).1 :=
  let hj : 1 ≤ p.log2 := (Nat.le_log2 (Nat.ne_of_gt (Nat.zero_lt_of_lt hp))).mpr hp
  by simpa only [logq, Nat.div_one, logWith, A279609Table.add, times] using
    Nat.add_pos_left (Nat.mul_pos (show 0 < logTwo.1 from by decide +kernel) hj)
      (mant p (1 <<< p.log2)).1

private theorem log_p {p : ℕ} (hp : 1 < p) : Encloses (logq p 1) (log p) :=
  let j := p.log2
  let hl := Nat.log2_self_le (Nat.ne_of_gt (Nat.zero_lt_of_lt hp))
  let hu := Nat.lt_log2_self (n := p)
  let h := plus (times_rat log_two j Nat.zero_lt_one)
    (mantissa (a := p) (by positivity : 0 < 2^j) hl (by simpa [pow_succ', j] using hu.le))
  let ht := A279609Rounding.log_split (a := p) (j := j) (b := 1) (by decide)
    (by simpa using hl) (by simpa using hu)
  let e : log p = (j:ℝ) * log 2 + log ((p:ℝ)/2^j) := by
    simpa only [Nat.cast_one, div_one, one_mul] using ht.2.2.2.2
  by
    simpa only [e, j, logq, logWith, Nat.div_one, Nat.shiftLeft_eq, one_mul,
      Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, div_one, mul_comm (log 2)] using h

private theorem numerator {d : ℕ} (hd : 0 < d) :
    Encloses (mant (d+1) d) (log (1 + 1/(d:ℝ))) :=
  let h := mantissa (a := d+1) hd (Nat.le_succ _) (by omega)
  by simpa only [Nat.cast_add, Nat.cast_one, add_div, div_self ((Nat.cast_pos (α := ℝ)).mpr hd).ne'] using h

theorem rate_bounds {p b : ℕ} (hp : 1 < p) (hb : 0 < b) :
    Encloses (rate p b) (log (1+1/((p:ℝ)*b)) / log p) := by
  simpa only [rate, Nat.cast_mul] using
    ratio (numerator (Nat.mul_pos (Nat.zero_lt_of_lt hp) hb)) (log_p hp)
      (positive_denominator hp)

theorem cutoff_bounds : Encloses cutoff A279609Cutoff.tau := by
  simpa only [cutoff, A279609Cutoff.tau, Nat.cast_ofNat, Nat.cast_one, mul_one] using
    rate_bounds (p := 65536) (b := 1) (by decide) (by decide)

theorem slot_bounds (u : ℕ) {p : ℕ} (hp : p.Prime) :
    Encloses ((slot u p).lo, (slot u p).hi) (A279609StepProof.nextRate u p) := by
  simpa only [slot, entry, A279609StepProof.nextRate, A279609Certificate.rate_formula hp,
    geom_eq hp] using rate_bounds hp.one_lt (geom_pos p (u.factorization p))

noncomputable def readBound (v : ℕ) : ℝ := ((v:ℤ):ℝ)/Q

theorem strict {a b : ℕ} (h : a < b) : readBound a < readBound b :=
  div_lt_div_of_pos_right (by exact_mod_cast h) positive
end Rates

open A279609Certificate A279609StepProof A279609Cutoff Rates

/-- A successful removal has to be a strict maximum over *all* primes.
A halt certifies the real cutoff globally. A rejection makes no claim. -/
def SoundAction (u : ℕ) : Action → Prop
  | .halt => ∀ p : ℕ, p.Prime → nextRate u p < tau
  | .reject => True
  | .emit x gap next =>
    0 < gap ∧ x = slot u x.p ∧ tau < nextRate u x.p ∧ Best u x.p ∧
    x.s ∣ sigma 1 u ∧ sigma 1 u / x.s * (x.p*x.s+1) = sigma 1 (u*x.p) ∧
    Represents (u*x.p) next

private theorem real_halt {u p : ℕ} {ts : List Heap}
    (hr : Represents u (Heap.node (slot u p) ts)) (hh : (slot u p).hi < cutoff.1) :
    SoundAction u .halt :=
  fun q hq =>
    if hb : q ≤ 65536 then
      let he := Heap.root_max hr.valid _ (hr.present (mem_roster.mpr ⟨hq,hb⟩))
      (slot_bounds u hq).hi.trans_lt ((strict (he.trans_lt hh)).trans_le cutoff_bounds.lo)
    else
      by simpa only [tau, Nat.cast_ofNat] using
        rate_beyond (by decide : 1 < 65536) hq (lt_of_not_ge hb) (u.factorization q)

private theorem real_best {u p : ℕ} (hp : p.Prime)
    (ht : cutoff.2 < (slot u p).lo)
    (h : ∀ q ∈ roster, q ≠ p → (slot u q).hi < (slot u p).lo) :
    tau < nextRate u p ∧ Best u p :=
  A279609Path.interval_test hp (fun i => readBound (slot u i).lo)
    (fun i => readBound (slot u i).hi) (readBound cutoff.2)
    (slot_bounds u hp).lo cutoff_bounds.hi (fun _ hq _ => (slot_bounds u hq).hi)
    (strict ht) (fun q hq hb hne => strict (h q (mem_roster.mpr ⟨hq,hb⟩) hne))

private theorem real_emit {u p : ℕ} {y : Entry} {ys : List Heap}
    (hu : 0 < u) (hp : p ∈ roster) (hv : (Heap.node y ys).Valid)
    (he : (Heap.node y ys).items.Perm ((roster.erase p).map (slot u)))
    (ht : max cutoff.2 y.hi < (slot u p).lo) :
    SoundAction u (.emit (slot u p) ((slot u p).lo - max cutoff.2 y.hi)
      (push (slot u p) (.node y ys))) :=
  let hpr := (mem_roster.mp hp).1
  let hb := real_best hpr (max_lt_iff.mp ht).1 (fun _ hq hne =>
    (Heap.root_max hv _ (he.mem_iff.mpr
      (List.mem_map_of_mem ((List.mem_erase_of_ne hne).mpr hq)))).trans_lt (max_lt_iff.mp ht).2)
  ⟨Nat.sub_pos_of_lt ht, rfl, hb.1, hb.2, slot_divides hu hpr, sigma_update hu hpr rfl,
    push_spec hu hp hv he⟩

theorem choose_sound {u : ℕ} {h : Heap} (hu : 0 < u) (hr : Represents u h) :
    SoundAction u (choose h) := by
  obtain ⟨p,hp,ts,rfl⟩ := exists_root hr
  refine iteInduction (motive := SoundAction u) (real_halt hr) (fun _ => ?_)
  cases hy : Heap.pairs ts with
  | empty => exact True.intro
  | node y ys =>
    exact iteInduction (motive := SoundAction u)
      (real_emit (y := y) (ys := ys) hu hp (hy ▸ (pop_spec hr hp).1)
        (hy ▸ (pop_spec hr hp).2)) (fun _ => True.intro)

/-- The exact real-rate specification, with no reference to a finite witness. -/
def ExactPath (u : ℕ) : List ℕ → Prop
  | [] => ∀ p : ℕ, p.Prime → nextRate u p < tau
  | p::ps => tau < nextRate u p ∧ Best u p ∧ ExactPath (u*p) ps

def CorrectResult (u : ℕ) (r : Result) : Prop :=
  ExactPath u r.factors ∧ r.n = u*r.factors.prod ∧ r.total = sigma 1 r.n

private theorem at_halt {u : ℕ} {h : Heap} (ha : SoundAction u (choose h))
    (hh : choose h = .halt) :
    CorrectResult u ⟨[],u,sigma 1 u,Q⟩ :=
  ⟨show SoundAction u .halt from hh ▸ ha, (mul_one u).symm, rfl⟩

private theorem prepend_spec {u gap : ℕ} {x : Entry} {r : Result} {next : Heap}
    (ha : SoundAction u (.emit x gap next)) (hr : CorrectResult (u*x.p) r) :
    CorrectResult u (prepend x.p gap r) :=
  ⟨⟨ha.2.2.1, ha.2.2.2.1, hr.1⟩, hr.2.1.trans (Nat.mul_assoc u x.p _), hr.2.2⟩

theorem run_sound {u : ℕ} {h : Heap} {fuel : ℕ} {r : Result}
    (hu : 0 < u) (hr : Represents u h) (hres : run fuel h u (sigma 1 u) = some r) :
    CorrectResult u r := by
  induction fuel generalizing u h r with
  | zero =>
    cases he : choose h
    all_goals simp [run, he] at hres
    exact hres ▸ at_halt (choose_sound hu hr) he
  | succ k ih =>
    cases he : choose h
    all_goals simp [run, he, Option.map_eq_some_iff] at hres
    · exact hres ▸ at_halt (choose_sound hu hr) he
    case emit x gap next =>
      have ha : SoundAction u (.emit x gap next) := he ▸ choose_sound hu hr
      have ⟨_,_,_,hbest,_,hsum,hnext⟩ := ha
      exact hres.2.elim fun _ h' =>
        h'.2 ▸ prepend_spec ha (ih (Nat.mul_pos hu hbest.1.pos) hnext (hsum ▸ h'.1))

theorem enumerate_sound {fuel : ℕ} {r : Result} (h : enumerate fuel = some r) :
    CorrectResult 1 r :=
  run_sound (fuel := fuel) Nat.zero_lt_one initial_represents
    (by simpa only [enumerate, ArithmeticFunction.sigma_one] using h)

end A279609Queue

#print axioms A279609Queue.Rates.rate_bounds
#print axioms A279609Queue.Rates.cutoff_bounds
#print axioms A279609Queue.Rates.slot_bounds
#print axioms A279609Queue.choose_sound
#print axioms A279609Queue.run_sound
#print axioms A279609Queue.enumerate_sound
