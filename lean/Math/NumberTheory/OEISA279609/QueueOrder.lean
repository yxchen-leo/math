module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.NumberTheory.OEISA279609.QueueInvariant

@[expose] public section

namespace A279609Queue
open A279609Table A279609Sieve A279609Product A279609Trace A279609Replay

/-- Every comparison except the terminal ceiling is between two consecutive
selected entries or between one selected entry and the cutoff. -/
def Ladder (u ceiling : ℕ) : List ℕ → Prop
  | [] => ceiling = cutoff.2 + separation
  | p :: ps =>
    p ∈ roster ∧ (slot u p).hi + separation ≤ ceiling ∧
    (slot u p).lo ≤ (slot u p).hi ∧ cutoff.2 + separation ≤ (slot u p).lo ∧
    Ladder (u*p) (slot u p).lo ps

namespace Audit

structure Cursor where
  n : ℕ
  ceiling : ℕ

abbrev Ticket := ℕ × ℕ

def value (z : Ticket) := entry z.1 (geom z.1 (z.2 % 32))

def move (a : Cursor) (z : Ticket) : Cursor := ⟨a.n*z.1, (value z).lo⟩

def row (a : Cursor) (z : Ticket) : Bool :=
  let p := z.1
  let b := z.2 % 32
  let x := value z
  p ≤ 65536 && a.n % p^b == 0 && a.n % p^(b+1) != 0 &&
    x.hi + separation ≤ a.ceiling && x.lo ≤ x.hi && cutoff.2 + separation ≤ x.lo

def scan (a : Cursor) : List Ticket → Bool
  | [] => true
  | z::zs => row a z && scan (move a z) zs

theorem scan_sound {a : Cursor} (zs : List Ticket) (ha : 0 < a.n)
    (hp : ∀ p ∈ zs.map Prod.fst, Nat.Prime p) (h : scan a zs = true)
    (last : (zs.foldl move a).ceiling = cutoff.2 + separation) :
    Ladder a.n a.ceiling (zs.map Prod.fst) := by
  induction zs generalizing a with
  | nil => exact last
  | cons z zs ih =>
    simp only [scan, row, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨hT,he⟩,hne⟩,hc⟩,ho⟩,hl⟩,hs⟩ := h
    have hpz := hp z.1 List.mem_cons_self
    rw [List.map_cons, Ladder, show slot a.n z.1 = value z from
      congrArg (fun b => entry z.1 (geom z.1 b)) (val_eq ha hpz he hne)]
    exact ⟨mem_roster.mpr ⟨hpz,hT⟩, hc, ho, hl,
      ih (a := move a z) (Nat.mul_pos ha hpz.pos)
        (fun p h => hp p (List.mem_cons_of_mem _ h)) hs last⟩

theorem concatenate (xs ys : List Ticket) (a : Cursor)
    (hx : scan a xs = true) (hy : scan (xs.foldl move a) ys = true) :
    scan a (xs ++ ys) = true := by
  induction xs generalizing a with
  | nil => exact hy
  | cons x xs ih =>
    exact Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp hx).1,
      ih (move a x) (Bool.and_eq_true_iff.mp hx).2 hy⟩

def block (xs : List Ticket) (a : Cursor) (i : ℕ) : Bool :=
  let n := i * 512
  scan ((xs.take n).foldl move a) ((xs.drop n).take 512)

theorem take_blocks (xs : List Ticket) (a : Cursor) (n : ℕ)
    (h : ∀ i < n, block xs a i = true) :
    scan a (xs.take (n*512)) = true := by
  induction n with
  | zero => exact rfl
  | succ n ih =>
    rw [Nat.succ_mul, List.take_add]
    exact concatenate _ _ a (ih fun i hi => h i (Nat.lt_succ_of_lt hi)) (h n n.lt_succ_self)

/-- The first three valuations precede the existing 96-bit records. -/
def tickets := (2 :: multipliers).zip (0 :: 0 :: 1 :: codes)

def firstCursor : Cursor := ⟨1, Q⟩

/-- Candidate valuations at the endpoint. Both divisibility tests are
checked even for primes in the final, single-occurrence range. -/
def exponent (q : ℕ) : ℕ :=
  if 353 ≤ q then 1 else if 59 ≤ q then 2 else if 23 ≤ q then 3
  else if 13 ≤ q then 4 else if 11 ≤ q then 5 else if 7 ≤ q then 6
  else if 5 ≤ q then 7 else if 3 ≤ q then 11 else 19

def endTest (n q : ℕ) : Bool :=
  if primeBit q = 1 then
    let b := exponent q
    n % q^b == 0 && n % q^(b+1) != 0 && (entry q (geom q b)).hi < cutoff.1
  else true

def sweep (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, a => f a
  | k+1, a => sweep f k a && sweep f k (a+2^k)

theorem sweep_sound {f : ℕ → Bool} {k a : ℕ} (h : sweep f k a = true)
    (q : ℕ) (hq : q ∈ List.range' a (2^k)) : f q = true := by
  induction k generalizing a with
  | zero => exact (show q = a by simpa using hq).symm ▸ h
  | succ k ih =>
    rw [pow_succ, Nat.mul_two, ← List.range'_append_1, List.mem_append] at hq
    exact hq.elim (ih (Bool.and_eq_true_iff.mp h).1) (ih (Bool.and_eq_true_iff.mp h).2)

theorem stops_of_sweep {n : ℕ} (hn : 0 < n) (hs : sweep (endTest n) 16 1 = true) :
    Stops n := by
  intro q hq
  have he := sweep_sound hs q (List.mem_filter.mp hq).1
  simp only [endTest, (show primeBit q = 1 from
    of_decide_eq_true (List.mem_filter.mp hq).2),
    ite_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at he
  simpa only [slot, val_eq hn (mem_roster.mp hq).1 he.1.1 he.1.2] using he.2

theorem join_sweep {f : ℕ → Bool} {k a : ℕ} (hl : sweep f k a = true)
    (hr : sweep f k (a+2^k) = true) : sweep f (k+1) a = true :=
  Bool.and_eq_true_iff.mpr ⟨hl,hr⟩

theorem finish (blocks : ∀ i : Fin 14, block tickets firstCursor i.val = true)
    (last : (tickets.foldl move firstCursor).ceiling = cutoff.2 + separation)
    (henough : (2 :: multipliers).length ≤ (0 :: 0 :: 1 :: codes).length) :
    Ladder 1 Q (2 :: multipliers) := by
  have ht : tickets.map Prod.fst = 2 :: multipliers := List.map_fst_zip henough
  have hlen : tickets.length ≤ 14*512 := by
    rw [← List.length_map (f := Prod.fst), ht, List.length_cons, transition_count]
    decide
  have hs := take_blocks tickets firstCursor 14 (fun i hi => blocks ⟨i,hi⟩)
  rw [List.take_of_length_le hlen] at hs
  exact ht ▸ scan_sound tickets (a := firstCursor) Nat.zero_lt_one
    (fun p h => (List.mem_cons.mp (show p ∈ 2 :: multipliers from ht ▸ h)).elim
      (fun e => e.symm ▸ Nat.prime_two) (fun he => A279609StepProof.trace_primes he)) hs last

-- Each reduction is independent. The kernel can release the arithmetic
-- expressions for one block before reducing the next.
set_option maxRecDepth 26000
set_option maxHeartbeats 150000000

private theorem blocks : ∀ i : Fin 14, block tickets firstCursor i.val = true := by
  intro i
  fin_cases i
  all_goals decide +kernel

private theorem last :
    (tickets.foldl move firstCursor).ceiling = cutoff.2 + separation := by
  decide +kernel

private theorem enough : (2 :: multipliers).length ≤ (0 :: 0 :: 1 :: codes).length := by
  decide +kernel

theorem selected_order : Ladder 1 Q (2 :: multipliers) :=
  finish blocks last enough

private theorem sweep_all : sweep (endTest endpoint) 16 1 = true := by
  rw [endpoint, terminal_product]
  iterate 5 all_goals apply join_sweep
  all_goals decide +kernel

theorem terminal_stop : Stops endpoint := stops_of_sweep endpoint_pos sweep_all

end Audit

end A279609Queue

#print axioms A279609Queue.Audit.selected_order
#print axioms A279609Queue.Audit.terminal_stop
