module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.InformationTheory.CirculantEntropy.ProbeMessage

/-!
# Recovering a block of outputs from the transferred cells
-/

@[expose] public section
noncomputable section

open OMA.S_mo_176987 Finset Circulant Circulant.Conditional

namespace BinaryToeplitz.Online

set_option maxHeartbeats 950000

variable {w N : ℕ}

abbrev Memory (w : ℕ) := Cell w → Cell w

/-- Result of processing one update, including the distinct addresses
accessed. A cell that is read or written several times is counted once. -/
structure Update (w : ℕ) where
  touched : Finset (Cell w)
  reply : ℤ
  after : Memory w

/-- A deterministic probe algorithm may depend on the time, current bit
and current memory. Untouched cells are unchanged. Agreement on the
addresses accessed in one run forces the same output and preserves
agreement on any cell where the two memories agreed. This allows
adaptive reads and writes within each update. -/
structure Machine (w : ℕ) where
  initial : Memory w
  step : ℕ → Bool → Memory w → Update w
  unchanged : ∀ t b m c, c ∉ (step t b m).touched → (step t b m).after c = m c
  local_step : ∀ t b m m', (∀ c ∈ (step t b m).touched, m c = m' c) →
    (step t b m).reply = (step t b m').reply ∧
    ∀ c, m c = m' c → (step t b m).after c = (step t b m').after c

def inputAt (x : Fin N → Bool) (t : ℕ) := if h : t < N then x ⟨t,h⟩ else false

def memoryAt (p : Machine w) (x : Fin N → Bool) : ℕ → Memory w
  | 0 => p.initial
  | t+1 => (p.step t (inputAt x t) (memoryAt p x t)).after

def runAt (p : Machine w) (x : Fin N → Bool) (t : ℕ) :=
  p.step t (inputAt x t) (memoryAt p x t)

def total (p : Machine w) (x : Fin N → Bool) : ℕ :=
  ∑ r ∈ range N, (runAt p x r).touched.card

def visits (p : Machine w) (x : Fin N → Bool) (c : Cell w) (s t : ℕ) :=
  ∃ r, s ≤ r ∧ r < t ∧ c ∈ (runAt p x r).touched

open scoped Classical in
def transfer (p : Machine w) (x : Fin N → Bool) (s cut stop : ℕ) : Message w :=
  fun c => if visits p x c s cut ∧ visits p x c cut stop then
    some (memoryAt p x cut c) else none

lemma sent_iff (p : Machine w) (x : Fin N → Bool) (s cut stop : ℕ) (c : Cell w) :
    c ∈ sent (transfer p x s cut stop) ↔
    visits p x c s cut ∧ visits p x c cut stop := by
  classical
  rw [sent, Finset.mem_filter, transfer]
  simp only [Finset.mem_univ, true_and]
  split <;> simp_all

private lemma no_visit (p : Machine w) (x : Fin N → Bool) {s cut : ℕ} (hsc : s ≤ cut)
    {c : Cell w} (h : ¬ visits p x c s cut) : memoryAt p x cut c = memoryAt p x s c := by
  induction cut, hsc using Nat.le_induction with
  | base => rfl
  | succ t ht ih =>
    have hc : c ∉ (runAt p x t).touched := fun hc' => h ⟨t, ht, Nat.lt_succ_self t, hc'⟩
    rw [memoryAt,p.unchanged _ _ _ _ hc]
    apply ih
    rintro ⟨r,hr,hrt,hm⟩
    exact h ⟨r,hr,Nat.lt_succ_of_lt hrt,hm⟩

private lemma same_past (p : Machine w) {x y : Fin N → Bool} {s : ℕ}
    (before : ∀ r < s, inputAt x r = inputAt y r) :
    memoryAt p x s = memoryAt p y s := by
  induction s with
  | zero => rfl
  | succ r ih =>
    rw [memoryAt,memoryAt,before r (Nat.lt_succ_self r),
      ih (fun i hi => before i (Nat.lt_succ_of_lt hi))]

/-- Restart with the old memory on unlisted cells, overwriting every
listed address by its value at the end of the skipped interval. -/
def repair (m : Message w) (base : Memory w) : Memory w :=
  fun c => (m c).getD (base c)

private lemma repair_cell (p : Machine w) (x : Fin N → Bool) {s cut stop : ℕ}
    (hsc : s ≤ cut) {c : Cell w} (hc : visits p x c cut stop) :
    memoryAt p x cut c = repair (transfer p x s cut stop) (memoryAt p x s) c := by
  classical
  by_cases hv : visits p x c s cut
  · simp [repair,transfer,hv,hc]
  · simpa only [repair,transfer, hv,false_and, ite_false, Option.getD_none] using
      no_visit p x hsc hv

private def resume (p : Machine w) (x : Fin N → Bool) (cut : ℕ)
    (base : Memory w) : ℕ → Memory w
  | 0 => base
  | k+1 => (p.step (cut+k) (inputAt x (cut+k)) (resume p x cut base k)).after

private lemma simulation (p : Machine w) {x y : Fin N → Bool} {s cut stop : ℕ}
    (hsc : s ≤ cut)
    (tail : ∀ r, cut ≤ r → r < stop → inputAt x r = inputAt y r)
    (k : ℕ) (hk : cut+k < stop) :
    (runAt p x (cut+k)).reply =
      (p.step (cut+k) (inputAt y (cut+k))
        (resume p y cut (repair (transfer p x s cut stop) (memoryAt p x s)) k)).reply := by
  let base := repair (transfer p x s cut stop) (memoryAt p x s)
  have h (m : ℕ) (hm : cut+m ≤ stop) : ∀ c, visits p x c cut stop →
      memoryAt p x (cut+m) c = resume p y cut base m c := by
    induction m with
    | zero =>
      intro c hc
      exact repair_cell p x hsc hc
    | succ m ih =>
      have hd := ih (by omega)
      have he := p.local_step (cut+m) (inputAt x (cut+m))
        (memoryAt p x (cut+m)) (resume p y cut base m)
        (fun c hc => hd c ⟨cut+m,by omega,by omega,hc⟩)
      intro c hc
      rw [Nat.add_succ, memoryAt, resume, ← tail (cut+m) (by omega) (by omega)]
      exact he.2 c (hd c hc)
  have hg := p.local_step (cut+k) (inputAt x (cut+k))
    (memoryAt p x (cut+k)) (resume p y cut base k)
    (fun c hc => h k hk.le c ⟨cut+k,by omega,hk,hc⟩)
  rw [← tail (cut+k) (by omega) hk]
  exact hg.1

/-- Identical messages and identical exterior bits imply identical replies
through the end of the third interval, even for adaptive access patterns. -/
theorem decode (p : Machine w) {x y : Fin N → Bool} {s cut stop : ℕ}
    (hsc : s ≤ cut) (before : ∀ r < s, inputAt x r = inputAt y r)
    (tail : ∀ r, cut ≤ r → r < stop → inputAt x r = inputAt y r)
    (msg : transfer p x s cut stop = transfer p y s cut stop)
    (k : ℕ) (hk : cut+k < stop) :
    (runAt p x (cut+k)).reply = (runAt p y (cut+k)).reply := by
  have h₁ := simulation p hsc tail k hk
  have h₂ := simulation (x:=y) (y:=y) p hsc (stop:=stop) (fun _ _ _ => rfl) k hk
  rw [msg,same_past p before] at h₁
  exact h₁.trans h₂.symm


end BinaryToeplitz.Online
end
