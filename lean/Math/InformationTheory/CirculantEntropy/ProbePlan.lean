module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.InformationTheory.CirculantEntropy.ProbeLog

/-!
# Adaptive read and write decision trees
-/

@[expose] public section
noncomputable section

open OMA.S_mo_176987 Finset Circulant Circulant.Conditional

namespace BinaryToeplitz.Online

set_option maxHeartbeats 950000

variable {w N : ℕ}


/-- Fixing the random tapes gives a decision tree for each time and
each incoming bit. Each read may choose a new tree after seeing the
value at the requested cell. Writes take effect immediately. -/
inductive Plan (w : ℕ)
  | finish (answer : ℤ)
  | read (c : Cell w) (next : Cell w → Plan w)
  | write (c v : Cell w) (next : Plan w)

namespace Plan

def mark (c : Cell w) (u : Update w) :=
  {u with touched := insert c u.touched}

def play : Plan w → Memory w → Update w
  | .finish z, m => ⟨∅,z,m⟩
  | .read c f, m => mark c (play (f (m c)) m)
  | .write c v q, m => mark c (play q (Function.update m c v))

/-- Repeated touches, including writes, are counted with multiplicity. -/
def cost : Plan w → Memory w → ℕ
  | .finish _, _ => 0
  | .read c f, m => cost (f (m c)) m + 1
  | .write c v q, m => cost q (Function.update m c v) + 1

theorem card_le (q : Plan w) (m : Memory w) : (play q m).touched.card ≤ cost q m := by
  induction q generalizing m with
  | finish z => simp [cost,play]
  | read c f ih =>
    rw [play,cost]
    exact le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right (ih (m c) m) 1)
  | write c v q ih =>
    rw [play,cost]
    exact le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right (ih _) 1)

theorem no_write (q : Plan w) (m : Memory w) (d : Cell w) (h : d ∉ (play q m).touched) :
    (play q m).after d = m d := by
  induction q generalizing m with
  | finish z => rfl
  | read c f ih =>
    simp only [play,mark,mem_insert,not_or] at h
    exact ih (m c) m h.2
  | write c v q ih =>
    simp only [play,mark,mem_insert,not_or] at h
    exact (ih (Function.update m c v) h.2).trans (Function.update_of_ne h.1 _ _)

theorem locality (q : Plan w) (m m' : Memory w)
    (he : ∀ c ∈ (play q m).touched, m c = m' c) :
    (play q m).reply = (play q m').reply ∧
    ∀ c, m c = m' c → (play q m).after c = (play q m').after c := by
  induction q generalizing m m' with
  | finish z => exact ⟨rfl,fun _ h => h⟩
  | read c f ih =>
    rw [play,play,← he c (Finset.mem_insert_self _ _)]
    exact ih (m c) m m' (fun d hd => he d (Finset.mem_insert_of_mem hd))
  | write c v q ih =>
    have lift (d : Cell w) (hd : m d = m' d) :
        Function.update m c v d = Function.update m' c v d := by
      by_cases h : d = c
      · subst d
        simp
      · rw [Function.update_of_ne h,Function.update_of_ne h,hd]
    have hs := ih (Function.update m c v) (Function.update m' c v)
      (fun d hd => lift d (he d (Finset.mem_insert_of_mem hd)))
    exact ⟨hs.1,fun d hd => hs.2 d (lift d hd)⟩

end Plan

/-- After fixing the input-independent random tape, there is one plan
for each update time and incoming bit. All persistent state is in RAM. -/
structure Algorithm (w : ℕ) where
  initial : Memory w
  plan : ℕ → Bool → Plan w

def Algorithm.machine (A : Algorithm w) : Machine w :=
  ⟨A.initial,fun t b => (A.plan t b).play,
    fun t b => (A.plan t b).no_write,fun t b => (A.plan t b).locality⟩

def probes (A : Algorithm w) (x : Fin N → Bool) : ℕ :=
  ∑ t ∈ range N, (A.plan t (inputAt x t)).cost (memoryAt A.machine x t)

theorem total_le_probes (A : Algorithm w) (x : Fin N → Bool) :
    total A.machine x ≤ probes A x :=
  sum_le_sum fun t _ => (A.plan t (inputAt x t)).card_le (memoryAt A.machine x t)

end BinaryToeplitz.Online
end
