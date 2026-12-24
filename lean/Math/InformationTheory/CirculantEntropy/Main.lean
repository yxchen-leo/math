module

-- Math collection. Rebased project imports. Qualified OMA.solution as OMA.S_mo_176987.solution to avoid collisions between catalogue problems. See notices/sources.json.

public import Math.InformationTheory.CirculantEntropy.Development

/-!
# Solution for the paper
Proofs of the advertised statements, with the independent interface restated below.
Definitions adapted from Left to Solve and the accompanying development. See NOTICE.
-/

@[expose] public section
noncomputable section

namespace CirculantClaim
open Finset

/-- A length-n string. All entropies below refer to the uniform law on the input type. -/
abbrev Bits (n : ℕ) := Fin n → Bool

/-- Integer value of a bit. -/
def bit (b : Bool) : ℤ := if b then 1 else 0

/-- Column index j minus the shift i, computed modulo n. -/
def shift (n : ℕ) (hn : 0 < n) (i : ℕ) (j : Fin n) : Fin n :=
  ⟨(j.val + n - i % n) % n, Nat.mod_lt _ hn⟩

/-- Number of inputs mapping to a specified output. -/
def countAt {Ω A : Type*} [Fintype Ω] [DecidableEq A] (X : Ω → A) (a : A) : ℕ :=
  (univ.filter fun w => X w = a).card

/-- Shannon entropy in bits. The sum runs over the image to avoid zero probabilities. -/
def entropy {Ω A : Type*} [Fintype Ω] [DecidableEq A] (X : Ω → A) : ℝ :=
  -(univ.image X).sum fun a =>
    ((countAt X a : ℝ) / (Fintype.card Ω : ℝ)) *
    (Real.log ((countAt X a : ℝ) / (Fintype.card Ω : ℝ)) / Real.log 2)

/-- Consecutive cyclic correlations on the uniform product space of two strings. -/
def correlations (n s : ℕ) (hn : 0 < n) (p : Bits n × Bits n) : Fin s → ℤ :=
  fun i => univ.sum fun j : Fin n => bit (p.1 (shift n hn i.val j)) * bit (p.2 j)

/-- Conditional entropy averaged over the specified second input. -/
def givenSecond {n s : ℕ} (Y : Bits n × Bits n → Fin s → ℤ) : ℝ :=
  (∑ v, entropy (fun r => Y (r,v))) / Fintype.card (Bits n)

/-- Width is rounded down. Only this width uses a base-two logarithm. -/
def width (h : ℕ) := ⌊(h : ℝ) * (Real.log h / Real.log 2)⌋₊

/-- All entries are zero or one. -/
def binary {h n : ℕ} (M : Matrix (Fin h) (Fin n) ℤ) : Prop :=
  ∀ i j, M i j = 0 ∨ M i j = 1

/-- Entries agree on each diagonal of fixed column minus row. -/
def toeplitz {h n : ℕ} (M : Matrix (Fin h) (Fin n) ℤ) : Prop :=
  ∀ i k : Fin h, ∀ j l : Fin n, i.val + l.val = k.val + j.val → M i j = M k l

/-- Ordinary matrix-vector product with integer sums. -/
def output {h n : ℕ} (M : Matrix (Fin h) (Fin n) ℤ) (v : Bits n) :=
  M.mulVec (fun j => bit (v j))

/-- The first h rows of the circulant with the specified first row. -/
def initialRows {n : ℕ} (hn : 0 < n) (r : Bits n) (h : ℕ) : Matrix (Fin h) (Fin n) ℤ :=
  Matrix.of (fun i j => bit (r (shift n hn (0 + i.val) j)))

/-- Theorem 1.1. The two conditioning variables give the same average entropy.
The alternative row threshold requires log n greater than 250. -/
theorem conditional_bound (n s : ℕ) (hn : 2 ≤ n)
    (hs : ⌊(10 : ℝ) * n / Real.log n⌋₊ ≤ s ∨
      (250 < Real.log n ∧ ⌊(15/2 : ℝ) * n / Real.log n⌋₊ ≤ s)) :
    let Y := correlations n s (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hn)
    (n : ℝ) / 10 ≤ givenSecond Y ∧
    givenSecond Y = (∑ r, entropy (fun v => Y (r,v))) / Fintype.card (Bits n) ∧
    givenSecond Y ≤ entropy Y := by
  exact EntropyPaper.correlations n s hn hs

/-- Theorem 1.2. A single fixed binary Toeplitz matrix has both entropy bounds. -/
theorem matrix_exists (h : ℕ) (hh : 2 ≤ h) :
    ∃ M : Matrix (Fin h) (Fin (width h)) ℤ, binary M ∧ toeplitz M ∧
      (h : ℝ) * (Real.log h / Real.log 2) / 300 ≤ (width h : ℝ) / 150 ∧
      (width h : ℝ) / 150 ≤ entropy (output M) := by
  exact EntropyPaper.toeplitz h hh

/-- Theorem 1.2, average assertion at the stated width. The positive width
and the lower bound for uniformly random first rows are proved together. -/
theorem matrix_average (h : ℕ) (hh : 2 ≤ h) :
    ∃ hn : 0 < width h, (width h : ℝ) / 150 ≤
      (∑ r : Bits (width h), entropy (output (initialRows hn r h))) /
        Fintype.card (Bits (width h)) := by
  obtain ⟨hn, hr, _⟩ := BinaryToeplitz.sizes hh
  refine ⟨by unfold width; unfold BinaryToeplitz.width at hn; omega, ?_⟩
  exact BinaryToeplitz.average hn hr

/-- The number of rows in the original question. -/
def rows (n : ℕ) := ⌊(10:ℝ) * n / Real.log n⌋₊

/-- The catalogue binder N does not occur in its conclusion. -/
def catalogue : Prop :=
  ∃ _N : ℕ, ∀ (n : ℕ) (hn : 2 ≤ n), (n:ℝ)/10 ≤
    entropy (correlations n (rows n) (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hn))

def realMatrix (n s : ℕ) (hn : 0 < n) (x : Bits n) : Matrix (Fin s) (Fin n) ℝ :=
  Matrix.of fun i j => (bit (x (shift n hn i.val j)) : ℝ)

def realProduct (n s : ℕ) (hn : 0 < n) (p : Bits n × Bits n) : Fin s → ℝ :=
  (realMatrix n s hn p.1).mulVec (fun j => (bit (p.2 j) : ℝ))

/-- In MathOverflow 176987, N really bounds the dimensions below and the
matrix is a nonempty proper prefix of the real circulant matrix. -/
def originalProblem : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, ∃ hn : 0 < n, 0 < rows n ∧ rows n < n ∧
    (n:ℝ)/10 ≤ entropy (realProduct n (rows n) hn)

/-- Shared-input collisions, counted over ordered triples (x,x',v). -/
def pairs {n s : ℕ} (Y : Bits n × Bits n → Fin s → ℤ) : ℝ :=
  ∑ v, ∑ x, (countAt (fun t => Y (t,v)) (Y (x,v)) : ℝ)

/-- Equation (1.1) and the product with the first s rows use the same indexing. -/
theorem correlation {n s : ℕ} (hn : 0 < n) (x v : Bits n) (i : Fin s) :
    correlations n s hn (x,v) i =
    ∑ j : Fin n, bit (x j) * bit (v ⟨(j.val+i.val)%n, Nat.mod_lt _ hn⟩) :=
  Circulant.Conditional.correlation hn x v i

theorem entropy_bits (n : ℕ) : entropy (id : Bits n → Bits n) = n :=
  Circulant.Conditional.entropy_bits n

theorem entropy_matrix {n s : ℕ} (hn : 0 < n) (hs : 0 < s) :
    entropy (realMatrix n s hn) = n :=
  Circulant.Conditional.entropy_matrix hn hs

theorem real_agrees (n s : ℕ) (hn : 0 < n) :
    entropy (realProduct n s hn) = entropy (correlations n s hn) :=
  Circulant.Conditional.real_agrees n s hn

theorem cutoff (n : ℕ) (hn : 2 ≤ n) : rows n < n ↔ 22027 ≤ n :=
  Circulant.Conditional.cutoff n hn

theorem catalogue_iff_all : catalogue ↔ ∀ (n : ℕ) (hn : 2 ≤ n),
    (n:ℝ)/10 ≤ entropy (correlations n (rows n) (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hn)) :=
  Circulant.Conditional.catalogue_iff_all

theorem catalogue_solution : catalogue :=
  OMA.S_mo_176987.solution

theorem original_of_catalogue (h : catalogue) : originalProblem :=
  Circulant.Conditional.original_of_catalogue h

theorem original : originalProblem :=
  Circulant.Conditional.original

theorem real_bound (n : ℕ) (hn : 22027 ≤ n) :
    0 < rows n ∧ rows n < n ∧
    (n:ℝ)/10 ≤ entropy (realProduct n (rows n) (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 22026) hn)) :=
  Circulant.Conditional.real_bound n hn

/-- Section 2, parity range. -/
theorem parity_range (n : ℕ) (hn : 2 ≤ n) (hl : Real.log n ≤ 99) :
    (n:ℝ)/10 ≤ givenSecond (correlations n (rows n) (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hn)) :=
  Circulant.Conditional.small n hn hl

/-- Section 2, range of the estimate modulo sixteen. -/
theorem middle_range (n : ℕ) (hn : 2 ≤ n) (hl : 99 < Real.log n) (hu : Real.log n ≤ 250) :
    (n:ℝ)/10 ≤ givenSecond (correlations n (rows n) (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hn)) :=
  Circulant.Conditional.medium n hn hl hu

/-- Equation (1.4) after clearing the denominator 2^(3n) and the factor 2^(-n/10). -/
theorem collisions (n s : ℕ) (hn : 2 ≤ n) (hl : 250 < Real.log n)
    (hs : ⌊(15/2:ℝ)*n/Real.log n⌋₊ ≤ s) :
    (2:ℝ)^((n:ℝ)/10) * pairs (correlations n s (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hn)) ≤
      (2:ℝ)^(3*n) * Real.exp (-(n:ℝ)/20000) :=
  Circulant.Conditional.fewer_collisions n s hn hl hs

theorem all_heights (h : ℕ) :
    ∃ M : Matrix (Fin h) (Fin (width h)) ℤ, binary M ∧ toeplitz M ∧
    (h:ℝ)*(Real.log h/Real.log 2)/300 ≤ entropy (output M) :=
  BinaryToeplitz.all_heights h

/-- Clifford, Jalsenius and Sach, Conjecture 1 with floor rounding. -/
theorem cjs :
    ∃ α γ : ℝ, 0 < α ∧ α ≤ 1 ∧ 0 < γ ∧ γ ≤ 1 ∧ ∀ h : ℕ, 1 ≤ h →
      ∃ M : Matrix (Fin h) (Fin ⌊α*h*(Real.log h/Real.log 2)⌋₊) ℤ, binary M ∧
        toeplitz M ∧ γ*h*(Real.log h/Real.log 2) ≤ entropy (output M) :=
  BinaryToeplitz.cjs

theorem width_pow (e : ℕ) : width (2^e) = 2^e * e :=
  BinaryToeplitz.width_pow e

theorem power_matrix (e : ℕ) :
    ∃ M : Matrix (Fin (2^e)) (Fin (2^e * e)) ℤ, binary M ∧ toeplitz M ∧
      (2:ℝ)^e * e / 300 ≤ entropy (output M) :=
  BinaryToeplitz.power_matrix e

/-- Section 7, embedding the matrices in one vector under the fit and gap hypotheses. -/
theorem simultaneous {ι : Type} {N : ℕ} (e g : ι → ℕ)
    (fit : ∀ p, 2^e p * e p + g p + 2^e p ≤ N)
    (sep : ∀ p q, p ≠ q → 2^e p * e p + g p + 2^e p < g q ∨
                            2^e q * e q + g q + 2^e q < g p) :
    ∃ F : Fin N → Bool, ∀ p, ∃ M : Matrix (Fin (2^e p)) (Fin (2^e p * e p)) ℤ,
      binary M ∧ toeplitz M ∧ (2:ℝ)^e p * e p / 300 ≤ entropy (output M) ∧
      ∀ i j (u : Fin N), N - 1 - 2^e p * e p - g p - i.val + j.val = u.val →
        bit (F u) = M i j :=
  BinaryToeplitz.Online.simultaneous e g fit sep

/-- Both exact values in Section 8. -/
theorem two_bits :
    givenSecond (correlations 2 (rows 2) (Nat.zero_lt_succ 1)) = 11/8 ∧
    pairs (correlations 2 (rows 2) (Nat.zero_lt_succ 1)) / 64 = 15/32 :=
  Circulant.Conditional.Example.at_rows

open MeasureTheory
open scoped ENNReal

namespace CellProbe

abbrev Word (w : ℕ) := Fin (2^w)
abbrev RAM (w : ℕ) := Word w → Word w

/-- Reads branch on the returned word. Both reads and writes cost one. -/
inductive Tree (w : ℕ)
  | answer (z : ℤ)
  | read (c : Word w) (next : Word w → Tree w)
  | write (c v : Word w) (next : Tree w)

variable {N w : ℕ}

/-- Return the answer, final contents and number of probes. -/
def run : Tree w → RAM w → ℤ × RAM w × ℕ
  | .answer z, m => (z,m,0)
  | .read c k, m =>
      let (z,m',p) := run (k (m c)) m
      (z,m',p+1)
  | .write c v k, m =>
      let (z,m',p) := run k (Function.update m c v)
      (z,m',p+1)

abbrev Protocol (w : ℕ) := RAM w × (ℕ → Bool → Tree w)
def atTime (x : Bits N) (j : ℕ) := if h : j < N then x ⟨j,h⟩ else false

def memory (P : Protocol w) (x : Bits N) : ℕ → RAM w
  | 0 => P.1
  | t+1 => (run (P.2 t (atTime x t)) (memory P x t)).2.1

def update (P : Protocol w) (x : Bits N) (t : ℕ) :=
  run (P.2 t (atTime x t)) (memory P x t)

def correct (F : Bits N) (P : Protocol w) (x : Bits N) :=
  ∀ t < N, (update P x t).1 =
    ∑ j ∈ range (t+1), bit (atTime F (N-1-t+j)) * bit (atTime x j)

def cost (P : Protocol w) (x : Bits N) :=
  ∑ t ∈ range N, (update P x t).2.2

def lg (x : ℝ) := Real.log x / Real.log 2
end CellProbe


namespace CellProbe

open BinaryToeplitz.Online
variable {N w : ℕ}

def translate : Tree w → Plan w
  | .answer z => .finish z
  | .read c k => .read c (fun v => translate (k v))
  | .write c v k => .write c v (translate k)

def algorithm (P : Protocol w) : Algorithm w :=
  ⟨P.1, fun t b => translate (P.2 t b)⟩

theorem run_eq (q : Tree w) (m : RAM w) :
    run q m = (((translate q).play m).reply,
      ((translate q).play m).after,(translate q).cost m) := by
  induction q generalizing m with
  | answer z => rfl
  | read c k ih =>
    rw [run,ih (m c) m]
    rfl
  | write c v k ih =>
    rw [run,ih (Function.update m c v)]
    rfl

theorem memory_eq (P : Protocol w) (x : Bits N) (t : ℕ) :
    memory P x t = memoryAt (algorithm P).machine x t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [memory,ih,run_eq]
    rfl

theorem probes_eq (P : Protocol w) (x : Bits N) :
    probes (algorithm P) x = cost P x := by
  unfold cost probes
  apply Finset.sum_congr rfl
  intro t _
  rw [update, memory_eq, run_eq]
  rfl

theorem correct_to {P : Protocol w} {F x : Bits N} (hc : correct F P x) :
    CorrectOn F (algorithm P).machine x := by
  intro t ht
  have h := hc t ht
  rw [update,memory_eq,run_eq] at h
  exact h

end CellProbe

open CellProbe
universe u

/-- Online convolution. The choice of the fixed vector precedes the
word size and the random protocol. One input witnesses the bound. -/
theorem online {N : ℕ} (hN : 2^64 ≤ N) :
    ∃ F : Bits N, ∀ w : ℕ, 1 ≤ w →
      ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (P : Ω → Protocol w),
        (∀ x : Bits N, AEMeasurable (fun ω => (cost (P ω) x : ℝ≥0∞)) μ) →
        (∀ x, ∀ᵐ ω ∂μ, correct F (P ω) x) →
        ∃ x : Bits N, ENNReal.ofReal ((N:ℝ) * ((lg N)^2 / (2073600*w*lg (lg N)))) ≤
          ∫⁻ ω, (cost (P ω) x : ℝ≥0∞) ∂μ := by
  obtain ⟨F,hF⟩ := BinaryToeplitz.Online.online_convolution.{u} hN
  refine ⟨F,?_⟩
  intro w hw Ω mΩ μ inst P hm hp
  have hm' : ∀ x : Bits N,
      AEMeasurable (fun ω => (BinaryToeplitz.Online.probes (algorithm (P ω)) x : ℝ≥0∞)) μ := by
    simpa only [probes_eq] using hm
  have hh := hF w hw Ω μ (fun ω => algorithm (P ω)) hm' (fun x =>
    (hp x).mono (fun _ h => correct_to h))
  simp only [probes_eq] at hh
  exact hh

/-- The entropy cap for s rows and the necessary row count for n/10 bits. -/
theorem row_count (n s : ℕ) (hn : 0 < n) :
    (∀ (p : Bits n × Bits n) (i : Fin s),
      0 ≤ correlations n s hn p i ∧ correlations n s hn p i ≤ n) ∧
    (univ.image (correlations n s hn)).card ≤ (n+1)^s ∧
    entropy (correlations n s hn) ≤ (s : ℝ) * (Real.log (n+1) / Real.log 2) ∧
    ((n : ℝ) / 10 ≤ entropy (correlations n s hn) →
      (n : ℝ) / (10 * (Real.log (n+1) / Real.log 2)) ≤ s) := by
  exact ⟨Circulant.RowCount.coordinate hn, Circulant.RowCount.range_size hn,
    Circulant.RowCount.necessary hn⟩

/-- First rows on which the selected binary row kills every column of a block. -/
def blockEvent {n s : ℕ} (hn : 0 < n) (L d : ℕ) (a : Fin s → ZMod 2) : Finset (Bits n) :=
  univ.filter fun r => ∀ j : Fin n, L ≤ j.val → j.val < L + d →
    (∑ i, a i * (bit (r (shift n hn i.val j)) : ZMod 2)) = 0

/-- First rows for which at least one of the 22 blocks fails to have full row rank. -/
def deficientRows {n : ℕ} (s : ℕ) (hn : 0 < n) : Finset (Bits n) :=
  univ.biUnion fun b : Fin 22 =>
    ((univ : Finset (Fin s → ZMod 2)).erase 0).biUnion
      (blockEvent hn (s + b.val * (s + 15)) (s + 15))

/-- Exact count for one nonzero row and the strict 22-block probability estimates. -/
theorem block_count (n s : ℕ) (hn : 0 < n) (hs : 0 < s) :
    (∀ L d : ℕ, s ≤ L → L+d ≤ n → ∀ a : Fin s → ZMod 2, a ≠ 0 →
      (blockEvent hn L d a).card = 2^(n-d)) ∧
    (s + 22*(s+15) ≤ n →
      (deficientRows s hn).card ≤ 22 * ((2^s - 1) * 2^(n-(s+15))) ∧
      2^15 * (deficientRows s hn).card < 22 * 2^n ∧
      1000 * (deficientRows s hn).card < 2^n) := by
  exact ⟨fun _ _ hL hfit a ha => Circulant.BlockCount.exact_count hn hs hL hfit a ha,
    fun h => Circulant.BlockCount.bad_bound hn hs h⟩

end CirculantClaim
end
