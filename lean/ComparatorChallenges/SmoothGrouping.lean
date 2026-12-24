module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Basic.Real.ConjExponents
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Topology.Bases

@[expose] public section
/-! The problem in the log and infimum normalization, with no proof imports. -/
open Finset
noncomputable section
namespace EntropyGrouping
variable {ι : Type*} [Fintype ι] {n B : ℕ}

def factor (B : ℕ) (d : ℝ) : ℝ := ((B:ℝ) ^ (1/d)) / B

def constantOf (d k : ℝ) : ℝ :=
  (k / (1 - (1-k) ^ (Real.conjExponent d)) ^ (1/Real.conjExponent d)) ^ d

abbrev Cell (n B : ℕ) := Fin n ×ₗ Fin B

def rows (p : Cell n B → ℝ) (i : Fin n) : ℝ := ∑ j : Fin B, p (toLex (i,j))

/-- Unnormalized power sum in the definition of smooth Rényi entropy, before
taking the logarithm. Each retained coordinate is bounded by its original mass. -/
def sumsAt (α ε : ℝ) (p : ι → ℝ) : Set ℝ :=
  {v | ∃ q : ι → ℝ, (∀ i, 0 ≤ q i ∧ q i ≤ p i) ∧
    1-ε ≤ (∑ i, q i) ∧ v = ∑ i, (q i)^α}

/-- Base-two logarithms, finite alphabet, no renormalization. -/
def smoothedEntropy (α ε : ℝ) (p : ι → ℝ) : ℝ :=
  (1-α)⁻¹ * Real.logb 2 (sInf (sumsAt α ε p))

/-- The original right side written with the same logarithm as in (86). -/
def Equation86 (B : ℕ) (ρ ε : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ p : Cell n B → ℝ, (∀ x, 0 ≤ p x) → Antitone p → (∑ x, p x) = 1 →
  (2:ℝ)^(ρ * smoothedEntropy (1/(1+ρ)) ε (rows p)) ≤
     1-ε + (2:ℝ)^ρ * (2:ℝ)^(ρ * smoothedEntropy (1/(1+ρ)) ε p - ρ * Real.logb 2 B)

/-- Replace the coefficient in the proposed inequality by a real number c. -/
def EntropyWorks (B : ℕ) (ρ ε c : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ p : Cell n B → ℝ, (∀ x, 0 ≤ p x) → Antitone p → (∑ x, p x) = 1 →
    (2:ℝ)^(ρ * smoothedEntropy (1/(1+ρ)) ε (rows p)) ≤
      1-ε + c * (2:ℝ)^(ρ * smoothedEntropy (1/(1+ρ)) ε p)

end EntropyGrouping
end

noncomputable section
namespace EntropyGrouping
open Finset
variable {B : ℕ}

def jointValues {ι : Type*} [Fintype ι] {m : ℕ}
    (d s : ℝ) (p : Fin m → ι → ℝ) : Set ℝ :=
  {v | ∃ q : Fin m → ι → ℝ, (∀ y i, 0 ≤ q y i ∧ q y i ≤ p y i) ∧
    s ≤ (∑ y, ∑ i, q y i) ∧ v = ∑ y, (∑ i, q y i ^ (1/d))^d}

/-- The power form of conditional smoothing. Each y has its own ordering,
while the rows share one global budget. -/
def JointWorks (B : ℕ) (d s c : ℝ) : Prop :=
  ∀ m n : ℕ, 0 < n → ∀ p : Fin m → Cell n B → ℝ,
    (∀ y x, 0 ≤ p y x) → (∀ y, Antitone (p y)) → (∑ y, ∑ x, p y x) = 1 →
    sInf (jointValues d s (fun y => rows (p y))) ≤ s + c * sInf (jointValues d s p)

def P : Fin 4 → ℝ :=
  ![531441/531444, 1/531444, 1/531444, 1/531444]

def Z (j : Fin 2) : ℝ :=
  ∑ i : Fin 4, if (i.val / 3 = j.val) then P i else 0

def renyi {n : ℕ} (a : ℝ) (p : Fin n → ℝ) : ℝ :=
  (1 - a)⁻¹ * Real.logb 2 (∑ i, (p i)^a)

def blockNorm (d : ℝ) (f : Fin B → ℝ) : ℝ := (∑ i, (f i)^d) ^ (1/d)

def Ordered (n : ℕ) (u : ℕ → Fin B → ℝ) : Prop :=
  (∀ i j, 0 ≤ u i j) ∧ (∀ i, Antitone (u i)) ∧
    ∀ i < n, ∀ j l, u (i+1) l ≤ u i j

def second (hB : 0 < B) (u : ℕ → Fin B → ℝ) : ℝ :=
  if h : 1 < B then u 0 ⟨1,h⟩ else u 1 ⟨0,hB⟩

def bestFirst (d k : ℝ) : ℝ :=
  (1-k)^((d-1)⁻¹) * (k / (1 - (1-k)^Real.conjExponent d))

def rootMass (d : ℝ) (n : ℕ) (q : ℕ → Fin B → ℝ) : ℝ :=
  ∑ i ∈ range n, ∑ j, q i j ^ (1/d)

def normalize (d : ℝ) (n : ℕ) (q : ℕ → Fin B → ℝ) (i : ℕ) (j : Fin B) : ℝ :=
  q i j ^ (1/d) / rootMass d n q

def retainedRatio (d : ℝ) (n : ℕ) (q : ℕ → Fin B → ℝ) : ℝ :=
  ((∑ i ∈ range n, (∑ j, q i j) ^ (1/d))^d - ∑ i ∈ range n, ∑ j, q i j) /
    rootMass d n q ^ d

def endGain (B : ℕ) (d : ℝ) : ℝ :=
  (range (B+1)).sup' (nonempty_range_iff.mpr (Nat.succ_ne_zero B))
    (fun l => (l:ℝ)^(1/d) - factor B d * l)

end EntropyGrouping
end

open EntropyGrouping Finset Filter Topology

/- Specification only. Placeholder proofs are deliberate. Never imported by Solution. -/
namespace SmoothGroupingClaim

theorem optimum (B : ℕ) (ρ ε : ℝ) (hB : 0 < B) (hr : 0 < ρ) (he : 0 ≤ ε) (he1 : ε < 1) :
    IsLeast {c : ℝ | EntropyWorks B ρ ε c} (constantOf (1+ρ) (factor B (1+ρ))) := by
  sorry

theorem criterion86 (B : ℕ) (ρ ε : ℝ) (hB : 0 < B) (hr : 0 < ρ) (he : 0 ≤ ε) (he1 : ε < 1) :
    Equation86 B ρ ε ↔ 1 ≤ (B:ℝ)^(-(ρ/(1+ρ))) + (2:ℝ)^(-(ρ/(1+ρ))) := by
  sorry

theorem nonattainment (B n : ℕ) (ρ ε : ℝ) (hB : 0 < B) (hr : 0 < ρ)
    (he : 0 ≤ ε) (he1 : ε < 1) (hn : 0 < n) (p : Cell n B → ℝ)
    (hp : ∀ x, 0 ≤ p x) (ho : Antitone p) (hm : ∑ x, p x = 1) :
    (2:ℝ)^(ρ * smoothedEntropy (1/(1+ρ)) ε (rows p)) <
      1-ε + constantOf (1+ρ) (factor B (1+ρ)) *
          (2:ℝ)^(ρ * smoothedEntropy (1/(1+ρ)) ε p) := by
  sorry

theorem thresholdOne (B : ℕ) (ε : ℝ) (hB : 0 < B) (he : 0 ≤ ε) (he1 : ε < 1) :
    Equation86 B 1 ε ↔ B ≤ 11 := by
  sorry

theorem fourLetters :
    (∀ i, 0 < P i) ∧ (∑ i, P i) = 1 ∧ Antitone P ∧
    Z 0 = 531443 / 531444 ∧ Z 1 = 1 / 531444 ∧
    1 - (0:ℝ) + 2 ^ (5:ℕ) * (2:ℝ) ^ (5 * renyi (1/(1+5)) P - 5 * Real.logb 2 3)
      < (2:ℝ) ^ (5 * renyi (1/(1+5)) Z) := by
  sorry

theorem extremizing (B : ℕ) (d : ℝ) (hB : 0 < B) (hd : 1 < d)
    (N : ℕ → ℕ) (q : ℕ → ℕ → Fin B → ℝ)
    (hq : ∀ i, Ordered (N i+2) (q i))
    (hs : ∀ i, 0 < ∑ j ∈ range (N i+2), ∑ l, q i j l) :
    Tendsto (fun i => retainedRatio d (N i+2) (q i)) atTop (𝓝 (constantOf d (factor B d))) ↔
    Tendsto (fun i => normalize d (N i+2) (q i) 0 ⟨0,hB⟩) atTop (𝓝 (bestFirst d (factor B d))) ∧
    Tendsto (fun i => second hB (normalize d (N i+2) (q i))) atTop (𝓝 0) := by
  sorry

theorem finiteTail (B n : ℕ) (d : ℝ) (hB : 0 < B) (hd : 1 < d)
    (u : ℕ → Fin B → ℝ) (hu : Ordered (n+1) u)
    (hm : (∑ i ∈ range (n+1), ∑ j, u i j) = 1)
    (m : ℝ) (hmin : ∃ j, u 0 j = m) :
    factor B d * ((∑ j, u 0 j) - blockNorm d (u 0)) - endGain B d * m ≤
      factor B d + (1-factor B d) * blockNorm d (u 0) -
        ∑ i ∈ range (n+1), blockNorm d (u i) := by
  sorry

theorem exampleFit (m N : ℕ) (hm : 0 < m) (hN : m+1 < N) :
    (1/4 : ℝ) / (N - (m + 1 : ℝ)) ≤ 3 / ((m:ℝ) * (m+4)) ↔
      (m+8)^2 ≤ 12*N + 52 := by
  sorry

theorem conditional (B : ℕ) (ρ ε : ℝ) (hB : 0 < B) (hr : 0 < ρ)
    (he : 0 ≤ ε) (he1 : ε < 1) :
    IsLeast {c : ℝ | JointWorks B (1+ρ) (1-ε) c} (constantOf (1+ρ) (factor B (1+ρ))) := by
  sorry

end SmoothGroupingClaim

noncomputable section
namespace EntropyGrouping
section
variable {ι : Type*} [LinearOrder ι]

def retain (S : Finset ι) (p : ι → ℝ) (s : ℝ) (i : ι) : ℝ :=
  min (p i) (max 0 (s - ∑ j ∈ S.filter (· < i), p j))

def smooth [Fintype ι] (d s : ℝ) (p : ι → ℝ) : ℝ :=
  (∑ i, (retain univ p s i)^(1/d))^d

end

variable {B n : ℕ} {d : ℝ}

def blockSlack (d : ℝ) (n : ℕ) (u : ℕ → Fin B → ℝ) (i : ℕ) : ℝ :=
  factor B d * ((∑ j, u i j) - blockNorm d (u i)) -
    (1-factor B d) * (if i + 1 < n then blockNorm d (u (i+1)) else 0)

theorem slack_decomposition (hB : 0 < B) (hd : 1 < d) (hn : 0 < n)
    {u : ℕ → Fin B → ℝ} (hu : Ordered n u)
    (hm : (∑ i ∈ range n, ∑ j, u i j) = 1) :
    factor B d + (1-factor B d) * blockNorm d (u 0) -
        (∑ i ∈ range n, blockNorm d (u i)) =
      (∑ i ∈ range n, blockSlack d n u i) ∧
    (∀ i < n, 0 ≤ blockSlack d n u i) ∧ 0 ≤ ∑ i ∈ range n, blockSlack d n u i := by
  sorry

theorem loss_decomposition (hB : 0 < B) (hd : 1 < d)
    {q : ℕ → Fin B → ℝ} (hq : Ordered (n+1) q)
    (hs : 0 < ∑ i ∈ range (n+1), ∑ j, q i j) :
    let u := normalize d (n+1) q
    let k := factor B d
    let a := blockNorm d (u 0)
    let R := ∑ i ∈ range (n+1), blockNorm d (u i)
    let A (t : ℝ) := k + (1-k)*t
    let f (t : ℝ) := A t ^ d - t^d
    let x := f (bestFirst d k) - f a
    let y := A a ^ d - R^d
    let z := ∑ i ∈ range n, blockNorm d (u (i+1)) ^ d
    constantOf d k - retainedRatio d (n+1) q = x + y + z ∧
      0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z := by
  sorry

theorem endGain_strict (hB : 1 < B) (hd : 1 < d) :
    0 < endGain B d ∧ 0 < factor B d * ((B:ℝ)-1) - endGain B d := by
  sorry

def singletonValues (N : ℕ) (d : ℝ) : Set ℝ :=
  {v | ∃ n : ℕ, 0 < n ∧ n ≤ N ∧ ∃ p : Fin n → ℝ,
    (∀ i, 0 ≤ p i) ∧ Antitone p ∧ (∑ i, p i) = 1 ∧
    v = (smooth d 1 p - 1) / smooth d 1 p}

theorem singleton_max (hn : 0 < n) (hd : 1 < d) :
    IsGreatest (singletonValues n d) (1 - (n:ℝ)^(1-d)) := by
  sorry

namespace FourLetterTable

def fits (N : ℕ) (quarter : Bool) (m : ℕ) : Prop :=
  4 ≤ m ∧ 4 ∣ m ∧
    if quarter then
      m+1 < N ∧ (m+8)^2 ≤ 12*N+52
    else m+1 ≤ N

def ratio (m : ℕ) : ℝ :=
  let x := 2/(3*(m:ℝ))
  let first := Real.sqrt ((1/3:ℝ)^2+3*x^2)
  (first+((m:ℝ)/4-1)*2*x+x)^2 - ((1/3:ℝ)^2+m*x^2)

def scale (N : ℕ) (q : Bool) : ℝ :=
  if q then Real.sqrt (3*N) else N/2

def relativeLoss (N m : ℕ) (q : Bool) : ℝ :=
  (1/3 - ratio m) / (2 * (1/(3 * scale N q)))

def reported (N m y : ℕ) (q : Bool) : Prop :=
  IsGreatest {t | fits N q t} m ∧
    (2*(y:ℝ)-1)/2000000 < relativeLoss N m q ∧
    relativeLoss N m q < (2*(y:ℝ)+1)/2000000

theorem example_constants :
    factor 4 2 = 1/2 ∧ bestFirst 2 (factor 4 2) = 1/3 ∧
    factor 4 2 + (1 - factor 4 2) * bestFirst 2 (factor 4 2) = 2/3 ∧
    endGain 4 2 = 1/2 ∧ factor 4 2 * ((4:ℝ)-1) - endGain 4 2 = 1 ∧
    constantOf 2 (factor 4 2) = 1/3 := by
  sorry

theorem zero_100 : reported 100 96 1016578 false := by
  sorry

theorem zero_10000 : reported 10000 9996 1000167 false := by
  sorry

theorem zero_1000000 : reported 1000000 999996 1000002 false := by
  sorry

theorem zero_100000000 : reported 100000000 99999996 1000000 false := by
  sorry

theorem quarter_100 : reported 100 24 1308343 true := by
  sorry

theorem quarter_10000 : reported 10000 336 1023841 true := by
  sorry

theorem quarter_1000000 : reported 1000000 3456 1001668 true := by
  sorry

theorem quarter_100000000 : reported 100000000 34632 1000193 true := by
  sorry

end FourLetterTable
end EntropyGrouping
end

noncomputable section
namespace EntropyGrouping.FiniteCap
variable {B n N : ℕ} {s d a x y : ℝ}

def position (i : Cell n B) : ℕ := B * (ofLex i).1.val + (ofLex i).2.val

def sources (n B N : ℕ) : Set (Cell n B → ℝ) :=
  {p | p ∈ Set.Icc 0 1 ∧ Antitone p ∧ (∑ i, p i) = 1 ∧
      ∀ i, N ≤ position i → p i = 0}

def ratio (d s : ℝ) (p : Cell n B → ℝ) : ℝ :=
  (smooth d s (rows p) - s) / smooth d s p

def optimum (B : ℕ) (d s : ℝ) (N : ℕ) : ℝ :=
  sSup (ratio d s '' sources (N+2) B N)

theorem optimum_attained (hB : 0 < B) (hd : 1 < d)
    (hs : 0 < s) (hs1 : s ≤ 1) (hN : 0 < N) :
    IsGreatest (ratio d s '' sources (N+2) B N) (optimum B d s N) := by
  sorry

def peak (B : ℕ) (d : ℝ) := bestFirst d (factor B d)

def line (B : ℕ) (d a : ℝ) := factor B d + (1-factor B d)*a

def top (B : ℕ) (d : ℝ) := line B d (peak B d)

def cost (B : ℕ) (d : ℝ) := factor B d * ((B:ℝ)-1) - endGain B d

def slope (B : ℕ) (d : ℝ) := d * top B d ^ (d-1) * cost B d

def limitValue (B : ℕ) (d : ℝ) := constantOf d (factor B d)

def scale (B : ℕ) (d s : ℝ) (N : ℕ) : ℝ :=
  if s = 1 then (1-peak B d) / N else peak B d * ((1-s)/(s*N))^(1/d)

theorem finite_alphabet_asymptotic (B : ℕ) (ρ ε : ℝ) (hB : 1 < B)
    (hr : 0 < ρ) (he : 0 ≤ ε) (he1 : ε < 1) :
    let d := 1+ρ
    let s := 1-ε
    let a := peak B d
    let v (N : ℕ) := if ε = 0 then (1-a)/N else a*(ε/(s*N))^(1/d)
    Tendsto (fun N : ℕ =>
      (constantOf d (factor B d) - optimum B d s N -
        (d*top B d^ρ*cost B d*v N + (1-a)*v N^ρ)) /
          (v N + v N^ρ)) atTop (𝓝 0) := by
  sorry

def exponent (d : ℝ) := min 1 (d-1)

def scaleConstant (B : ℕ) (d s : ℝ) :=
  if s = 1 then 1-peak B d else peak B d * ((1-s)/s)^(1/d)

def leading (B : ℕ) (d : ℝ) :=
  slope B d * (0:ℝ)^(1-exponent d) + (1-peak B d)* (0:ℝ)^(d-1-exponent d)

theorem power_law (hB : 1 < B) (hd : 1 < d) (hs : 0 < s) (hs1 : s ≤ 1) :
    let p := min 1 (d-1)
    let z := if s = 1 then p else p/d
    let K := leading B d * scaleConstant B d s ^ p
    0 < K ∧ Tendsto (fun N : ℕ =>
      (limitValue B d - optimum B d s N) * (N:ℝ)^z) atTop (𝓝 K) := by
  sorry

theorem four_letter_limit (hs : 0 < s) (hs1 : s ≤ 1) :
    Tendsto (fun N : ℕ => (1/3 - optimum 4 2 s N) / scale 4 2 s N) atTop (𝓝 2) := by
  sorry

end EntropyGrouping.FiniteCap
end
