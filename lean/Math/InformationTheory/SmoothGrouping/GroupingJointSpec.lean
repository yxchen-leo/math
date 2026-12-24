module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.InformationTheory.SmoothGrouping.GroupingSpec

@[expose] public section
/-! A global retained mass for an entire joint distribution. -/
open Finset
noncomputable section
namespace EntropyGrouping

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

end EntropyGrouping
end
