module

public import Mathlib

/-!
# Challenge for the paper

Independent statements for comparison. The placeholders specify proof obligations.
See NOTICE for the external statements and contributions.
-/

@[expose] public section
noncomputable section
namespace PlanarCosineSumsClaim

open Real Filter
open scoped Topology

def wave {N : ℕ} (a θ φ : Fin N → ℝ) (x : ℝ × ℝ) : ℝ :=
  ∑ i, a i * cos (cos (θ i) * x.1 + sin (θ i) * x.2 + φ i)

def values (N : ℕ) : Set ℝ :=
  {b | ∃ a θ φ : Fin N → ℝ, Function.Injective θ ∧
    (∀ i, θ i ∈ Set.Ico 0 π ∧ φ i ∈ Set.Ico 0 π) ∧
    (∑ i, a i^2) = 1 ∧ sInf (Set.range (wave a θ φ)) = b}

def hex (x : ℝ × ℝ) : ℝ :=
  (cos x.1 + cos (x.1/2 + √3*x.2/2) + cos (-x.1/2 + √3*x.2/2))/√3

def mean (f : ℝ × ℝ → ℝ) (T : ℝ) :=
  (∫ x in -T..T, ∫ y in -T..T, f (x,y)) / (2*T)^2

theorem optimum (N : ℕ) (hN : 3 ≤ N) : IsGreatest (values N) (-√3/2) := by
  sorry

theorem hexagon : IsLeast (Set.range hex) (-√3/2) := by
  sorry

theorem second_moment {N : ℕ} (a θ φ : Fin N → ℝ) (hi : Function.Injective θ)
    (ht : ∀ i, θ i ∈ Set.Ico 0 π) (ha : ∑ i, a i ^ 2 = 1)
    (b r : ℝ) (hr : 0 ≤ r) (h : ∀ z, 0 ≤ b + r * wave a θ φ z) :
    Tendsto (mean (fun z => b + r * wave a θ φ z)) atTop (𝓝 b) ∧
    Tendsto (mean (fun z => (b + r * wave a θ φ z)^2)) atTop (𝓝 (b^2+r^2/2)) ∧
    b^2+r^2/2 ≤ (5/3)*b^2 := by
  sorry

theorem no_minimum :
    ∃ a θ φ : Fin 3 → ℝ, Function.Injective θ ∧
    (∀ i, θ i ∈ Set.Ico 0 π ∧ φ i ∈ Set.Ico 0 π) ∧ (∑ i, a i^2) = 1 ∧
    sInf (Set.range (wave a θ φ)) = -√3 ∧ ¬∃ x, ∀ y, wave a θ φ x ≤ wave a θ φ y := by
  sorry

/-! ## Endpoints, actual comparison points and the single-circle corollary -/

theorem pointwise {N : ℕ} (a θ φ : Fin N → ℝ) (hi : Function.Injective θ)
    (ht : ∀ i, θ i ∈ Set.Ico 0 π) (ha : ∑ i, a i ^ 2 = 1) :
    ∃ z : ℝ × ℝ, wave a θ φ z ≤ -√3/2 := by
  sorry

theorem attainment {N : ℕ} (a θ φ : Fin N → ℝ) (hi : Function.Injective θ)
    (ht : ∀ i, θ i ∈ Set.Ico 0 π) (ha : ∑ i, a i ^ 2 = 1)
    (he : sInf (Set.range (wave a θ φ)) = -√3/2) :
    IsLeast (Set.range (wave a θ φ)) (-√3/2) := by
  sorry

theorem comparison (N : ℕ) (hN : 3 ≤ N) :
    (∃ a θ φ : Fin N → ℝ, Function.Injective θ ∧
      (∀ i, θ i ∈ Set.Ico 0 π ∧ φ i ∈ Set.Ico 0 π) ∧
      (∑ i, a i^2) = 1 ∧ wave a θ φ = hex) ∧
    IsLeast (Set.range hex) (-√3/2) ∧
    ∀ a θ φ : Fin N → ℝ, Function.Injective θ →
      (∀ i, θ i ∈ Set.Ico 0 π ∧ φ i ∈ Set.Ico 0 π) →
      (∑ i, a i^2) = 1 → ∃ z, ∀ w, wave a θ φ z ≤ hex w := by
  sorry

theorem max_of_minima (N : ℕ) (hN : 3 ≤ N) :
    IsGreatest {b : ℝ | ∃ a θ φ : Fin N → ℝ, Function.Injective θ ∧
      (∀ i, θ i ∈ Set.Ico 0 π ∧ φ i ∈ Set.Ico 0 π) ∧
      (∑ i, a i^2) = 1 ∧ IsLeast (Set.range (wave a θ φ)) b} (-√3/2) := by
  sorry

theorem max_guarantee (N : ℕ) (hN : 3 ≤ N) :
    IsGreatest {b : ℝ | ∃ a θ φ : Fin N → ℝ, Function.Injective θ ∧
      (∀ i, θ i ∈ Set.Ico 0 π ∧ φ i ∈ Set.Ico 0 π) ∧
      (∑ i, a i^2) = 1 ∧ ∀ z, b ≤ wave a θ φ z} (-√3/2) := by
  sorry

theorem fourier_share (N : ℕ) (hN : 3 ≤ N) :
    IsGreatest {t : ℝ | ∃ (a θ φ : Fin N → ℝ) (b r : ℝ), Function.Injective θ ∧
      (∀ i, θ i ∈ Set.Ico 0 π ∧ φ i ∈ Set.Ico 0 π) ∧ (∑ i, a i^2) = 1 ∧
      0 ≤ r ∧ b^2 + r^2/2 = 1 ∧ (∀ z, 0 ≤ b + r * wave a θ φ z) ∧
      (∑ i, ‖(↑(r * a i / 2) : ℂ) * Complex.exp (↑(φ i) * Complex.I)‖^2) = t} (1/5) := by
  sorry

end PlanarCosineSumsClaim
end
