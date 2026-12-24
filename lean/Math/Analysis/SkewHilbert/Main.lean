module

-- Math collection. Rebased project imports. Qualified OMA.solution as OMA.S_oeis_a076823.solution to avoid collisions between catalogue problems. See notices/sources.json.

public import Math.Analysis.SkewHilbert.Development
public import Math.Analysis.SkewHilbert.HilbertConcentration
public import Math.Analysis.SkewHilbert.HilbertAngle
public import Math.Analysis.SkewHilbert.SignResults
public import Math.Analysis.SkewHilbert.SignMinors

/-!
# Solution for the paper
Proofs of the advertised statements, with the independent interface restated below.
Definitions adapted from Left to Solve and the accompanying development. See NOTICE.
-/

@[expose] public section
noncomputable section

namespace SkewHilbertClaim
open Filter
open scoped Topology

/-- Theorem 1.1. The sharp constant in the scaled norm deficit, with natural logarithm. -/
theorem norm_limit :
    Tendsto (fun n : ℕ => (n : ℝ) * (Real.pi - opNorm n) / Real.log n)
      atTop (𝓝 (2 / Real.pi)) := by
  exact HilbertEdge.leading_constant

/-- Theorem 1.1, spectral formulation. The upper imaginary endpoint is attained
and no spectral value has greater imaginary part, including when n is one. -/
theorem spectral_edge (n : ℕ) (hn : 0 < n) :
    (opNorm n : ℂ) * Complex.I ∈ spectrum ℂ (matrix n) ∧
      ∀ w ∈ spectrum ℂ (matrix n), w.im ≤ opNorm n := by
  exact HilbertEdge.top_eigenvalue hn

/-- Theorem 1.1 for the largest imaginary part of the eigenvalues in each positive size. -/
theorem eigenvalue_limit (μ : ℕ → ℝ)
    (h : ∀ n : ℕ, 0 < n → IsGreatest (Complex.im '' spectrum ℂ (matrix n)) (μ n)) :
    Tendsto (fun n : ℕ => (n : ℝ) * (Real.pi - μ n) / Real.log n)
      atTop (𝓝 (2 / Real.pi)) := by
  exact HilbertEdge.eigenvalue_limit μ h

open Asymptotics Complex
open scoped Real InnerProductSpace

theorem catalogue_solution : catalogue :=
  OMA.S_oeis_a076823.solution

theorem size_one : opNorm 1 = 0 :=
  HilbertEdge.size_one

theorem positive_endpoint : edge opNorm :=
  HilbertEdge.norm_edge

theorem imaginary (n : ℕ) (z : ℂ) (hz : z ∈ spectrum ℂ (matrix n)) : z.re = 0 :=
  HilbertEdge.imaginary hz

theorem largest_modulus (n : ℕ) (hn : 0 < n) :
    IsGreatest ((fun z : ℂ => ‖z‖) '' spectrum ℂ (matrix n)) (opNorm n) :=
  HilbertEdge.furthest hn

theorem endpoint_eq (μ : ℕ → ℝ) (h : edge μ) (n : ℕ) (hn : 2 ≤ n) :
    μ n = opNorm n :=
  HilbertEdge.edge_eq μ h hn

theorem source_iff (μ : ℕ → ℝ) (h : edge μ) :
    catalogue ↔ ∃ c : ℝ, (fun n : ℕ => π - μ n) ~[atTop]
      (fun n : ℕ => c * Real.log n / n) :=
  HilbertEdge.catalogue_iff μ h

theorem unique_constant (μ : ℕ → ℝ) (h : edge μ) (c : ℝ) :
    ((fun n : ℕ => π - μ n) ~[atTop] (fun n : ℕ => c * Real.log n / n)) ↔ c = 2 / π :=
  HilbertEdge.sharp_iff μ h c

theorem minimum (n : ℕ) (hn : 0 < n) :
    IsLeast (moment '' {v : Vec n | ‖v‖ = 1}) (π - opNorm n) :=
  HilbertEdge.moment_min hn

theorem parseval (n : ℕ) (v : Vec n) :
    (∫ t in 0..2*π, ‖poly v t‖^2) = 2 * π * ‖v‖^2 :=
  HilbertEdge.parseval v

theorem entry (n : ℕ) (j k : Fin n) :
    (∫ t : ℝ in 0..2 * π, ((π : ℂ) - t) * exp (((j.val : ℂ) - k.val) * I * t)) =
      (2 * π : ℂ) * (I * matrix n j k) :=
  HilbertEdge.matrix_entry n j k

theorem quadratic (n : ℕ) (v : Vec n) :
    (↑(∫ t : ℝ in 0..2*π, (π - t) * ‖poly v t‖^2) : ℂ) =
      (2 * π : ℂ) * ⟪v, I • (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n) (matrix n) v)⟫_ℂ :=
  HilbertEdge.quadratic_integral n v

theorem first_moment (n : ℕ) (v : Vec n) :
    ((∫ t in 0..2*π, (π - t) * ‖poly v t‖^2) / (2*π)) = π * ‖v‖^2 - moment v :=
  HilbertEdge.gain_eq v

theorem smoothing {n : ℕ} {v : Vec n} (hv : ‖v‖ = 1) {h : ℝ} (hh : 0 < h) (t : ℝ) :
    ‖poly v t‖ ≤ ‖average v h t‖ + √(n:ℝ) * (n*h) :=
  HilbertEdge.whole_close hv hh t

theorem backward {n : ℕ} {v : Vec n} {h t T : ℝ} (hh : 0 < h)
    (ha : -π ≤ t-h) (hb : t ≤ 0)
    (hl : (∫ t in 0..2*π, t * ‖poly v t‖^2) ≤ T * (2 * π)) :
    ‖average v h t‖ ≤ √(2*T/h) :=
  HilbertEdge.sharp_left hh ha hb hl

theorem rectangle {n : ℕ} (hn : 0 < n) {v : Vec n} (hv : ‖v‖ = 1) {h T : ℝ}
    (hh : 0 < h) (hs : h ≤ π / 2) (hl : moment v ≤ T)
    {a g K b : ℝ} (ha : 0 < a) (hg : 0 < g) (hk : 0 < K)
    (hcorner : a * π ≤ g * K^2) (hb : 0 ≤ b) (ht : b * Real.cosh K ≤ π / 2)
    (hside : (1 + 2 * T / h) * Real.exp (a * π * Real.log n) ≤ √(n : ℝ))
    {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ π) :
    ‖average v h ↑(b * (1 + Real.cos x))‖ ≤ √(n : ℝ) *
      Real.exp ((n : ℝ) * b / 2 * Real.sin x - a * x * Real.log n +
        g * Real.log n * (π^2 - x^2)) :=
  HilbertEdge.rectangle hn hv hh hs hl ha hg hk hcorner hb ht hside hx hx'

theorem evacuation {c : ℝ} (hc : 0 < c) (hc' : c < 2 / π) :
    ∃ g : ℝ, 0 < g ∧ ∀ᶠ n : ℕ in atTop, ∀ v : Vec n, ‖v‖ = 1 →
      moment v ≤ c * (Real.log n / n) →
      ∀ t : ℝ, 0 ≤ t → t ≤ c * (Real.log n / n) →
        ‖poly v t‖ ≤ 2 * (n : ℝ) ^ ((1:ℝ) / 2 - g) :=
  HilbertEdge.evacuation hc hc'

theorem increment_bound (n : ℕ) (hn : 0 < (n : ℝ)) {f d : ℝ → ℂ} (hf : smooth f d)
    (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    ‖samples n f u - samples n f 0‖^2 ≤ energy d / n :=
  HilbertEdge.all_increments hn hf hu

theorem sample_energy (n : ℕ) (hn : 0 < (n : ℝ)) {f : ℝ → ℂ} (hf : Continuous f) :
    (∫ u in (0:ℝ)..1, ‖samples n f u‖^2) = n * energy f :=
  HilbertEdge.grid_energy hn hf

theorem factor_bound {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ π) :
    2 / π ≤ ‖∫ u in (0:ℝ)..1, exp (I*t*u)‖ :=
  HilbertEdge.factor_sharp ht ht'

theorem sampling_identity (n : ℕ) (hn : 0 < (n : ℝ)) {f : ℝ → ℂ}
    (hf : Continuous f) (t : ℝ) :
    (∫ u in (0:ℝ)..1, exp (I*t*u)) * poly (samples n f 0) (-t) +
      (∫ u in (0:ℝ)..1, exp (I*t*u) * poly (samples n f u - samples n f 0) (-t)) =
      (n:ℂ) * ∫ x : ℝ in (0:ℝ)..1, f x * exp (I*↑((n:ℝ)*t)*x) :=
  HilbertEdge.sampling hf hn t

theorem sampling_lemma (n : ℕ) (hn : 0 < (n : ℝ)) {f d : ℝ → ℂ} (hf : smooth f d)
    (hz : f 0 = 0) (ho : f 1 = 0) {B : ℝ}
    (hB : ∀ k : ℝ, 0 ≤ k → ‖∫ x in (0:ℝ)..1, f x * exp (I*k*x)‖ ≤ B/(1+k)) :
    let v := samples n f 0
    let D := √(energy d)
    let s := D / (√(n : ℝ) * ‖v‖)
    |‖v‖ / √(n : ℝ) - √(energy f)| ≤ D / n ∧
    (∫ t in 0..π, ‖poly v (-t)‖^2) ≤ 8 * (n * B^2 + 2 * π * (D^2 / n)) ∧
    (v ≠ 0 → moment v ≤ (s + s^2) * ‖v‖^2 + (∫ t in 0..π, ‖poly v (-t)‖^2)) :=
  HilbertEdge.sampling_lemma hn hf hz ho hB

theorem phase_regular (m : ℕ) (hm : 0 < m) (A : ℝ) :
    smooth (wave (m+1) A) (derivative m A) :=
  HilbertEdge.phase_c1 hm A

theorem phase_mass (m : ℕ) (A : ℝ) :
    energy (wave m A) = mass (2*m) :=
  HilbertEdge.phase_mass m A

theorem phase_norm (m : ℕ) (hm : 0 < m) {A : ℝ} (ha : 0 ≤ A) :
    √(energy (derivative m A)) ≤ ((m:ℝ)+1+A) * √(mass (2*m)) :=
  HilbertEdge.phase_norm hm ha

theorem moment_recursion (j : ℕ) :
    (j+1:ℝ) * mass j = (4*((j:ℝ)+1)+2) * mass (j+1) :=
  HilbertEdge.mass_step j

theorem mass_limit :
    Tendsto (fun m : ℕ => √(mass (2*m) / mass (2*(m+1)))) atTop (𝓝 4) :=
  HilbertEdge.mass_limit

theorem fourier_decay (m : ℕ) {p : ℝ} (h0 : 0 < p) (hp : p < π) :
    ∃ C : ℝ, 0 < C ∧ ∀ A k : ℝ, 0 ≤ k →
      ‖∫ x in (0:ℝ)..1, wave (m+1) A x * exp (I*k*x)‖ ≤ C*Real.exp (-(A*p))/(1+k) :=
  HilbertEdge.negFourier m h0 hp

/-- Rayleigh's principle applied after multiplication by i. -/
theorem part1 : ∀ (R : ℕ) (M : ℝ), 0 ≤ M →
    (opNorm R ≤ M ↔ ∀ x : EuclideanSpace ℂ (Fin R),
      |(⟪x, Complex.I • (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin R) (matrix R) x)⟫_ℂ).re| ≤ M * ‖x‖^2) :=
  HilbertEdge.step1

/-- The centered sawtooth quadratic form. -/
theorem part2 : ∀ (R : ℕ) (x : EuclideanSpace ℂ (Fin R)),
    (⟪x, Complex.I • (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin R) (matrix R) x)⟫_ℂ).re =
    ((∫ t : ℝ in 0..2 * Real.pi, (Real.pi - t) *
      ‖∑ j : Fin R, x j * Complex.exp (-(j.val : ℂ) * Complex.I * t)‖^2) / (2 * Real.pi)) :=
  HilbertEdge.step2

/-- Uniform estimate on both edges by reflection. -/
theorem part3 : ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℕ in atTop,
    ∀ x : EuclideanSpace ℂ (Fin R),
    |((∫ t : ℝ in 0..2 * Real.pi, (Real.pi - t) *
      ‖∑ j : Fin R, x j * Complex.exp (-(j.val : ℂ) * Complex.I * t)‖^2) / (2 * Real.pi))| ≤
      (Real.pi - (1-ε) * (2 / Real.pi * Real.log (R : ℝ) / R)) * ‖x‖^2 :=
  HilbertEdge.step3

/-- Trial polynomials concentrated at the lower end of the interval. -/
theorem part4 : ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℕ in atTop,
    ∃ x : EuclideanSpace ℂ (Fin R), ‖x‖ = 1 ∧
    Real.pi - (1+ε) * (2 / Real.pi * Real.log (R : ℝ) / R) ≤
    ((∫ t : ℝ in 0..2 * Real.pi, (Real.pi - t) *
      ‖∑ j : Fin R, x j * Complex.exp (-(j.val : ℂ) * Complex.I * t)‖^2) / (2 * Real.pi)) :=
  HilbertEdge.step4

end SkewHilbertClaim
end
