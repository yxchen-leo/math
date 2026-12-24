module

public import Mathlib

/-!
# Challenge for the paper
Independent statements for comparison. Each placeholder marks a proof obligation.
Definitions adapted from Left to Solve and the accompanying development. See NOTICE.
-/

@[expose] public section
noncomputable section

namespace SkewHilbertClaim
open Filter
open scoped Topology

/-- Zero diagonal, with row minus column in the denominator off the diagonal. -/
def matrix (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  fun j k => if j = k then 0 else 1 / ((j.val : ℂ) - (k.val : ℂ))

/-- Euclidean operator norm on the complex coordinate space. -/
def opNorm (n : ℕ) : ℝ :=
  ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n) (matrix n)‖

/-- Theorem 1.1. The sharp constant in the scaled norm deficit, with natural logarithm. -/
theorem norm_limit :
    Tendsto (fun n : ℕ => (n : ℝ) * (Real.pi - opNorm n) / Real.log n)
      atTop (𝓝 (2 / Real.pi)) := by
  sorry

/-- Theorem 1.1, spectral formulation. The upper imaginary endpoint is attained
and no spectral value has greater imaginary part, including when n is one. -/
theorem spectral_edge (n : ℕ) (hn : 0 < n) :
    (opNorm n : ℂ) * Complex.I ∈ spectrum ℂ (matrix n) ∧
      ∀ w ∈ spectrum ℂ (matrix n), w.im ≤ opNorm n := by
  sorry

/-- Theorem 1.1 for the largest imaginary part of the eigenvalues in each positive size. -/
theorem eigenvalue_limit (μ : ℕ → ℝ)
    (h : ∀ n : ℕ, 0 < n → IsGreatest (Complex.im '' spectrum ℂ (matrix n)) (μ n)) :
    Tendsto (fun n : ℕ => (n : ℝ) * (Real.pi - μ n) / Real.log n)
      atTop (𝓝 (2 / Real.pi)) := by
  sorry

open Asymptotics Complex
open scoped Real InnerProductSpace

def edge (μ : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → 0 < μ n ∧ (μ n : ℂ) * I ∈ spectrum ℂ (matrix n) ∧
    ∀ w ∈ spectrum ℂ (matrix n), w.im ≤ μ n

def catalogue : Prop :=
  ∃ c : ℝ, 0 < c ∧ (fun n : ℕ => π - opNorm n) ~[atTop]
    (fun n : ℕ => c * Real.log n / n)

theorem catalogue_solution : catalogue := by
  sorry

theorem size_one : opNorm 1 = 0 := by
  sorry

theorem positive_endpoint : edge opNorm := by
  sorry

theorem imaginary (n : ℕ) (z : ℂ) (hz : z ∈ spectrum ℂ (matrix n)) : z.re = 0 := by
  sorry

theorem largest_modulus (n : ℕ) (hn : 0 < n) :
    IsGreatest ((fun z : ℂ => ‖z‖) '' spectrum ℂ (matrix n)) (opNorm n) := by
  sorry

theorem endpoint_eq (μ : ℕ → ℝ) (h : edge μ) (n : ℕ) (hn : 2 ≤ n) :
    μ n = opNorm n := by
  sorry

theorem source_iff (μ : ℕ → ℝ) (h : edge μ) :
    catalogue ↔ ∃ c : ℝ, (fun n : ℕ => π - μ n) ~[atTop]
      (fun n : ℕ => c * Real.log n / n) := by
  sorry

theorem unique_constant (μ : ℕ → ℝ) (h : edge μ) (c : ℝ) :
    ((fun n : ℕ => π - μ n) ~[atTop] (fun n : ℕ => c * Real.log n / n)) ↔ c = 2 / π := by
  sorry

abbrev Vec (n : ℕ) := EuclideanSpace ℂ (Fin n)

def poly {n : ℕ} (v : Vec n) (t : ℝ) :=
  ∑ j : Fin n, v j * exp (-(j.val : ℂ) * I * t)

def moment {n : ℕ} (v : Vec n) :=
  (∫ t in 0..2*π, t * ‖poly v t‖^2) / (2*π)

theorem minimum (n : ℕ) (hn : 0 < n) :
    IsLeast (moment '' {v : Vec n | ‖v‖ = 1}) (π - opNorm n) := by
  sorry

theorem parseval (n : ℕ) (v : Vec n) :
    (∫ t in 0..2*π, ‖poly v t‖^2) = 2 * π * ‖v‖^2 := by
  sorry

theorem entry (n : ℕ) (j k : Fin n) :
    (∫ t : ℝ in 0..2 * π, ((π : ℂ) - t) * exp (((j.val : ℂ) - k.val) * I * t)) =
      (2 * π : ℂ) * (I * matrix n j k) := by
  sorry

theorem quadratic (n : ℕ) (v : Vec n) :
    (↑(∫ t : ℝ in 0..2*π, (π - t) * ‖poly v t‖^2) : ℂ) =
      (2 * π : ℂ) * ⟪v, I • (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n) (matrix n) v)⟫_ℂ := by
  sorry

theorem first_moment (n : ℕ) (v : Vec n) :
    ((∫ t in 0..2*π, (π - t) * ‖poly v t‖^2) / (2*π)) = π * ‖v‖^2 - moment v := by
  sorry

def average {n : ℕ} (v : Vec n) (h : ℝ) (z : ℂ) :=
  ∑ j : Fin n, v j * ((∫ s : ℝ in 0..h, exp (j.val * I * s)) / (h : ℂ)) *
    exp (((n:ℂ)/2 - j.val)*I*z)

theorem smoothing {n : ℕ} {v : Vec n} (hv : ‖v‖ = 1) {h : ℝ} (hh : 0 < h) (t : ℝ) :
    ‖poly v t‖ ≤ ‖average v h t‖ + √(n:ℝ) * (n*h) := by
  sorry

theorem backward {n : ℕ} {v : Vec n} {h t T : ℝ} (hh : 0 < h)
    (ha : -π ≤ t-h) (hb : t ≤ 0)
    (hl : (∫ t in 0..2*π, t * ‖poly v t‖^2) ≤ T * (2 * π)) :
    ‖average v h t‖ ≤ √(2*T/h) := by
  sorry

theorem rectangle {n : ℕ} (hn : 0 < n) {v : Vec n} (hv : ‖v‖ = 1) {h T : ℝ}
    (hh : 0 < h) (hs : h ≤ π / 2) (hl : moment v ≤ T)
    {a g K b : ℝ} (ha : 0 < a) (hg : 0 < g) (hk : 0 < K)
    (hcorner : a * π ≤ g * K^2) (hb : 0 ≤ b) (ht : b * Real.cosh K ≤ π / 2)
    (hside : (1 + 2 * T / h) * Real.exp (a * π * Real.log n) ≤ √(n : ℝ))
    {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ π) :
    ‖average v h ↑(b * (1 + Real.cos x))‖ ≤ √(n : ℝ) *
      Real.exp ((n : ℝ) * b / 2 * Real.sin x - a * x * Real.log n +
        g * Real.log n * (π^2 - x^2)) := by
  sorry

theorem evacuation {c : ℝ} (hc : 0 < c) (hc' : c < 2 / π) :
    ∃ g : ℝ, 0 < g ∧ ∀ᶠ n : ℕ in atTop, ∀ v : Vec n, ‖v‖ = 1 →
      moment v ≤ c * (Real.log n / n) →
      ∀ t : ℝ, 0 ≤ t → t ≤ c * (Real.log n / n) →
        ‖poly v t‖ ≤ 2 * (n : ℝ) ^ ((1:ℝ) / 2 - g) := by
  sorry

def samples (n : ℕ) (f : ℝ → ℂ) (u : ℝ) : Vec n :=
  WithLp.toLp 2 (fun j : Fin n => f ((j.val + u) / n))

def energy (f : ℝ → ℂ) := ∫ x in (0:ℝ)..1, ‖f x‖^2

def smooth (f d : ℝ → ℂ) : Prop :=
  Continuous f ∧ Continuous d ∧ ∀ x ∈ Set.Ioo (0:ℝ) 1, HasDerivAt f (d x) x

theorem increment_bound (n : ℕ) (hn : 0 < (n : ℝ)) {f d : ℝ → ℂ} (hf : smooth f d)
    (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    ‖samples n f u - samples n f 0‖^2 ≤ energy d / n := by
  sorry

theorem sample_energy (n : ℕ) (hn : 0 < (n : ℝ)) {f : ℝ → ℂ} (hf : Continuous f) :
    (∫ u in (0:ℝ)..1, ‖samples n f u‖^2) = n * energy f := by
  sorry

theorem factor_bound {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ π) :
    2 / π ≤ ‖∫ u in (0:ℝ)..1, exp (I*t*u)‖ := by
  sorry

theorem sampling_identity (n : ℕ) (hn : 0 < (n : ℝ)) {f : ℝ → ℂ}
    (hf : Continuous f) (t : ℝ) :
    (∫ u in (0:ℝ)..1, exp (I*t*u)) * poly (samples n f 0) (-t) +
      (∫ u in (0:ℝ)..1, exp (I*t*u) * poly (samples n f u - samples n f 0) (-t)) =
      (n:ℂ) * ∫ x : ℝ in (0:ℝ)..1, f x * exp (I*↑((n:ℝ)*t)*x) := by
  sorry

theorem sampling_lemma (n : ℕ) (hn : 0 < (n : ℝ)) {f d : ℝ → ℂ} (hf : smooth f d)
    (hz : f 0 = 0) (ho : f 1 = 0) {B : ℝ}
    (hB : ∀ k : ℝ, 0 ≤ k → ‖∫ x in (0:ℝ)..1, f x * exp (I*k*x)‖ ≤ B/(1+k)) :
    let v := samples n f 0
    let D := √(energy d)
    let s := D / (√(n : ℝ) * ‖v‖)
    |‖v‖ / √(n : ℝ) - √(energy f)| ≤ D / n ∧
    (∫ t in 0..π, ‖poly v (-t)‖^2) ≤ 8 * (n * B^2 + 2 * π * (D^2 / n)) ∧
    (v ≠ 0 → moment v ≤ (s + s^2) * ‖v‖^2 + (∫ t in 0..π, ‖poly v (-t)‖^2)) := by
  sorry

def wave (m : ℕ) (A x : ℝ) :=
  ((x * (1-x) : ℝ) : ℂ)^m * exp (↑(A * (Real.log x - Real.log (1-x))) * I)

def derivative (m : ℕ) (A x : ℝ) :=
  wave m A x * (((m : ℂ) + 1)*(1 - 2*x) + (A : ℂ)*I)

def mass (j : ℕ) := ∫ x in (0:ℝ)..1, (x*(1-x))^j

theorem phase_regular (m : ℕ) (hm : 0 < m) (A : ℝ) :
    smooth (wave (m+1) A) (derivative m A) := by
  sorry

theorem phase_mass (m : ℕ) (A : ℝ) :
    energy (wave m A) = mass (2*m) := by
  sorry

theorem phase_norm (m : ℕ) (hm : 0 < m) {A : ℝ} (ha : 0 ≤ A) :
    √(energy (derivative m A)) ≤ ((m:ℝ)+1+A) * √(mass (2*m)) := by
  sorry

theorem moment_recursion (j : ℕ) :
    (j+1:ℝ) * mass j = (4*((j:ℝ)+1)+2) * mass (j+1) := by
  sorry

theorem mass_limit :
    Tendsto (fun m : ℕ => √(mass (2*m) / mass (2*(m+1)))) atTop (𝓝 4) := by
  sorry

theorem fourier_decay (m : ℕ) {p : ℝ} (h0 : 0 < p) (hp : p < π) :
    ∃ C : ℝ, 0 < C ∧ ∀ A k : ℝ, 0 ≤ k →
      ‖∫ x in (0:ℝ)..1, wave (m+1) A x * exp (I*k*x)‖ ≤ C*Real.exp (-(A*p))/(1+k) := by
  sorry

/-- Rayleigh's principle applied after multiplication by i. -/
theorem part1 : ∀ (R : ℕ) (M : ℝ), 0 ≤ M →
    (opNorm R ≤ M ↔ ∀ x : EuclideanSpace ℂ (Fin R),
      |(⟪x, Complex.I • (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin R) (matrix R) x)⟫_ℂ).re| ≤ M * ‖x‖^2) := by
  sorry

/-- The centered sawtooth quadratic form. -/
theorem part2 : ∀ (R : ℕ) (x : EuclideanSpace ℂ (Fin R)),
    (⟪x, Complex.I • (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin R) (matrix R) x)⟫_ℂ).re =
    ((∫ t : ℝ in 0..2 * Real.pi, (Real.pi - t) *
      ‖∑ j : Fin R, x j * Complex.exp (-(j.val : ℂ) * Complex.I * t)‖^2) / (2 * Real.pi)) := by
  sorry

/-- Uniform estimate on both edges by reflection. -/
theorem part3 : ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℕ in atTop,
    ∀ x : EuclideanSpace ℂ (Fin R),
    |((∫ t : ℝ in 0..2 * Real.pi, (Real.pi - t) *
      ‖∑ j : Fin R, x j * Complex.exp (-(j.val : ℂ) * Complex.I * t)‖^2) / (2 * Real.pi))| ≤
      (Real.pi - (1-ε) * (2 / Real.pi * Real.log (R : ℝ) / R)) * ‖x‖^2 := by
  sorry

/-- Trial polynomials concentrated at the lower end of the interval. -/
theorem part4 : ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℕ in atTop,
    ∃ x : EuclideanSpace ℂ (Fin R), ‖x‖ = 1 ∧
    Real.pi - (1+ε) * (2 / Real.pi * Real.log (R : ℝ) / R) ≤
    ((∫ t : ℝ in 0..2 * Real.pi, (Real.pi - t) *
      ‖∑ j : Fin R, x j * Complex.exp (-(j.val : ℂ) * Complex.I * t)‖^2) / (2 * Real.pi)) := by
  sorry

end SkewHilbertClaim

namespace OMA.S_oeis_a076823
def T (R : ℕ) : Matrix (Fin R) (Fin R) ℂ :=
  fun m n => if m = n then 0 else 1 / ((m.val : ℂ) - (n.val : ℂ))

def normT (R : ℕ) : ℝ :=
  ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin R) (T R)‖
end OMA.S_oeis_a076823

namespace HilbertEdge
open Filter Complex
open scoped Topology Real

abbrev bump (x : ℝ) := x * (1-x)
def osc (A x : ℝ) := exp (↑(A * (Real.log x - Real.log (1-x))) * I)
def wave (m : ℕ) (A x : ℝ) := (bump x:ℂ)^m * osc A x
def mass (n : ℕ) : ℝ := ∫ x in (0:ℝ)..1, bump x ^ n
def tailMass (n : ℕ) (r : ℝ) :=
  ∫ x in (0:ℝ)..1, {x : ℝ | r ≤ |x-1/2|}.indicator (fun t => bump t^n) x

theorem phase_speed (A : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt (fun t => A * (Real.log t - Real.log (1-t))) (A / bump x) x := by
  sorry

theorem speed_min {A x : ℝ} (ha : 0 < A) (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    4*A ≤ A / bump x ∧ (A / bump x = 4*A ↔ x = 1/2) := by
  sorry

theorem center_variance (n : ℕ) :
    (∫ x in (0:ℝ)..1, (x-1/2)^2 * bump x^n) = mass n / (4*(2*(n:ℝ)+3)) := by
  sorry

theorem mass_away (n : ℕ) {r : ℝ} (hr : 0 < r) :
    0 ≤ tailMass n r / mass n ∧
    tailMass n r / mass n ≤ 1 / ((4*(2*(n:ℝ)+3))*r^2) := by
  sorry

theorem concentration {r : ℝ} (hr : 0 < r) :
    Tendsto (fun m : ℕ => tailMass (2*m) r / mass (2*m)) atTop (𝓝 0) := by
  sorry

def angleConstant (m : ℕ) (p : ℝ) :=
  (1 / Real.cos (p/2)^2)^(m+1) / Real.sin p

theorem contour_constant (m : ℕ) {p : ℝ} (h0 : 0 < p) (hp : p < π)
    (A k : ℝ) (hk : 0 ≤ k) :
    ‖∫ x in (0:ℝ)..1, wave (m+1) A x * exp (I*k*x)‖ ≤
      angleConstant (m+1) p * Real.exp (-(A*p))/(1+k) := by
  sorry

theorem constant_limit (m : ℕ) :
    Tendsto (angleConstant m) (𝓝[<] π) atTop := by
  sorry

theorem fixed_angle_iff {a C : ℝ} (hc : 0 < C) :
    (∃ p : ℝ, 0 < p ∧ p < π ∧
      Tendsto (fun R : ℕ => (R:ℝ) * (C * Real.exp (-(a*Real.log R*p)))^2)
        atTop (𝓝 0)) ↔ 1/(2*π) < a := by
  sorry

namespace FiniteSigns
open OMA.S_oeis_a076823

def sectionH (D L n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => if i.val = j.val then D else -(I*L / ((i.val:ℂ)-j.val))

def common (k w : ℕ) : ℕ :=
  (List.range k).foldl (fun d i => Nat.lcm d (i+1)) (10^10 / Nat.gcd w (10^10))

def diagNum (k w : ℕ) := (w * common k w) / (10^10)

def minor (k w j : ℕ) :=
  (sectionH (diagNum k w) (common k w) j).det

def brackets (k w : ℕ) :=
  (∀ j : ℕ, 0 < j → j ≤ k →
      0 < (minor k w j).re ∧ (minor k w j).im = 0) ∧
  (minor k w (k+1)).re < 0 ∧ (minor k w (k+1)).im = 0 ∧
  (∀ j : ℕ, 0 < j → j ≤ k+1 →
      0 < (minor k (w+1) j).re ∧ (minor k (w+1) j).im = 0)

theorem all_minors :
    brackets 7 23542933667 ∧ brackets 31 28958381750 ∧
    brackets 63 30080543908 ∧ brackets 127 30697950660 := by
  sorry

def row (n : ℕ) (t g : ℝ) :=
  t < normT n ∧ normT n < t + 1/10^10 ∧
  g < n * (π - normT n) / Real.log n ∧
  n * (π - normT n) / Real.log n < g + 1/10^6

theorem all_rows :
    row 8 2.3542933667 3.028887 ∧
    row 32 2.8958381750 2.269112 ∧
    row 64 3.0080543908 2.054986 ∧
    row 128 3.0697950660 1.894071 := by
  sorry

end FiniteSigns
end HilbertEdge
end
