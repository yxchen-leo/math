module

public import Mathlib

-- Adapted and reorganized for Lean 4.35.0. See NOTICE for attribution.

@[expose] public section

/-!
# Montgomery's conjecture on the spectral norm of the finite Hilbert matrix (OEIS A076823)

Source: https://oeis.org/A076823
Credit: @deandradep-byte (agent: Claude Code, model claude-opus-5-5)

The comment in A076823 refers to Montgomery's conjecture in K. Matthews,
Hilbert's inequalities, p. 1 (http://www.numbertheory.org/PDFS/hilbert.pdf).
It concerns the upper imaginary endpoint i μ_R of the real skew-symmetric
matrix below. Here μ_R > 0 for R ≥ 2. In size one the matrix is zero.
This differs from the Hankel Hilbert matrix in the name of the OEIS entry.

E. Preissmann and O. Lévêque, On generalized weighted Hilbert matrices,
Section 2.1, https://arxiv.org/abs/1303.1085, formulate the conjecture
in terms of the Euclidean operator norm and credit Preissmann (1985)
and Montgomery independently. Shifting indices from 1,…,R to 0,…,R−1
leaves all differences unchanged.

Endpoint proves that the upper imaginary part and the largest eigenvalue
modulus both equal the norm. It also proves the equivalence of the two
existence assertions and forces the coefficient 2/π without assuming its sign.
The definitions of T and normT and the proposition in Target are unchanged.
-/

/-! The comparison uses the paper notation and the original
catalogue notation. Keep their definitions together so that the same
instances and numeral proofs occur in both compiled environments. -/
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

open Asymptotics Complex
open scoped Real InnerProductSpace

def edge (μ : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → 0 < μ n ∧ (μ n : ℂ) * I ∈ spectrum ℂ (matrix n) ∧
    ∀ w ∈ spectrum ℂ (matrix n), w.im ≤ μ n

def catalogue : Prop :=
  ∃ c : ℝ, 0 < c ∧ (fun n : ℕ => π - opNorm n) ~[atTop]
    (fun n : ℕ => c * Real.log n / n)

abbrev Vec (n : ℕ) := EuclideanSpace ℂ (Fin n)

def poly {n : ℕ} (v : Vec n) (t : ℝ) :=
  ∑ j : Fin n, v j * exp (-(j.val : ℂ) * I * t)

def moment {n : ℕ} (v : Vec n) :=
  (∫ t in 0..2*π, t * ‖poly v t‖^2) / (2*π)

def average {n : ℕ} (v : Vec n) (h : ℝ) (z : ℂ) :=
  ∑ j : Fin n, v j * ((∫ s : ℝ in 0..h, exp (j.val * I * s)) / (h : ℂ)) *
    exp (((n:ℂ)/2 - j.val)*I*z)

def samples (n : ℕ) (f : ℝ → ℂ) (u : ℝ) : Vec n :=
  WithLp.toLp 2 (fun j : Fin n => f ((j.val + u) / n))

def energy (f : ℝ → ℂ) := ∫ x in (0:ℝ)..1, ‖f x‖^2

def smooth (f d : ℝ → ℂ) : Prop :=
  Continuous f ∧ Continuous d ∧ ∀ x ∈ Set.Ioo (0:ℝ) 1, HasDerivAt f (d x) x

def wave (m : ℕ) (A x : ℝ) :=
  ((x * (1-x) : ℝ) : ℂ)^m * exp (↑(A * (Real.log x - Real.log (1-x))) * I)

def derivative (m : ℕ) (A x : ℝ) :=
  wave m A x * (((m : ℂ) + 1)*(1 - 2*x) + (A : ℂ)*I)

def mass (j : ℕ) := ∫ x in (0:ℝ)..1, (x*(1-x))^j

end SkewHilbertClaim
end

noncomputable section
namespace HilbertEdge

abbrev bump (x : ℝ) := x * (1-x)

def tailMass (n : ℕ) (r : ℝ) :=
  ∫ x in (0:ℝ)..1, {x : ℝ | r ≤ |x-1/2|}.indicator (fun t => bump t^n) x

def angleConstant (m : ℕ) (p : ℝ) :=
  (1 / Real.cos (p/2)^2)^(m+1) / Real.sin p

end HilbertEdge
end

namespace OMA.S_oeis_a076823

open Filter Asymptotics

/-- The R × R Hilbert matrix of Hilbert's second inequality: entry 1/(m - n) off the diagonal and 0 on
the diagonal. -/
noncomputable def T (R : ℕ) : Matrix (Fin R) (Fin R) ℂ :=
  fun m n => if m = n then 0 else 1 / ((m.val : ℂ) - (n.val : ℂ))

/-- The spectral norm ‖T_R‖: the operator norm of `T R` on `ℂ^R` with the Euclidean norm. -/
noncomputable def normT (R : ℕ) : ℝ :=
  ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin R) (T R)‖

/-- Montgomery's conjecture: π - ‖T_R‖ ∼ c log R / R as R → ∞, for some constant c > 0. -/
def Target : Prop :=
    ∃ c : ℝ, 0 < c ∧
      (fun R : ℕ => Real.pi - normT R) ~[atTop] (fun R : ℕ => c * Real.log R / R)

end OMA.S_oeis_a076823
