module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.LinearAlgebra.TraceTilting.Development

/-!
# Solution for the paper

Complete proofs of the statements compared with the separate challenge.
See NOTICE for the external statements and contributions.
-/

@[expose] public section
noncomputable section
namespace TraceTiltingClaim

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder NNReal
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

theorem log_gap {a b M : ℝ} (hb : 0 < b) (hba : b < a) (haM : a ≤ M) :
    (a - b)^2 / (24 * M^3) < 1 / Real.sqrt (a*b) - (Real.log a - Real.log b)/(a-b) := by
  exact TraceGap.log_gap hb hba haM

theorem inequality {A B C : Mat} (hA : A.PosSemidef) (hB : B.PosSemidef) (hC : C.PosSemidef)
    (hAB : A + B = 1) {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    ((C * A * C) ^ (1 + s) * B).trace ≤ ((C * B * C) ^ s * (C * A * C)).trace := by
  exact MO431996.mo431996 hA hB hC hAB hs hs'

theorem equality {A B C : Mat} (hA : A.PosSemidef) (hB : B.PosSemidef) (hC : C.PosSemidef)
    (hAB : A + B = 1) {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    ((C * A * C) ^ (1 + s) * B).trace = ((C * B * C) ^ s * (C * A * C)).trace ↔
      (C * A * C) * (C * B * C) = 0 := by
  exact MO431996.mo431996_equality hA hB hC hAB hs hs'

end TraceTiltingClaim
end

noncomputable section
namespace TraceTiltingClaim

open Matrix MeasureTheory Set
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder
open TraceStrong
variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ

/-- The one-commutator inequality. The equality criterion applies both to this
bound and to the sharp comparison obtained by discarding the commutator. -/
theorem commutator_bound {A B C : Mat} (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hc : C.PosSemidef) (hab : A + B = 1) {s M : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hm : 0 < M) (hM : ‖C * C‖ ≤ M) :
    let X := C * A * C
    let Y := C * B * C
    let W := X ^ (1 + s/2)
    let D := W * Y - Y * W
    let L := (X ^ (1 + s) * B).trace
    let T := (X * Y ^ s).trace
    let R := (s^s * (1-s)^(1-s)) * T.re
    let H := (Dᴴ * D).trace.re / (24 * M^3)
    let E := X * Y = Y * X ∧ ∀ v : n → ℂ, v ≠ 0 → ∀ x y : ℝ,
      X *ᵥ v = x • v → Y *ᵥ v = y • v → x*y = 0 ∨ s*y = (1-s)*x
    L.im = 0 ∧ T.im = 0 ∧ L.re + H ≤ R ∧ (L.re + H = R ↔ E) ∧ (L.re = R ↔ E) := by
  exact ⟨trace_im (pow_ps _ _) hb, trace_im (sandwich_ps hc ha) (pow_ps _ _),
    theorem12 ha hb hc hab ⟨hs,hs'⟩ hm hM⟩

/-- Any finite number of iterated commutators can be retained together
with a second nonnegative integral involving a sandwiched resolvent
commutator. The integral is finite even for singular inputs.
The iteration is repeated application of the map Z ↦ ZS - SZ. -/
theorem stability {A B C : Mat} (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hc : C.PosSemidef) (hab : A + B = 1) {s M : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hm : 0 < M) (hM : ‖C * C‖ ≤ M) (N : ℕ) :
    let X := C * A * C
    let Y := C * B * C
    let S := X + Y
    let W := X ^ (1 + s/2)
    let U := X ^ ((1 + s/2)/2)
    let κ := s^s * (1-s)^(1-s)
    let β := ∫ t in Ioi (0 : ℝ), t^(s-1)/(t+1)
    let μ := ((volume : Measure ℝ).restrict (Ioi 0)).prod (volume.restrict (Ioi (0 : ℝ)))
    let g := fun p : ℝ × ℝ =>
      let R := (Y + p.2 • (1 : Mat) + p.1 • X)⁻¹
      let D := U * (X * R - R * X) * U
      p.1^s * (Dᴴ * D).trace.re
    let H := ∑ k ∈ Finset.range N,
      let D := (fun Z : Mat => Z * S - S * Z)^[k+1] W
      ((2*k+1 : ℝ)/(2*k+3))/(2*M)^(2*k+3) * (Dᴴ * D).trace.re
    let L := (X ^ (1 + s) * B).trace.re + H +
      (κ * (s*(s+2)/(8*M^2)) / β) * (∫ p, g p ∂μ)
    let T := κ * (X * Y ^ s).trace.re
    0 < β ∧ IntegrableOn (fun t : ℝ => t^(s-1)/(t+1)) (Ioi 0) ∧
    Integrable g μ ∧ (0 ≤ᵐ[μ] g) ∧ L ≤ T ∧
    (L = T ↔ X * Y = Y * X ∧ ∀ v : n → ℂ, v ≠ 0 → ∀ x y : ℝ,
      X *ᵥ v = x • v → Y *ᵥ v = y • v → x*y = 0 ∨ s*y = (1-s)*x) := by
  have h : s ∈ Ioo (0:ℝ) 1 := ⟨hs,hs'⟩
  have hp := tilt_stable ha hb hc hab h hm hM N
  have he := stable_equality ha hb hc hab h hm hM N
  dsimp only
  simp only [iterate_eq, sum_xy hab, (beta_eq h).2]
  exact ⟨beta_pos h, (beta_eq h).1, hp.1, density_nn _ _ _, hp.2, he⟩

/-- At each prescribed positive cap in every positive dimension,
any smaller leading constant fails even without the remainders. -/
theorem optimal_coefficient [Nonempty n] {s M K : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hm : 0 < M) (hk : K < s^s * (1-s)^(1-s)) :
    ∃ A B C : Mat, A.PosSemidef ∧ B.PosSemidef ∧ C.PosSemidef ∧ A + B = 1 ∧
      ‖C * C‖ ≤ M ∧ K * (C * A * C * (C * B * C)^s).trace.re <
        ((C * A * C)^(1+s) * B).trace.re := by
  exact optimal ⟨hs,hs'⟩ hm hk

theorem resolvent {A B C : Mat} (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hc : C.PosSemidef) (hab : A+B=1) {t : ℝ} (ht : 0 < t) :
    let X := C*A*C
    let Y := C*B*C
    let L := (X^2 * (t • (1 : Mat) + X)⁻¹ * B).trace.re
    let R := (X * Y * (t • (1 : Mat) + Y)⁻¹).trace.re
    L ≤ R ∧ (L = R → X * Y = 0) := by
  exact TraceBridge.resolvent ha hb hc hab ht

theorem weighted_integral {X P : Mat} (hx : X.PosDef) (hp : P.PosDef)
    {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    let K := X ^ (-(1:ℝ)/2) * P * X ^ (-(1:ℝ)/2)
    let Z := X ^ (s/2)
    let g := fun u : ℝ =>
      let R := (K + u • (1 : Mat))⁻¹
      u^s * (Z * R * Z * R).trace.re
    let β := ∫ u in Ioi (0:ℝ), u^(s-1)/(u+1)
    0 < β ∧ IntegrableOn g (Ioi 0) ∧
      s * (X * P^(s-1)).trace.re ≤ β⁻¹ * ∫ u in Ioi (0:ℝ), g u := by
  exact TraceBridge.weighted_integral hx hp hs hs'

theorem matrix_example (p q : ℝ) (hp : 0 < p) (hq : 0 ≤ q) (hle : q ≤ p) :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![1,0;0,0]
    let B := 1 - A
    let C := !![(p:ℂ),(q:ℂ);q,p]
    let X := C * A * C
    let Y := C * B * C
    let r := p^2 + q^2
    let d := 2*p*q
    let D := X * Y - Y * X
    A.PosSemidef ∧ B.PosSemidef ∧ C.PosSemidef ∧
    ‖X + Y‖ = r + d ∧
    (X * B).trace = (q:ℂ)^2 ∧ (X * Y).trace = (d:ℂ)^2 ∧
    (Dᴴ * D).trace.re = 2*d^2*(r^2-d^2) ∧
    (∀ z : ℝ, 0 < z → X^z = r^(z-1) • X ∧ Y^z = r^(z-1) • Y) ∧
    (X * Y = 0 ↔ q = 0) ∧ (X = Y ↔ q = p) ∧
    X = vecMulVec (fun i => C i 0) (star (fun i => C i 0)) ∧
    Y = vecMulVec (fun i => C i 1) (star (fun i => C i 1)) ∧
    (0 < q → q < p → 0 < (Dᴴ * D).trace.re) := by
  exact TraceExamples.matrix_example p q hp hq hle

theorem matrix_reduction (p q : ℝ) (hp : 0 < p) (hq : 0 ≤ q) (hle : q ≤ p) :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![1,0;0,0]
    let B := 1 - A
    let C := !![(p:ℂ),(q:ℂ);q,p]
    let X := C * A * C
    let Y := C * B * C
    let s := (1:ℝ)/2
    let W := X^(1+s/2)
    let D := W * Y - Y * W
    let r := p^2 + q^2
    let d := 2*p*q
    let M := r + d
    Real.sqrt r * ((X^(1+s)*B).trace.re + (Dᴴ * D).trace.re / (24*M^3)) =
        r*q^2 + r*d^2*(r^2-d^2)/(12*M^3) ∧
    Real.sqrt r * ((s^s * (1-s)^(1-s)) * (X * Y^s).trace.re) = d^2/2 := by
  exact TraceExamples.matrix_reduction p q hp hq hle

theorem rank_one (p q : ℝ) (hp : 0 < p) (hq : 0 ≤ q) (hle : q ≤ p) :
    let r := p^2 + q^2
    let d := 2*p*q
    let M := r + d
    let lhs := r*q^2 + r*d^2*(r^2-d^2)/(12*M^3)
    lhs ≤ d^2/2 ∧ (lhs = d^2/2 ↔ q = 0 ∨ q = p) := by
  exact TraceExamples.rank_one p q hp hq hle

theorem diagonal (m : ℕ) (a b c : Fin m → ℝ) (s : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hc : ∀ i, 0 ≤ c i)
    (hab : ∀ i, a i + b i = 1) (hs : 0 < s) (hs' : s < 1) :
    ∑ i, (c i * a i * c i) ^ (1 + s) * b i ≤
      ∑ i, (c i * b i * c i) ^ s * (c i * a i * c i) := by
  exact TraceExamples.diagonal m a b c s ha hb hc hab hs hs'

open MeasureTheory Set

/-- Equation (2.2). The trace comparison before cyclic rearrangement, with the necessary condition for equality. -/
theorem diagonal_trace {A B C : Mat} (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hc : C.PosSemidef) (hab : A+B=1) {t : ℝ} (ht : 0 < t) :
    let X := C*A*C
    let Y := C*B*C
    let R := CFC.sqrt A * C
    let D := R * CFC.sqrt A
    let G := R * (t • (1 : Mat) + X)⁻¹ * Rᴴ
    let T := R * (t • (1 : Mat) + Y)⁻¹ * Rᴴ
    t * T.trace.re ≤ t * G.trace.re + (D*G*D).trace.re ∧
    (t * T.trace.re = t * G.trace.re + (D*G*D).trace.re → X*Y=0) := by
  exact TraceBridge.diagonal_trace ha hb hc hab ht

/-- Equation (3.1). Two matrix-valued resolvent integrals for a positive definite matrix, including convergence and normalization. -/
theorem spectral_resolvents {P : Mat} (hp : P.PosDef)
    {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    let β := ∫ t in Ioi (0:ℝ), t^(s-1)/(t+1)
    let f := fun t : ℝ => t^(s-1) • (P + t • (1 : Mat))⁻¹
    let g := fun t : ℝ => t^s • ((P + t • (1 : Mat))⁻¹)^2
    0 < β ∧ IntegrableOn f (Ioi 0) ∧ IntegrableOn g (Ioi 0) ∧
    β⁻¹ • (∫ t in Ioi (0:ℝ), f t) = P^(s-1) ∧
    β⁻¹ • (∫ t in Ioi (0:ℝ), g t) = s • P^(s-1) := by
  exact TraceBridge.spectral_resolvents hp hs hs'

/-- Equation (3.3). Derivative of the integral between spectral cutoffs, in an eigenbasis of X. -/
theorem cutoff_derivative {K : Mat} (hk : K.PosDef) {x : n → ℝ} (hx : ∀ i, 0 < x i)
    {s t : ℝ} (hs : 0 < s) (hs' : s < 1) (ht : 0 < t) (he : ∀ i, t ≠ x i) :
    let β := ∫ u in Ioi (0:ℝ), u^(s-1)/(u+1)
    let R := fun z u : ℝ =>
      (K + u • Matrix.diagonal (fun i => ((min (x i) z / x i : ℝ) : ℂ)))⁻¹
    let f := fun z u : ℝ => u^(s-1) *
      ((Matrix.diagonal (fun i => (((min (x i) z)^s : ℝ) : ℂ))) * R z u).trace.re
    let d := fun u : ℝ => u^s * (∑ i, ∑ j,
      (if t < x i ∧ x j ≤ t then t^(s-1) - (x j)^s/(x i) else 0) *
        Complex.normSq (R t u i j))
    0 < β ∧ IntegrableOn (f t) (Ioi 0) ∧ IntegrableOn d (Ioi 0) ∧
      HasDerivAt (fun z => β⁻¹ * (∫ u in Ioi (0:ℝ), f z u))
        (β⁻¹ * ∫ u in Ioi (0:ℝ), d u) t := by
  exact TraceBridge.cutoff_derivative hk hx hs hs' ht he

/-- Equation (3.3). Each summand is nonnegative, including at the lower endpoint. -/
theorem cutoff_sign {t x y s : ℝ} (hs : 0 < s) (hy : 0 < y) (hyt : y ≤ t)
    (htx : t < x) (v : ℂ) :
    0 ≤ (t^(s-1) - y^s/x) * Complex.normSq v := by
  exact TraceBridge.cutoff_sign hs hy hyt htx v

/-- Equation (3.4). Both Loewner inequalities, valid for any positive semidefinite E. -/
theorem cutoff_order {K E : Mat} (hk : K.PosDef) (he : E.PosSemidef)
    {u : ℝ} (hu : 0 < u) :
    let R := (K + u • (1 : Mat))⁻¹
    let T := (K + u • E)⁻¹
    let L := 1 - E
    R * L * R ≤ u⁻¹ • (T - R) ∧ u⁻¹ • (T - R) ≤ T * L * T := by
  exact TraceBridge.cutoff_order hk he hu

/-- Section 3, Step 3. Derivative of one diagonal entry after subtraction and division by u. -/
theorem resolvent_derivative {K : Mat} (hk : K.PosDef) {x : n → ℝ} (hx : ∀ i, 0 < x i)
    {t u : ℝ} (hu : 0 < u) (ht : 0 < t) (he : ∀ i, t ≠ x i) (j : n) :
    let R := (K + u • (1 : Mat))⁻¹
    let T := fun z : ℝ =>
      (K + u • Matrix.diagonal (fun i => ((min (x i) z / x i : ℝ) : ℂ)))⁻¹
    HasDerivAt (fun z => (T z j j - R j j).re / u)
      (-(∑ i, if t < x i then Complex.normSq (T t i j) / x i else 0)) t := by
  exact TraceBridge.resolvent_derivative hk hx hu ht he j

/-- Equation (3.5). The integrated lower bound for one column and any common upper endpoint. -/
theorem cutoff_row {K : Mat} (hk : K.PosDef) {x : n → ℝ} (hx : ∀ i, 0 < x i)
    {u b s : ℝ} (hu : 0 < u) (hb : ∀ i, x i ≤ b) (hs : 0 < s) (j : n) :
    let R := (K + u • (1 : Mat))⁻¹
    let h := fun t : ℝ =>
      let E := Matrix.diagonal fun i => ((min (x i) t / x i : ℝ) : ℂ)
      ((K + u • E)⁻¹ j j - R j j).re / u
    IntegrableOn (fun t => t^(s-1)*h t) (Ioc (x j) b) ∧
    s⁻¹ * (∑ i, Complex.normSq (R i j) * (if x j < x i then
      (x i)^s - (1+s)*(x j)^s + s*(x j)^(s+1)/x i else 0)) ≤
        (1+s) * ∫ t in Ioc (x j) b, t^(s-1)*h t := by
  exact TraceBridge.cutoff_row hk hx hu hb hs j

/-- Equation (4.2). Convergence and eigenbasis expansion for every nonnegative mixture parameter. -/
theorem trace_kernel {X Y : Mat} (hx : X.PosDef) (hy : Y.PosSemidef)
    (s : ℝ) {r : ℝ} (hr : 0 ≤ r) {U : unitaryGroup n ℂ} {a : n → ℝ}
    (hU : (U : Mat)ᴴ * (X + r • Y) * (U : Mat) = Matrix.diagonal (fun i => (a i : ℂ))) :
    let W := X^(1+s/2)
    let f := fun t : ℝ =>
      let R := (X + r • Y + t • (1 : Mat))⁻¹
      (W * R * W * R).trace.re
    (∀ i, 0 < a i) ∧ IntegrableOn f (Ioi 0) ∧
      (∫ t in Ioi (0:ℝ), f t) =
        ∑ i, ∑ j, Complex.normSq (((U : Mat)ᴴ * W * (U : Mat)) i j) *
          (if a i = a j then (a i)⁻¹ else (Real.log (a i) - Real.log (a j))/(a i - a j)) := by
  exact TraceBridge.trace_kernel hx hy s hr hU

/-- Equation (4.3). Equality of the two scalar integrals, including the diagonal value and strictness off the diagonal. -/
theorem reciprocal_means {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let f := fun t : ℝ => 1 / ((a+t)*(b+t))
    let g := fun t : ℝ => 1 / (t*a+(1-t)*b)
    let m := if a = b then 1 / a else (Real.log a - Real.log b) / (a-b)
    IntegrableOn f (Ioi 0) ∧ IntegrableOn g (Ioc 0 1) ∧
    (∫ t in Ioi (0:ℝ), f t) = m ∧ (∫ t in Ioc (0:ℝ) 1, g t) = m ∧
    m ≤ 1 / Real.sqrt (a*b) ∧ (m = 1 / Real.sqrt (a*b) ↔ a = b) := by
  exact TraceBridge.reciprocal_means ha hb

/-- Equations (4.4) and (4.5). The two trace comparisons and the commutator lower bound. -/
theorem logarithmic_step {X Y : Mat} (hx : X.PosDef) (hy : Y.PosSemidef)
    (s : ℝ) {M : ℝ} (_hm : 0 < M) (hM : ‖X+Y‖ ≤ M) :
    let W := X^(1+s/2)
    let D := (X+Y)^(-(1:ℝ)/2)
    let A := W*Y-Y*W
    let f := fun t : ℝ =>
      let R := (X + Y + t • (1 : Mat))⁻¹
      (W * R * W * R).trace.re
    IntegrableOn f (Ioi 0) ∧
    (∫ t in Ioi (0:ℝ), f t) ≤ (W*D*W*D).trace.re ∧
    (W*D*W*D).trace.re ≤ (X^(1+s)*D*X*D).trace.re ∧
    (Aᴴ*A).trace.re / (24*M^3) ≤
      (W*D*W*D).trace.re - (∫ t in Ioi (0:ℝ), f t) := by
  exact TraceBridge.logarithmic_step hx hy s _hm hM

/-- Section 4, Step 1. The exact sum of squares for the second trace comparison. -/
theorem exchange_identity {X D : Mat} (hx : X.PosDef) (hd : D.IsHermitian) (s : ℝ)
    {U : unitaryGroup n ℂ} {x : n → ℝ}
    (hu : (U : Mat)ᴴ * X * (U : Mat) = Matrix.diagonal (fun i => (x i : ℂ))) :
    let W := X^(1+s/2)
    (X^(1+s)*D*X*D).trace.re - (W*D*W*D).trace.re =
      1/2 * ∑ i, ∑ j, x i*x j*(x i^(s/2) - x j^(s/2))^2 *
        Complex.normSq (((U : Mat)ᴴ*D*(U : Mat)) i j) := by
  exact TraceBridge.exchange_identity hx hd s hu

/-- Equation (4.5). The spectral sum equals the squared Hilbert–Schmidt norm and the two commutators agree. -/
theorem spectral_commutator {X Y : Mat} (hx : X.PosSemidef) (s : ℝ)
    {U : unitaryGroup n ℂ} {a : n → ℝ}
    (hU : (U : Mat)ᴴ * (X + Y) * (U : Mat) = Matrix.diagonal (fun i => (a i : ℂ))) :
    let W := X^(1+s/2)
    let V := W*Y-Y*W
    let D := W*(X+Y)-(X+Y)*W
    (∑ i, ∑ j, (a i - a j)^2 * Complex.normSq (((U : Mat)ᴴ*W*(U : Mat)) i j)) =
      (Dᴴ*D).trace.re ∧ D = V ∧ (Dᴴ*D).trace.re = (Vᴴ*V).trace.re := by
  exact TraceBridge.spectral_commutator hx s hU

/-- Equation (4.5). The remainder is strictly larger than the quadratic correction when the commutator is nonzero. -/
theorem strict_remainder {S W : Mat} (hp : S.PosDef) (hw : W.IsHermitian)
    {M : ℝ} (hm : 0 < M) (hM : ‖S‖ ≤ M) (hn : W*S ≠ S*W) :
    let D := S^(-(1:ℝ)/2)
    let A := W*S - S*W
    let f := fun u : ℝ =>
      let R := (S + u • (1 : Mat))⁻¹
      (W*R*W*R).trace.re
    (Aᴴ*A).trace.re / (24*M^3) < (W*D*W*D).trace.re - ∫ u in Ioi (0:ℝ), f u := by
  exact TraceBridge.strict_remainder hp hw hm hM hn

/-- Equations (4.6) and (4.7). Both mixture bounds and the terminal integral, with the original weight and normalization. -/
theorem mixture_bounds {X Y : Mat} (hx : X.PosDef) (hy : Y.PosSemidef)
    {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    let β := ∫ t in Ioi (0:ℝ), t^(s-1)/(t+1)
    let W := X^(1+s/2)
    let h := fun r : ℝ => ∫ t in Ioi (0:ℝ),
      let R := (X + r • Y + t • (1 : Mat))⁻¹
      (W * R * W * R).trace.re
    let f := fun r : ℝ => r^(-1-s) * (h 0 - h r)
    let g := fun v : ℝ =>
      (X * (v^(s-1) • (1 : Mat) - (Y+v • (1 : Mat))^(s-1))).trace.re
    0 < β ∧ h 0 = (X^(1+s)).trace.re ∧
    IntegrableOn f (Ioi 0) ∧ IntegrableOn g (Ioi 0) ∧
    h 0 - h 1 ≤ (s^s*(1-s)^(1-s))*β⁻¹ * (∫ r in Ioi (0:ℝ), f r) ∧
    β⁻¹ * (∫ r in Ioi (0:ℝ), f r) ≤ s * (∫ v in Ioi (0:ℝ), g v) ∧
    s * (∫ v in Ioi (0:ℝ), g v) = (X * Y^s).trace.re := by
  exact TraceBridge.mixture_bounds hx hy hs hs'

/-- Section 5. Resolvent inequality and equality test on all admissible rational inputs, expressed as matrix traces. -/
theorem rational_resolvent (i j h a c b u v : ℤ)
    (ha : 0 ≤ i ∧ i ≤ 4 ∧ 0 ≤ j ∧ j ≤ 4 ∧ -2 ≤ h ∧ h ≤ 2)
    (hp : h*h ≤ i*j) (hq : h*h ≤ (4-i)*(4-j))
    (hc : 0 ≤ a ∧ a ≤ 3 ∧ 0 ≤ c ∧ c ≤ 3 ∧ -3 ≤ b ∧ b ≤ 3)
    (hd : b*b ≤ a*c)
    (ht : (u,v) = (1,7) ∨ (u,v) = (1,1) ∨ (u,v) = (11,2)) :
    let A : Matrix (Fin 2) (Fin 2) ℚ := (1/4:ℚ) • !![(i:ℚ), h; h, j]
    let C : Matrix (Fin 2) (Fin 2) ℚ := !![(a:ℚ), b; b, c]
    let B := 1 - A
    let X := C * A * C
    let Y := C * B * C
    let t := (u:ℚ) / v
    let L := (X^2 * (t • (1 : Matrix (Fin 2) (Fin 2) ℚ) + X)⁻¹ * B).trace
    let R := (X * Y * (t • (1 : Matrix (Fin 2) (Fin 2) ℚ) + Y)⁻¹).trace
    0 ≤ L ∧ L ≤ R ∧ (L = R ↔ X * Y = 0) := by
  exact TraceBridge.rational_resolvent i j h a c b u v ha hp hq hc hd ht

/-- Section 5. The exact rational rank-one inequality and the two equality cases on the finite grid. -/
theorem rank_rational (p q : ℕ) (hp : 1 ≤ p) (hp' : p ≤ 80) (hq : q ≤ p) :
    let r : ℚ := (p:ℚ)^2+(q:ℚ)^2
    let d : ℚ := 2*p*q
    let m : ℚ := ((p:ℚ)+q)^2
    let l := r*(q:ℚ)^2 + r*d^2*(r^2-d^2)/(12*m^3)
    l ≤ d^2/2 ∧ (l = d^2/2 ↔ q = 0 ∨ q = p) := by
  exact TraceTable.rank_rational p q hp hp' hq

end TraceTiltingClaim
end
