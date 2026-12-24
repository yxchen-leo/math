module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Combinatorics.DyadicFourCycles.DiamondGeometry

@[expose] public section
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Tensor.Diagonal
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open ArithmeticProofFramework Filter
noncomputable section
namespace CycleComparison.Diamond

variable {n j : ℕ}

/-- A cycle with internal widths u and v costs at most 2√2 n, with no height assumption. -/
lemma term_price (t : Term n) : TP (L.pow n)
    (fun x => (t.contract (x0 x) (x1 x) (x2 x) (x3 x) : ℂ)) (2 * Real.sqrt 2 * n) := by
  let U := Label t.u
  let V := Label t.v
  let Ix := (((I n × U × U) × U × U) × V × V) × V × V
  let F : Layout Plane Ix := ((((L.pow n).prod (Layout.wire a b U)).prod
      (Layout.wire c d U)).prod (Layout.wire b c V)).prod (Layout.wire d a V)
  let A : Ix → ℂ := fun z =>
    t.t₁ (x0 z.1.1.1.1) z.1.1.1.2.1 z.2.2
  let B : Ix → ℂ := fun z =>
    t.t₂ (x1 z.1.1.1.1) z.1.1.1.2.2 z.1.2.1
  let C : Ix → ℂ := fun z =>
    t.t₃ (x2 z.1.1.1.1) z.1.1.2.1 z.1.2.2
  let D : Ix → ℂ := fun z =>
    t.t₄ (x3 z.1.1.1.1) z.1.1.2.2 z.2.1
  have ah : F.At a A := by
    intro x y h
    dsimp only [A]
    rw [at0 _ _ h.1.1.1.1, h.1.1.1.2.1 rfl, h.2.2 rfl]
  have bh : F.At b B := by
    intro x y h
    dsimp only [B]
    rw [at1 _ _ h.1.1.1.1, h.1.1.1.2.2 rfl, h.1.2.1 rfl]
  have ch : F.At c C := by
    intro x y h
    dsimp only [C]
    rw [at2 _ _ h.1.1.1.1, h.1.1.2.1 rfl, h.1.2.2 rfl]
  have dh : F.At d D := by
    intro x y h
    dsimp only [D]
    rw [at3 _ _ h.1.1.1.1, h.1.1.2.2 rfl, h.2.1 rfl]
  have hg := (((ah.tp.mul bh.tp).mul ch.tp).mul dh.tp)
  unfold F at hg
  have H := hg.trace.trace.trace.trace
  obtain ⟨ab,bc,cd,da,_⟩ := metric
  unfold U V at H
  rw [ab,bc,cd,da,bitsLabel,bitsLabel] at H
  refine (H.mono ?_).congr fun x => ?_
  · have ht : (t.u:ℝ) + t.v ≤ n := by exact_mod_cast t.width
    nlinarith [mul_le_mul_of_nonneg_left ht (Real.sqrt_nonneg 2)]
  · simp only [A,B,C,D, Term.contract, Int.cast_sum, Int.cast_mul]

def val (t : Term n) (x : I n) : ℝ :=
  (2:ℝ)^t.e * (t.contract (x0 x) (x1 x) (x2 x) (x3 x) : ℤ)

def total (t : Fin j → Term n) (x : I n) : ℝ := ∑ i, val (t i) x

lemma val_price (t : Term n) :
    TP (L.pow n) (fun x => (val t x : ℂ)) (2 * Real.sqrt 2 * n) := by
  apply ((term_price t).smul (Complex.ofReal ((2:ℝ)^t.e))).congr
  intro x
  simp only [val, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_intCast]

lemma price_sum {δ : ℝ} (hδ : 0 ≤ δ) (hj : (j:ℝ) ≤ (2:ℝ)^(δ*n))
    (t : Fin j → Term n) :
    TP (L.pow n) (fun x => (total t x : ℂ)) ((2*Real.sqrt 2*(1+δ))*n) := by
  have h : bits (Fin j) ≤ δ*n := by
    rcases Nat.eq_zero_or_pos j with rfl|hp
    · rw [bits_subsingleton]; positivity
    let : NeZero j := ⟨hp.ne'⟩
    rw [bits_le_iff, Fintype.card_fin]
    exact hj
  have he := TP.sum (width n) (fun i => val_price (t i))
  refine (he.mono ?_).congr (fun x => by simp only [total,Complex.ofReal_sum])
  linarith [mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg 2)]

lemma grid {K : ℕ} (t : Term n) (h : -((K*n:ℕ):ℤ) ≤ t.e) (x : I n) :
    ∃ z : ℤ, val t x = (z:ℝ)/2^(K*n) := by
  have h0 : 0 ≤ t.e + ((K*n:ℕ):ℤ) := by omega
  refine ⟨(2:ℤ)^(t.e+((K*n:ℕ):ℤ)).toNat * t.contract (x0 x) (x1 x) (x2 x) (x3 x), ?_⟩
  rw [val,eq_div_iff (by positivity), Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
    ← zpow_natCast (2:ℝ) (t.e+((K*n:ℕ):ℤ)).toNat, Int.toNat_of_nonneg h0, zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),
    zpow_natCast]
  ring

lemma grid_sum {K : ℕ} (t : Fin j → Term n) (h : ∀ i, -((K*n:ℕ):ℤ) ≤ (t i).e)
    (x : I n) : ∃ z : ℤ, (total t x : ℂ) = (z:ℂ)/2^(K*n) := by
  choose z hz using fun i => grid (t i) (h i) x
  refine ⟨∑ i, z i, ?_⟩
  simp only [total, hz, ← Finset.sum_div, Complex.ofReal_div, Complex.ofReal_sum,
    Complex.ofReal_intCast,Complex.ofReal_pow,Complex.ofReal_ofNat,Int.cast_sum]

end CycleComparison.Diamond
end
