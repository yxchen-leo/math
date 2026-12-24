module

public import Math.LinearAlgebra.TraceTilting.FiniteTables
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

/-!
# Relating the two exact tests to the matrix and scalar formulas in Section 5

The grid consists of symmetric matrices with integer entries after scaling.
The two determinants and the shift denominator are positive at every input.
The comparison and its equality case therefore survive clearing denominators.
The last theorem restores the fractions in the rank-one example.
-/

@[expose] public section
namespace TraceTable

open Matrix
abbrev Mat := Matrix (Fin 2) (Fin 2) ℚ

def M.mat (x : M) : Mat := !![(x.a:ℚ), x.b; x.c, x.d]
def M.quarter (x : M) : Mat := (1/4:ℚ) • x.mat

theorem M.mul_mat (x y : M) : (x.mul y).mat = x.mat * y.mat := by
  simp only [M.mat, M.mul, Int.cast_add, Int.cast_mul, Matrix.mul_fin_two]

theorem M.det_mat (x : M) : x.mat.det = (x.det : ℚ) := by
  simp [M.mat, M.det, Matrix.det_fin_two_of]

theorem M.adj_mat (x : M) : x.adj.mat = x.mat.adjugate := by
  simp only [M.mat, M.adj, Matrix.adjugate_fin_two_of, Int.cast_neg]

theorem M.tr_mat (x : M) : x.mat.trace = (x.tr : ℚ) := by
  simp only [M.mat, M.tr, Matrix.trace_fin_two_of, Int.cast_add]

theorem M.mat_zero (x : M) : x.mat = 0 ↔ x = ⟨0,0,0,0⟩ := by
  constructor
  · intro h
    have eqs : ∀ i j, x.mat i j = 0 := fun i j => congrArg (fun A : Mat => A i j) h
    have h0 := eqs 0 0
    have h1 := eqs 0 1
    have h2 := eqs 1 0
    have h3 := eqs 1 1
    cases x
    simp [M.mat] at h0 h1 h2 h3
    simp [h0,h1,h2,h3]
  · rintro rfl
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M.mat]

theorem M.den_mat (x : M) (u v : ℤ) (hv : 0 < (v:ℚ)) :
    (u/(v:ℚ)) • (1 : Mat) + x.quarter =
    (1/(4*v:ℚ)) • (x.den u v).mat := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [M.mat, M.quarter, M.den] <;> field_simp <;> ring

theorem M.inv_formula (x : M) (u v : ℤ) (hv : 0 < (v:ℚ)) (hx : 0 < ((x.den u v).det:ℚ)) :
    ((u/(v:ℚ)) • (1 : Mat) + x.quarter)⁻¹ =
      ((4*v:ℚ)/(x.den u v).det) • (x.den u v).adj.mat := by
  rw [M.den_mat x u v hv, M.adj_mat]
  apply Matrix.inv_eq_left_inv
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.adjugate_mul, M.det_mat, smul_smul, smul_smul]
  have he : ((4*v:ℚ)/(x.den u v).det)*(1/(4*v:ℚ))*(x.den u v).det = 1 := by
    field_simp
  rw [he, one_smul]

theorem M.congr (x c : M) : ((c.mul x).mul c).quarter =
    c.mat * x.quarter * c.mat := by
  simp only [M.quarter, M.mul_mat, Matrix.mul_smul, Matrix.smul_mul]

theorem M.comp (x : M) : x.complement.quarter = 1 - x.quarter := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [M.mat, M.quarter, M.complement] <;> ring

theorem M.prod_zero (x y : M) : x.quarter * y.quarter = 0 ↔ x.mul y = ⟨0,0,0,0⟩ := by
  rw [M.quarter, M.quarter, Matrix.smul_mul, Matrix.mul_smul, ← M.mul_mat]
  simp [smul_eq_zero, M.mat_zero]

theorem left_trace (P B : M) (u v : ℤ) (hv : 0 < (v:ℚ)) (hP : 0 < ((P.den u v).det:ℚ)) :
    (P.quarter^2 * ((u/(v:ℚ)) • (1 : Mat) + P.quarter)⁻¹ * B.quarter).trace =
    (v:ℚ) * (((P.mul P).mul (P.den u v).adj).mul B).tr / (16*(P.den u v).det) := by
  rw [P.inv_formula u v hv hP, pow_two, ← M.tr_mat]
  simp only [M.quarter, M.mul_mat, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
             smul_eq_mul]
  ring

theorem right_trace (P Q : M) (u v : ℤ) (hv : 0 < (v:ℚ)) (hQ : 0 < ((Q.den u v).det:ℚ)) :
    (P.quarter * Q.quarter * ((u/(v:ℚ)) • (1 : Mat) + Q.quarter)⁻¹).trace =
    (v:ℚ) * ((P.mul Q).mul (Q.den u v).adj).tr / (4*(Q.den u v).det) := by
  rw [Q.inv_formula u v hv hQ, ← M.tr_mat]
  simp only [M.quarter, M.mul_mat, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
             smul_eq_mul]
  ring

theorem M.eqb (x y : M) : (x == y) = true ↔ x = y := by
  cases x with | mk a b c d =>
    cases y with | mk w x y z =>
      change (a == w && (b == x && (c == y && d == z))) = true ↔ _
      simp

theorem sum_ok {α : Type} {xs : List α} {f : α → Counts}
    (h : (sum xs f).failed = 0) (x : α) (hx : x ∈ xs) : (f x).failed = 0 := by
  suffices aux : ∀ (start : Counts) (ys : List α),
      (ys.foldl (fun k t => k.sum (f t)) start).failed = 0 →
        start.failed = 0 ∧ (x ∈ ys → (f x).failed = 0) from (aux zero xs h).2 hx
  intro start ys
  induction ys generalizing start with
  | nil => simp
  | cons y ys ih =>
    intro ok
    obtain ⟨h1,h2⟩ := ih _ (show (ys.foldl (fun k t => k.sum (f t))
      (start.sum (f y))).failed = 0 from ok)
    change start.failed + (f y).failed = 0 at h1
    rw [Nat.add_eq_zero_iff] at h1
    refine ⟨h1.1, fun hmem => ?_⟩
    rcases List.mem_cons.mp hmem with rfl | t
    · exact h1.2
    exact h2 t

theorem every_check (A C : M) (ha : A ∈ testsA) (hc : C ∈ testsC)
    (u v : ℤ) (ht : (u,v) ∈ shifts) :
    (check ((C.mul A).mul C) ((C.mul A.complement).mul C) A.complement u v).failed = 0 := by
  have h : grid.failed = 0 := congrArg Counts.failed resolvent_count
  unfold grid at h
  have a := sum_ok h A ha
  have c := sum_ok a C hc
  unfold checkPair at c
  exact sum_ok c (u,v) ht

theorem valid (P Q B : M) (u v : ℤ) (h : (check P Q B u v).failed = 0) :
    0 < u ∧ 0 < v ∧ 0 < (P.den u v).det ∧ 0 < (Q.den u v).det ∧
    let l := (((P.mul P).mul (P.den u v).adj).mul B).tr * (Q.den u v).det
    let r := 4 * ((P.mul Q).mul (Q.den u v).adj).tr * (P.den u v).det
    0 ≤ l ∧ l ≤ r ∧ (l = r ↔ P.mul Q = ⟨0,0,0,0⟩) := by
  simp only [check, Bool.toNat_eq_zero, Bool.not_eq_false', Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq, and_assoc] at h
  rcases h with ⟨a,b,c,d,e,f,g⟩
  refine ⟨a,b,c,d,e,f,?_⟩
  simpa only [beq_iff_eq, M.eqb] using (Bool.eq_iff_iff.mp g)


theorem fraction_test (v p q l r : ℚ) (hv : 0 < v) (hp : 0 < p) (hq : 0 < q)
    (h : l*q ≤ 4*r*p) :
    v*l / (16*p) ≤ v*r / (4*q) ∧
    (v*l / (16*p) = v*r / (4*q) ↔ l*q = 4*r*p) := by
  have hd : 0 < 16*p := mul_pos (by decide) hp
  have he : 0 < 4*q := mul_pos (by decide) hq
  have hk : 0 < 4*v := mul_pos (by decide) hv
  rw [div_le_div_iff₀ hd he, div_eq_div_iff hd.ne' he.ne',
    show v*l*(4*q) = 4*v*(l*q) by ring,
    show v*r*(16*p) = 4*v*(4*r*p) by ring]
  exact ⟨mul_le_mul_of_nonneg_left h hk.le, mul_right_inj' hk.ne'⟩

theorem checked_traces (P Q B : M) (u v : ℤ) (h : (check P Q B u v).failed = 0) :
    let L := (P.quarter^2 * ((u/(v:ℚ)) • (1 : Mat) + P.quarter)⁻¹ * B.quarter).trace
    let R := (P.quarter * Q.quarter * ((u/(v:ℚ)) • (1 : Mat) + Q.quarter)⁻¹).trace
    0 ≤ L ∧ L ≤ R ∧ (L = R ↔ P.quarter * Q.quarter = 0) := by
  obtain ⟨_,hv,hp,hq,hz,hle,he⟩ := valid P Q B u v h
  have hv' : 0 < (v:ℚ) := by exact_mod_cast hv
  have hp' : 0 < ((P.den u v).det:ℚ) := by exact_mod_cast hp
  have hq' : 0 < ((Q.den u v).det:ℚ) := by exact_mod_cast hq
  let l := (((P.mul P).mul (P.den u v).adj).mul B).tr
  let r := ((P.mul Q).mul (Q.den u v).adj).tr
  have hle' : (l:ℚ)*(Q.den u v).det ≤ 4*(r:ℚ)*(P.den u v).det := by exact_mod_cast hle
  have h₀ : 0 ≤ (l:ℚ) := by
    apply nonneg_of_mul_nonneg_left _ hq'
    exact_mod_cast hz
  dsimp only
  rw [left_trace P B u v hv' hp', right_trace P Q u v hv' hq', M.prod_zero, ← he]
  obtain ⟨h₁,h₂⟩ := fraction_test v _ _ _ _ hv' hp' hq' hle'
  refine ⟨div_nonneg (mul_nonneg hv'.le h₀) (mul_nonneg (by decide) hp'.le), h₁, ?_⟩
  rw [h₂]
  norm_cast

theorem finite_resolvent (A C : M) (ha : A ∈ testsA) (hc : C ∈ testsC)
    (u v : ℤ) (ht : (u,v) ∈ shifts) :
    let B := 1 - A.quarter
    let X := C.mat * A.quarter * C.mat
    let Y := C.mat * B * C.mat
    let t := (u:ℚ) / v
    let L := (X^2 * (t • (1 : Mat) + X)⁻¹ * B).trace
    let R := (X * Y * (t • (1 : Mat) + Y)⁻¹).trace
    0 ≤ L ∧ L ≤ R ∧ (L = R ↔ X * Y = 0) := by
  have h := checked_traces _ _ _ _ _ (every_check A C ha hc u v ht)
  simpa only [M.congr, M.comp] using h


theorem symmetric_mem (n : ℕ) (m : ℤ) (hm : 0 ≤ m) (i j h : ℤ) :
    (⟨i,h,h,j⟩ : M) ∈ symmetric n m ↔
    0 ≤ i ∧ i < n ∧ 0 ≤ j ∧ j < n ∧ -m ≤ h ∧ h ≤ m := by
  simp only [symmetric, List.mem_flatMap, List.mem_map, List.mem_range, M.mk.injEq, Int.ofNat_eq_natCast]
  constructor
  · rintro ⟨x,hx,y,hy,z,hz,h₁,h₂,_,h₃⟩
    omega
  · rintro ⟨hi,hi',hj,hj',hl,hu⟩
    refine ⟨i.toNat, by omega, j.toNat, by omega, (h+m).toNat, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem admissible_a (i j h : ℤ) :
    (⟨i,h,h,j⟩ : M) ∈ testsA ↔
    (0 ≤ i ∧ i ≤ 4 ∧ 0 ≤ j ∧ j ≤ 4 ∧ -2 ≤ h ∧ h ≤ 2) ∧
      h*h ≤ i*j ∧ h*h ≤ (4-i)*(4-j) := by
  rw [testsA, List.mem_filter, symmetric_mem 5 2 (by decide)]
  simp only [Bool.and_eq_true, decide_eq_true_eq, M.det, M.complement, neg_mul_neg, sub_nonneg]
  omega

theorem admissible_c (a c b : ℤ) :
    (⟨a,b,b,c⟩ : M) ∈ testsC ↔
    (0 ≤ a ∧ a ≤ 3 ∧ 0 ≤ c ∧ c ≤ 3 ∧ -3 ≤ b ∧ b ≤ 3) ∧ b*b ≤ a*c := by
  rw [testsC, List.mem_filter, symmetric_mem 4 3 (by decide)]
  simp only [decide_eq_true_eq, M.det, sub_nonneg]
  omega

/-- For the rational entries of the test matrices, this checks both
principal minors and the determinant, including a zero diagonal. -/
theorem form_iff (i j h : ℚ) (hi : 0 ≤ i) (hj : 0 ≤ j) :
    (∀ x y : ℚ, 0 ≤ i*x^2 + 2*h*x*y + j*y^2) ↔ h*h ≤ i*j := by
  constructor
  · intro H
    rcases hi.eq_or_lt with hiz | hip
    · subst i
      by_cases hh : h = 0
      · simp [hh]
      have c := H (-(j+1)/(2*h)) 1
      have he : 0 * (-(j+1)/(2*h))^2 + 2*h*(-(j+1)/(2*h))*1 + j*1^2 = -1 := by
        field_simp
        ring
      rw [he] at c
      norm_num at c
    · have h0 := H (-h) i
      apply le_of_mul_le_mul_left _ hip
      nlinarith only [h0]
  · intro hdet x y
    rcases hi.eq_or_lt with hiz | hip
    · subst i
      have hz : h = 0 := by nlinarith only [hdet,sq_nonneg h]
      rw [hz]
      simpa using mul_nonneg hj (sq_nonneg y)
    · apply nonneg_of_mul_nonneg_right _ hip
      have hab := mul_nonneg (sub_nonneg.mpr hdet) (sq_nonneg y)
      nlinarith only [hab,sq_nonneg (i*x+h*y)]

theorem rank_each (p q : ℕ) (hp : 1 ≤ p) (hp' : p ≤ 80) (hq : q ≤ p) :
    (rankPair (p:ℤ) (q:ℤ)).failed = 0 := by
  have h : ranks.failed = 0 := congrArg Counts.failed rank_count
  unfold ranks at h
  have a := sum_ok h (p-1) (List.mem_range.mpr (by omega))
  have b := sum_ok a q (List.mem_range.mpr (by omega))
  simpa only [Nat.sub_add_cancel hp, Int.ofNat_eq_natCast] using b

theorem rank_scalar (p q : ℕ) (hp : 1 ≤ p) (hp' : p ≤ 80) (hq : q ≤ p) :
    let r : ℤ := (p:ℤ)^2+(q:ℤ)^2
    let d : ℤ := 2*p*q
    let m : ℤ := ((p:ℤ)+q)^2
    let l := 24*m^3*r*(q:ℤ)^2 + r*(2*d*d*(r*r-d*d))
    let t := 12*m^3*(d*d)
    l ≤ t ∧ (l = t ↔ q = 0 ∨ q = p) := by
  have h := rank_each p q hp hp' hq
  simp only [rankPair, Bool.toNat_eq_zero, Bool.not_eq_false', Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq, and_assoc] at h
  obtain ⟨_,hg,hle,heq⟩ := h
  have ht : ((M.mk ((p:ℤ)*p) ((p:ℤ)*q) ((p:ℤ)*q) ((q:ℤ)*q)).mul
              (M.mk ((q:ℤ)*q) ((p:ℤ)*q) ((p:ℤ)*q) ((p:ℤ)*p))).tr =
              (2*(p:ℤ)*q)*(2*p*q) := by
    simp only [M.mul, M.tr]
    ring
  have eq := Bool.eq_iff_iff.mp heq
  simp only [beq_iff_eq, Bool.or_eq_true] at eq
  rw [hg,ht] at hle eq
  simpa only [sq, Int.ofNat_eq_natCast, Int.natCast_eq_zero, Int.ofNat_inj] using And.intro hle eq


set_option maxHeartbeats 12000000 in
/-- The matrices and shifts are distinct, so counts do not repeat a grid input. -/
theorem distinct_inputs : testsA.Nodup ∧ testsC.Nodup ∧ shifts.Nodup := by
  decide +kernel

/-- Divide the cleared comparison by the *positive* denominator.
This is the displayed inequality for the finite rank-one family. -/
theorem rank_rational (p q : ℕ) (hp : 1 ≤ p) (hp' : p ≤ 80) (hq : q ≤ p) :
    let r : ℚ := (p:ℚ)^2+(q:ℚ)^2
    let d : ℚ := 2*p*q
    let m : ℚ := ((p:ℚ)+q)^2
    let l := r*(q:ℚ)^2 + r*d^2*(r^2-d^2)/(12*m^3)
    l ≤ d^2/2 ∧ (l = d^2/2 ↔ q = 0 ∨ q = p) := by
  obtain ⟨h₁,h₂⟩ := rank_scalar p q hp hp' hq
  let r : ℚ := (p:ℚ)^2+(q:ℚ)^2
  let d : ℚ := 2*p*q
  let m : ℚ := ((p:ℚ)+q)^2
  have H : 0 < 12*m^3 := by
    have hp₀ : 0 < (p:ℚ) := by exact_mod_cast (show 0 < p from hp)
    have h₀ : 0 < (p:ℚ)+q := add_pos_of_pos_of_nonneg hp₀ (Nat.cast_nonneg q)
    exact mul_pos (by decide) (pow_pos (pow_pos h₀ 2) 3)
  have g : 24*m^3*r*(q:ℚ)^2 + r*(2*d*d*(r*r-d*d)) ≤ 12*m^3*(d*d) := by
    dsimp [m,r,d]
    exact_mod_cast h₁
  have e : 24*m^3*r*(q:ℚ)^2 + r*(2*d*d*(r*r-d*d)) = 12*m^3*(d*d) ↔
      q = 0 ∨ q = p := by
    dsimp [m,r,d]
    exact_mod_cast h₂
  dsimp only
  change r*(q:ℚ)^2 + r*d^2*(r^2-d^2)/(12*m^3) ≤ d^2/2 ∧
    (r*(q:ℚ)^2 + r*d^2*(r^2-d^2)/(12*m^3) = d^2/2 ↔ q = 0 ∨ q = p)
  rw [← e, ← le_sub_iff_add_le', ← eq_sub_iff_add_eq', div_le_iff₀ H, div_eq_iff H.ne']
  constructor
  · linarith only [g]
  · constructor <;> intro hc <;> linarith only [hc]

end TraceTable
