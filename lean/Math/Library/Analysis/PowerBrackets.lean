module

public import Mathlib.Analysis.Subadditive
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Exponential bounds from multiplicative inequalities

A positive submultiplicative sequence u dominates a positive
supermultiplicative sequence v. Then the limit of the nth roots
of u is a positive base whose powers lie between v and u at every
index, even 0. In particular, if the defect of multiplicativity of
u is bounded by C, then its growth is pinned down within factor C.
-/

@[expose] public section

noncomputable section
namespace PowerBrackets
open Filter

variable {u v : ℕ → ℝ} {C : ℝ}

/-- Multiplicative lower bound along a nonzero multiple. -/
lemma lower_multiple (hv : ∀ n, 0 ≤ v n) (hl : ∀ i j, v i * v j ≤ v (i+j))
    (n : ℕ) {k : ℕ} (hk : k ≠ 0) : v n ^ k ≤ v (k*n) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  clear hk
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Nat.succ_mul (m+1)]
    exact (mul_le_mul_of_nonneg_right ih (hv n)).trans (hl _ _)

/-- Multiplicative upper bound along a nonzero multiple. -/
lemma upper_multiple (hu : ∀ n, 0 ≤ u n) (hh : Submultiplicative u)
    (n : ℕ) {k : ℕ} (hk : k ≠ 0) : u (k*n) ≤ u n ^ k := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  clear hk
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Nat.succ_mul (m+1)]
    exact (hh _ _).trans (mul_le_mul_of_nonneg_right ih (hu n))

/-- Compare roots by passing to the common index n*k. -/
lemma root_compare (hv : ∀ n, 0 ≤ v n) (hl : ∀ i j, v i * v j ≤ v (i+j))
    (hh : Submultiplicative u) (h : ∀ i, v i ≤ u i) {n k : ℕ}
    (hn : n ≠ 0) (hk : k ≠ 0) :
    v n ^ (n : ℝ)⁻¹ ≤ u k ^ (k : ℝ)⁻¹ := by
  have hu : ∀ i, 0 ≤ u i := fun i => (hv i).trans (h i)
  apply le_of_pow_le_pow_left₀ (mul_ne_zero hn hk) (Real.rpow_nonneg (hu k) _)
  rw [pow_mul, Real.rpow_inv_natCast_pow (hv n) hn, Nat.mul_comm, pow_mul,
    Real.rpow_inv_natCast_pow (hu k) hk]
  refine (lower_multiple hv hl n hk).trans ((h _).trans ?_)
  rw [Nat.mul_comm]
  exact upper_multiple hu hh k hn

lemma root_lower (hv : ∀ n, 0 ≤ v n) (hl : ∀ i j, v i * v j ≤ v (i+j))
    (hh : Submultiplicative u) (h : ∀ i, v i ≤ u i) {n : ℕ}
    (hn : n ≠ 0) : v n ^ (n : ℝ)⁻¹ ≤ hh.lim := by
  refine le_csInf ⟨u 1 ^ ((1:ℕ) : ℝ)⁻¹, 1, Set.self_mem_Ici, rfl⟩ ?_
  rintro _ ⟨k,hk,rfl⟩
  exact root_compare hv hl hh h hn (Nat.ne_of_gt hk)

theorem between (hv : ∀ n, 0 < v n) (hl : ∀ i j, v i * v j ≤ v (i+j))
    (hh : Submultiplicative u) (h : ∀ i, v i ≤ u i) :
    0 < hh.lim ∧ ∀ n : ℕ, v n ≤ hh.lim ^ n ∧ hh.lim ^ n ≤ u n := by
  have hu : ∀ i, 0 < u i := fun i => (hv i).trans_le (h i)
  have lo {n : ℕ} (hn : n ≠ 0) := root_lower (fun i => (hv i).le) hl hh h hn
  have p := (Real.rpow_pos_of_pos (hv 1) _).trans_le (lo (n:=1) (by decide))
  refine ⟨p,fun n => ?_⟩
  by_cases e : n = 0
  · subst n
    rw [pow_zero]
    have a := hl 0 0
    have b := hh 0 0
    simp only [Nat.zero_add] at a b
    exact ⟨le_of_mul_le_mul_left (by simpa using a) (hv 0),
      le_of_mul_le_mul_left (by simpa using b) (hu 0)⟩
  · have a := pow_le_pow_left₀ (Real.rpow_nonneg (hv n).le _) (lo e) n
    have b := pow_le_pow_left₀ p.le (hh.lim_le_rpow (fun i => (hu i).le) e) n
    rw [Real.rpow_inv_natCast_pow (hv n).le e] at a
    rw [Real.rpow_inv_natCast_pow (hu n).le e] at b
    exact ⟨a,b⟩

/-- Uniform bounds for all powers, including the zeroth power. -/
theorem bounded_defect (hu : ∀ n, 0 < u n) (hh : Submultiplicative u)
    (hc : 1 ≤ C) (lower : ∀ i j, u i * u j ≤ C * u (i+j)) :
    0 < hh.lim ∧ ∀ n : ℕ, hh.lim ^ n ≤ u n ∧ u n ≤ C * hh.lim ^ n := by
  have cp : 0 < C := zero_lt_one.trans_le hc
  have hs : ∀ i j, (u i / C) * (u j / C) ≤ u (i+j) / C := by
    intro i j
    field_simp
    linarith only [lower i j]
  obtain ⟨p,b⟩ := between (v:=fun n => u n / C)
    (fun i => div_pos (hu i) cp) hs hh
    (fun i => div_le_self (hu i).le hc)
  refine ⟨p,fun n => ⟨(b n).2,?_⟩⟩
  rw [mul_comm C]
  exact (div_le_iff₀ cp).mp (b n).1

lemma pow_order {x y A B : ℝ} (hy : 0 < y) (ha : 0 < A)
    (e : ∀ᶠ i : ℕ in atTop, x^i * A ≤ y^i * B) : x ≤ y := by
  by_contra! h
  have r := tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hy).mpr h)
  obtain ⟨i,l,b⟩ := (e.and (r.eventually (eventually_gt_atTop (B/A)))).exists
  rw [div_pow] at b
  have v := (div_lt_div_iff₀ ha (pow_pos hy i)).mp b
  linarith only [v,l]

/-- Two eventual power bounds force the same base. -/
theorem unique {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    {A B D E : ℝ} (ha : 0 < A) (hd : 0 < D)
    (h : ∀ᶠ n : ℕ in atTop, x^n * A ≤ u n ∧ u n ≤ x^n * B)
    (k : ∀ᶠ n : ℕ in atTop, y^n * D ≤ u n ∧ u n ≤ y^n * E) :
    x = y := by
  apply le_antisymm
  · exact pow_order (B:=E) hy ha ((h.and k).mono (fun _ t => t.1.1.trans t.2.2))
  · exact pow_order (B:=B) hx hd ((k.and h).mono (fun _ t => t.1.1.trans t.2.2))

end PowerBrackets
end
