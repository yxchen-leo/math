module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.PolygonStep

/-!
# The quadratic quasipolynomials of the three direction polygons

The periods are 1, 6 and 15. We keep both signs of the bounded
correction separate so that evaluation uses natural numbers only.
-/

@[expose] public section
namespace LatticeTriangles.Sieve
set_option autoImplicit false

def Supported (p : ℕ) : Prop := p = 1 ∨ p = 5 ∨ p = 13

def bonus (p r : ℕ) :=
  if p = 13 ∧ (r = 3 ∨ r = 6 ∨ r = 8 ∨ r = 11) then 3 else 0

def debit (p r : ℕ) :=
  if p = 1 then 0 else if p = 5 then (if r = 1 ∨ r = 4 then 2 else 0)
  else if r = 1 ∨ r = 13 then 2 else if r = 2 ∨ r = 12 then 6
  else if r = 4 ∨ r = 10 then 5 else if r = 7 then 11 else 0

def allowance (p : ℕ) := if p = 1 then 0 else if p = 5 then 2 else 12

def exactTotal (p n : ℕ) :=
  let q := periodSize p
  (n*n+n+bonus p (n%q)-debit p (n%q))/q

variable {p n : ℕ}

theorem periods (hp : Supported p) :
    0 < periodSize p ∧ periodSize p ≤ 15 ∧ allowance p ≤ 12 := by
  rcases hp with rfl|rfl|rfl <;> decide

theorem residue_bound (hp : Supported p) (r : ℕ) :
    bonus p r ≤ allowance p ∧ debit p r ≤ allowance p := by
  rcases hp with rfl|rfl|rfl <;> norm_num [bonus,debit,allowance] <;> split_ifs <;> decide

theorem total_period (hp : Supported p) (n : ℕ) :
    total p (n+periodSize p) = total p n + 2*n + periodSize p + 1 := by
  rcases hp with rfl|rfl|rfl
  · have h := total_step 1 n
    norm_num [periodSize,stride,width,Nat.add_assoc] at *
    omega
  · have h := total_step 5 n
    have h' := total_step 5 (n+3)
    norm_num [periodSize,stride,width,Nat.add_assoc] at *
    omega
  · have h := total_step 13 n
    have h' := total_step 13 (n+5)
    have h'' := total_step 13 (n+10)
    norm_num [periodSize,stride,width,Nat.add_assoc] at *
    omega

private theorem first (hp : Supported p) (hn : n < periodSize p) :
    periodSize p * total p n + debit p n = n*n+n+bonus p n := by
  rcases hp with rfl|rfl|rfl
  · have : n = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (show n < 1 from hn))
    subst n
    decide +kernel
  · change n < 6 at hn
    interval_cases n <;> decide +kernel
  · change n < 15 at hn
    interval_cases n <;> decide +kernel

theorem total_scaled (hp : Supported p) (n : ℕ) :
    periodSize p * total p n + debit p (n % periodSize p) =
      n*n+n+bonus p (n % periodSize p) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < periodSize p
    · rw [Nat.mod_eq_of_lt h]
      exact first hp h
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (le_of_not_gt h)
    have hk := ih k (Nat.lt_add_of_pos_right (periods hp).1)
    rw [total_period hp,Nat.add_mod_right]
    calc
      _ = periodSize p * total p k + debit p (k % periodSize p) +
          periodSize p * (2*k+periodSize p+1) := by ring
      _ = _ := by rw [hk];ring

theorem exact_value (hp : Supported p) (n : ℕ) : exactTotal p n = total p n := by
  simp only [exactTotal,← total_scaled hp n,Nat.add_sub_cancel,
    Nat.mul_div_cancel_left _ (periods hp).1]

end LatticeTriangles.Sieve
end
