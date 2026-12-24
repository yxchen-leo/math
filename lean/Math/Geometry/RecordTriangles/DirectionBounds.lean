module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.TableSound
public import Math.Geometry.RecordTriangles.PolygonError

/-!
# Integer enclosures for the finite sieve

The small-radius branch is exact. The other branch rounds the analytic
bounds outwards and uses only integer arithmetic in the checker.
-/

@[expose] public section
namespace LatticeTriangles.Sieve
open OMA.R_oeis_a372916_R1_H2_R1
set_option autoImplicit false
variable {p n : ℕ}

def table (p : ℕ) := if p = 1 then bits1 else if p = 5 then bits5 else bits13
def upperJ (p n : ℕ) := if n ≤ 1024 then slot (table p) n
  else (609*n*n + 1000*(18+allowance p)*n)/(1000*periodSize p)
def lowerJ (p n : ℕ) := if n ≤ 1024 then slot (table p) n
  else (607*n*n - 1000*(18+allowance p)*n)/(1000*periodSize p)

theorem checked_table (hp : Supported p) : tableCheck p (table p) = true := by
  rcases hp with rfl|rfl|rfl
  · exact check1
  · exact check5
  · exact check13

theorem analytic (hp : Supported p) (hn : 0 < n) (hu : n ≤ 5000000) :
    1000 * periodSize p * J p n ≤ 609*n*n + 1000*(18+allowance p)*n ∧
      607*n*n ≤ 1000*periodSize p*J p n + 1000*(18+allowance p)*n := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp (polygon_error hp hn hu)
  have hl := mul_le_mul_of_nonneg_left density.1 (sq_nonneg (n:ℝ))
  have hh := mul_le_mul_of_nonneg_left density.2 (sq_nonneg (n:ℝ))
  have e : (1000:ℝ) * periodSize p * J p n ≤
      609*n*n + 1000*(18+(allowance p:ℝ))*n ∧
      (607:ℝ)*n*n ≤ 1000*periodSize p*J p n + 1000*(18+(allowance p:ℝ))*n := by
    constructor <;> linarith only [h₁,h₂,hl,hh]
  exact_mod_cast e

theorem boundsJ (hp : Supported p) (hu : n ≤ 5000000) :
    lowerJ p n ≤ J p n ∧ J p n ≤ upperJ p n := by
  by_cases h : n ≤ 1024
  · rw [lowerJ,upperJ,ite_eq_left h,ite_eq_left h,slot_correct hp (checked_table hp) h]
    exact ⟨le_rfl,le_rfl⟩
  obtain ⟨h₁,h₂⟩ := analytic hp (by omega) hu
  have hq := (periods hp).1
  have hq' : 0 < 1000 * periodSize p := by positivity
  rw [lowerJ,upperJ,ite_eq_right h,ite_eq_right h,Nat.le_div_iff_mul_le hq',mul_comm (J p n)]
  exact ⟨Nat.div_le_of_le_mul (Nat.sub_le_iff_le_add.mpr h₂),h₁⟩

theorem square_envelope (hu : n ≤ 5000000) :
    1000*J 1 n ≤ 630*n*n+1500*n := by
  have hp : Supported 1 := Or.inl rfl
  by_cases h : n ≤ 1024
  · rw [← slot_correct hp (checked_table hp) h]
    exact (checked (checked_table hp) h).2 rfl
  have he := (analytic hp (by omega) hu).1
  norm_num [periodSize,allowance,width,stride] at he
  nlinarith

end LatticeTriangles.Sieve
end
