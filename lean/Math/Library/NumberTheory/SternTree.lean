module

public import Math.Library.Analysis.PowerBrackets
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.NormNum

/-!
# Growth from arbitrary initial data on the Stern tree

For the branches (x, x+y) and (x+y, y), sum x^n+y^n over all
descendants at a fixed depth. A uniform multiplicative bound gives
the same positive exponential growth for every nonnegative nonzero
initial pair, including pairs on the axes. This is a comparison by
two positive constants. Uniqueness also applies to any rate defined
by a stronger asymptotic equivalence.
-/

@[expose] public section

noncomputable section
open Filter

namespace SternTree

def row (F : ℝ → ℝ → ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, x, y => F x y
  | N+1, x, y => row F N x (x+y) + row F N (x+y) y

variable {x y u v : ℝ} {F G : ℝ → ℝ → ℝ}

lemma row_succ (F : ℝ → ℝ → ℝ) (N : ℕ) (x y : ℝ) :
    row F (N+1) x y = row F N x (x+y) + row F N (x+y) y := by rw [row]

lemma row_step (F : ℝ → ℝ → ℝ) (N : ℕ) (x y : ℝ) :
    row F (N+1) x y = row (fun a b => F a (a+b) + F (a+b) b) N x y := by
  induction N generalizing x y with
  | zero => simp [row]
  | succ N ih =>
    rw [row,ih,ih,row_succ (fun a b => F a (a+b)+F (a+b) b)]

lemma row_comp (F : ℝ → ℝ → ℝ) (M N : ℕ) (x y : ℝ) :
    row F (M+N) x y = row (row F M) N x y := by
  induction N generalizing x y with
  | zero => rfl
  | succ N ih => rw [← Nat.add_assoc,row,ih,ih,row_succ (row F M)]

lemma row_mono (h : ∀ a b, 0 < a → 0 < b → F a b ≤ G a b)
    (N : ℕ) (hx : 0 < x) (hy : 0 < y) :
    row F N x y ≤ row G N x y := by
  induction N generalizing x y with
  | zero => exact h x y hx hy
  | succ N ih =>
    rw [row,row_succ G]
    exact add_le_add (ih hx (add_pos hx hy)) (ih (add_pos hx hy) hy)

lemma row_scale (F : ℝ → ℝ → ℝ) (c : ℝ) (N : ℕ) (x y : ℝ) :
    row (fun a b => c * F a b) N x y = c * row F N x y := by
  induction N generalizing x y with
  | zero => rfl
  | succ N ih => rw [row,ih,ih,row_succ F,mul_add]

def mass (n : ℕ) := fun a b : ℝ => a^n+b^n
def total (n N : ℕ) := row (mass n) N 1 1

lemma mass_nonneg (n : ℕ) (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ mass n x y :=
  add_nonneg (pow_nonneg hx n) (pow_nonneg hy n)

lemma mass_pos (n : ℕ) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : 0 < x+y) : 0 < mass n x y := by
  rcases hx.eq_or_lt with e | p
  · exact add_pos_of_nonneg_of_pos (pow_nonneg hx n)
      (pow_pos (show 0 < y by linarith only [h,e]) n)
  · exact add_pos_of_pos_of_nonneg (pow_pos p n) (pow_nonneg hy n)

lemma row_mass_pos (n N : ℕ) (hx : 0 < x) (hy : 0 < y) : 0 < row (mass n) N x y := by
  induction N generalizing x y with
  | zero => exact add_pos (pow_pos hx _) (pow_pos hy _)
  | succ N ih =>
    rw [row]
    exact add_pos (ih hx (add_pos hx hy)) (ih (add_pos hx hy) hy)

lemma total_pos (n N : ℕ) : 0 < total n N := row_mass_pos n N zero_lt_one zero_lt_one

lemma row_comm (n N : ℕ) (x y : ℝ) : row (mass n) N x y = row (mass n) N y x := by
  induction N generalizing x y with
  | zero => exact add_comm _ _
  | succ N ih =>
    rw [row,row_succ (mass n) N,ih x (x+y),ih (x+y) y,add_comm x y,add_comm]

lemma row_homogeneous (n N : ℕ) (a x y : ℝ) :
    row (mass n) N (a*x) (a*y) = a^n * row (mass n) N x y := by
  induction N generalizing x y with
  | zero => simp only [row,mass,mul_pow,mul_add]
  | succ N ih =>
    rw [row,← mul_add,ih,ih,row_succ (mass n) N,mul_add]

lemma diagonal (n N : ℕ) (a : ℝ) : row (mass n) N a a = a^n * total n N := by
  simpa only [total,mul_one] using row_homogeneous n N a 1 1

lemma row_increasing (n N : ℕ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : x ≤ u) (hv : y ≤ v) :
    row (mass n) N x y ≤ row (mass n) N u v := by
  induction N generalizing x y u v with
  | zero => exact add_le_add (pow_le_pow_left₀ hx hu n) (pow_le_pow_left₀ hy hv n)
  | succ N ih =>
    rw [row,row_succ (mass n) N]
    exact add_le_add (ih hx (add_nonneg hx hy) hu (add_le_add hu hv))
      (ih (add_nonneg hx hy) hy (add_le_add hu hv) hv)

lemma row_add (n N : ℕ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    row (mass n) N (x+u) (y+v) ≤
      2^(n-1) * (row (mass n) N x y + row (mass n) N u v) := by
  induction N generalizing x y u v with
  | zero =>
    simp only [row,mass]
    linarith only [add_pow_le hx hu n,add_pow_le hy hv n]
  | succ N ih =>
    rw [row,row_succ (mass n) N,row_succ (mass n) N,
      show x+u+(y+v) = x+y+(u+v) by ring]
    linarith only [ih hx (add_nonneg hx hy) hu (add_nonneg hu hv),
      ih (add_nonneg hx hy) hy (add_nonneg hu hv) hv]

lemma row_upper (n N : ℕ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    row (mass n) N x y ≤ total n N * mass n x y := by
  refine (row_increasing n N hx hy (le_max_left x y) (le_max_right x y)).trans ?_
  rw [diagonal,mul_comm (total n N)]
  apply mul_le_mul_of_nonneg_right _ (total_pos n N).le
  rcases le_total x y with e | e
  · rw [max_eq_right e]
    exact le_add_of_nonneg_left (pow_nonneg hx n)
  · rw [max_eq_left e]
    exact le_add_of_nonneg_right (pow_nonneg hy n)

def defect (n : ℕ) : ℝ := 4 * 2^(n-1)

lemma defect_one (n : ℕ) : 1 ≤ defect n := by
  unfold defect
  have h : (1:ℝ) ≤ 2^(n-1) := one_le_pow₀ (by norm_num)
  linarith only [h]

lemma row_lower (n N : ℕ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    total n N * mass n x y ≤ defect n * row (mass n) N x y := by
  have a := row_add n N hx hy hy hx
  rw [add_comm y x,diagonal,row_comm n N y x] at a
  have p : x^n + y^n ≤ 2*(x+y)^n := by
    rw [two_mul]
    exact add_le_add (pow_le_pow_left₀ hx (le_add_of_nonneg_right hy) n)
      (pow_le_pow_left₀ hy (le_add_of_nonneg_left hx) n)
  change total n N * (x^n+y^n) ≤ 4 * 2^(n-1) * row (mass n) N x y
  linarith only [a,mul_le_mul_of_nonneg_left p (total_pos n N).le]

lemma submult (n : ℕ) : Submultiplicative (total n) := by
  intro M N
  have h := row_mono (F:=row (mass n) M) (G:=fun x y => total n M * mass n x y)
    (fun x y hx hy => row_upper n M hx.le hy.le) N zero_lt_one zero_lt_one
  rw [row_scale,← row_comp] at h
  exact h

lemma quasi_lower (n M N : ℕ) : total n M * total n N ≤ defect n * total n (M+N) := by
  have h := row_mono (F:=fun x y => total n M * mass n x y)
    (G:=fun x y => defect n * row (mass n) M x y)
    (fun x y hx hy => row_lower n M hx.le hy.le) N zero_lt_one zero_lt_one
  rw [row_scale,row_scale,← row_comp] at h
  exact h

/-- Common growth rate per generation, after division by the number
of descendants. The unnormalised base is twice this value. -/
def rate (n : ℕ) : ℝ := (submult n).lim / 2

lemma twice_rate (n : ℕ) : 2*rate n = (submult n).lim := by unfold rate; ring

lemma rate_pos (n : ℕ) : 0 < rate n :=
  div_pos (PowerBrackets.bounded_defect (total_pos n) (submult n)
    (defect_one n) (quasi_lower n)).1 (by norm_num)

lemma total_estimate (n N : ℕ) :
    (2*rate n)^N ≤ total n N ∧ total n N ≤ defect n * (2*rate n)^N := by
  rw [twice_rate]
  exact (PowerBrackets.bounded_defect (total_pos n) (submult n)
    (defect_one n) (quasi_lower n)).2 N

lemma root_limit (n : ℕ) :
    Tendsto (fun N : ℕ => (total n N) ^ (N : ℝ)⁻¹) atTop (nhds (2*rate n)) := by
  rw [twice_rate]
  exact (submult n).tendsto_lim (fun i => (total_pos n i).le)

theorem uniform (n N : ℕ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (2*rate n)^N * (mass n x y / defect n) ≤ row (mass n) N x y ∧
    row (mass n) N x y ≤ (2*rate n)^N * (defect n * mass n x y) := by
  have z := mass_nonneg n hx hy
  obtain ⟨a,b⟩ := total_estimate n N
  constructor
  · rw [← mul_div_assoc, div_le_iff₀ (zero_lt_one.trans_le (defect_one n)),mul_comm _ (defect n)]
    exact (mul_le_mul_of_nonneg_right a z).trans (row_lower n N hx hy)
  · exact (row_upper n N hx hy).trans
      ((mul_le_mul_of_nonneg_right b z).trans_eq (by ring))

/-- The comparison stays valid even for an initial pair on an axis. -/
theorem comparison (n : ℕ) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : 0 < x+y) :
    ∃ A B : ℝ, 0 < A ∧ ∀ N : ℕ, (2*rate n)^N * A ≤ row (mass n) N x y ∧
      row (mass n) N x y ≤ (2*rate n)^N * B :=
  ⟨_,_,div_pos (mass_pos n hx hy h) (zero_lt_one.trans_le (defect_one n)),
    fun N => uniform n N hx hy⟩

def moment (x y : ℝ) (n N : ℕ) := row (mass n) N x y / 2

def AsymptoticRate (x y : ℝ) (n : ℕ) (μ : ℝ) : Prop :=
  ∃ c : ℝ, Asymptotics.IsEquivalent atTop
    (fun N => moment x y n N / 2^N) (fun N => c*μ^N)

lemma moment_positive (n N : ℕ) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : 0 < x+y) :
    0 < moment x y n N := by
  have z := (uniform n N hx hy).1
  have p := mul_pos (pow_pos (mul_pos (by norm_num : (0:ℝ) < 2) (rate_pos n)) N)
    (div_pos (mass_pos n hx hy h) (zero_lt_one.trans_le (defect_one n)))
  exact div_pos (p.trans_le z) (by norm_num)

variable {μ : ℝ} {n : ℕ}

lemma positive_compare {u v : ℝ} (hu : 0 < u) (h : |u-v| ≤ 1/2 * |v|) :
    0 < v ∧ v/2 ≤ u ∧ u ≤ 2*v := by
  have p : 0 < v := by
    by_contra! b
    rw [abs_of_nonpos b] at h
    linarith only [hu,b,(abs_le.mp h).2]
  rw [abs_of_pos p] at h
  exact ⟨p,by linarith only [(abs_le.mp h).1],by linarith only [(abs_le.mp h).2,p]⟩

lemma growth_comparison (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 0 < x+y)
    (g : AsymptoticRate x y n μ) :
    0 < μ ∧ ∃ A B : ℝ, 0 < A ∧ ∀ᶠ N : ℕ in atTop,
      (2*μ)^N * A ≤ moment x y n N ∧
      moment x y n N ≤ (2*μ)^N * B := by
  obtain ⟨c,h⟩ := g
  unfold Asymptotics.IsEquivalent at h
  have e : ∀ᶠ i : ℕ in atTop, 0 < c*μ^i ∧
      c*μ^i / 2 ≤ moment x y n i/2^i ∧ moment x y n i/2^i ≤ 2*(c*μ^i) := by
    filter_upwards [h.def (show (0:ℝ)<1/2 by norm_num)] with i v
    apply positive_compare (div_pos (moment_positive n i hx hy hp) (by positivity))
    simpa only [Pi.sub_apply,Real.norm_eq_abs] using v
  obtain ⟨i,w⟩ := eventually_atTop.mp e
  have m := (w i le_rfl).1
  have v := (w (i+1) (by omega)).1
  rw [pow_succ,← mul_assoc] at v
  have pm : 0 < μ := pos_of_mul_pos_right v m.le
  have pc := pos_of_mul_pos_left m (pow_pos pm i).le
  refine ⟨pm,c/2,2*c,by positivity,?_⟩
  filter_upwards [e] with N f
  have l := (le_div_iff₀ (show (0:ℝ) < 2^N by positivity)).mp f.2.1
  have r := (div_le_iff₀ (show (0:ℝ) < 2^N by positivity)).mp f.2.2
  rw [mul_pow]
  constructor <;> linarith only [l,r]

theorem rate_eq (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 0 < x+y)
    (g : AsymptoticRate x y n μ) : μ = rate n := by
  obtain ⟨pm,A,B,hA,e⟩ := growth_comparison hx hy hp g
  obtain ⟨D,E,hD,w⟩ := comparison n hx hy hp
  have v : ∀ᶠ i : ℕ in atTop, (2*rate n)^i * (D/2) ≤ moment x y n i ∧
      moment x y n i ≤ (2*rate n)^i * (E/2) := by
    apply Eventually.of_forall
    intro i
    unfold moment
    constructor <;> linarith only [(w i).1,(w i).2]
  have id := PowerBrackets.unique (u:=moment x y n)
    (mul_pos (by norm_num : (0:ℝ) < 2) pm) (mul_pos (by norm_num) (rate_pos n))
    hA (div_pos hD (by norm_num)) e v
  linarith only [id]

end SternTree
end
