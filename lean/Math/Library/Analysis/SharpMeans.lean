module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# The sharp Caro–Graswald maximum at every odd index

For every natural number m and ambient length n at least m+1, sum the largest
2m+1 entries in each of the arithmetic and geometric mean matrices separately.
The sharp maximum is the larger root of X²-(m+3)X+2 = 0. The equality theorem
identifies every optimizer up to permutation, including m = 0 and m = 1.

The matrix and selection definitions adapt the statement by @cenyejinxi
in https://github.com/lefttosolve2/open-math-agents/pull/345829 (Apache-2.0).
The proposed special value for m = n-3 was recorded in
https://github.com/the-omega-institute/trureturing/issues/22748.
An independent proof of that special value by Hiphex is in
https://github.com/lefttosolve2/open-math-agents/pull/347343.

Proof by Chen Yanxi with OpenAI Codex. This version includes the equality
classification and allows the number of selected entries to vary independently
of the length of the vector.
-/

open Finset

noncomputable section
namespace SharpMeans

variable {n d : ℕ}

/-- Probability vectors of length n, with zero coordinates allowed. -/
def simplex (n : ℕ) : Set (Fin n → ℝ) :=
  {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

/-- The matrix of arithmetic means of `p`: its entry at `(i, j)` is `(p i + p j) / 2`. -/
noncomputable def arithmetic {n : ℕ} (p : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (p i + p j) / 2

/-- The matrix of geometric means of `p`: its entry at `(i, j)` is `√(p i * p j)`. -/
noncomputable def geometric {n : ℕ} (p : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => Real.sqrt (p i * p j)

/-- The sum of the `h` largest entries of `M`, counted with multiplicity over the `n ^ 2` ordered
positions: the largest value of `∑ q ∈ S, M q.1 q.2` over the sets `S` of exactly `h` positions
(a maximum over a finite family, which is nonempty when `h ≤ n ^ 2`). -/
noncomputable def topSum {n : ℕ} (h : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sSup {x : ℝ | ∃ S : Finset (Fin n × Fin n), S.card = h ∧ x = ∑ q ∈ S, M q.1 q.2}

/- Incidences of an arbitrary set of ordered pairs. -/

def hit (q : Fin n × Fin n) (i : Fin n) : ℕ :=
  (if q.1 = i then 1 else 0) + (if q.2 = i then 1 else 0)

def deg (S : Finset (Fin n × Fin n)) (i : Fin n) : ℕ :=
  ∑ q ∈ S, hit q i

lemma count_one (S : Finset (Fin n × Fin n)) (a : Fin n × Fin n) :
    (∑ q ∈ S, if q = a then 1 else 0 : ℕ) ≤ 1 := by
  rw [sum_ite_eq']
  split <;> simp

lemma deg_one (S : Finset (Fin n × Fin n)) (i : Fin n) :
    deg S i ≤ S.card + 1 := by
  have e : ∀ q : Fin n × Fin n, hit q i ≤ 1 + if q = (i,i) then 1 else 0 := by
    rintro ⟨a,b⟩
    by_cases ha : a = i <;> by_cases hb : b = i <;> simp [hit, ha, hb]
  have w := sum_le_sum (s := S) (fun q _ => e q)
  rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at w
  exact w.trans (Nat.add_le_add_left (count_one S _) _)

lemma deg_pair (S : Finset (Fin n × Fin n)) {i j : Fin n} (h : i ≠ j) :
    deg S i + deg S j ≤ S.card + 4 ∧ 2 * deg S i + deg S j ≤ 2 * S.card + 4 := by
  have e (q : Fin n × Fin n) :
      hit q i + hit q j ≤ 1 + (if q = (i,i) then 1 else 0) +
        (if q = (i,j) then 1 else 0) + (if q = (j,i) then 1 else 0) +
        (if q = (j,j) then 1 else 0) ∧
      2 * hit q i + hit q j ≤ 2 + 2 * (if q = (i,i) then 1 else 0) +
        (if q = (i,j) then 1 else 0) + (if q = (j,i) then 1 else 0) := by
    obtain ⟨a,b⟩ := q
    by_cases ha : a = i
    · subst a
      by_cases hb : b = i
      · subst b
        simp [hit, h]
      by_cases hb' : b = j <;> simp [hit, h, h.symm, hb, hb']
    by_cases ha' : a = j
    · subst a
      by_cases hb : b = i
      · subst b
        simp [hit, h, h.symm]
      by_cases hb' : b = j <;> simp [hit, h.symm, hb, hb']
    by_cases hb : b = i
    · subst b
      simp [hit, ha, ha', h]
    by_cases hb' : b = j <;> simp [hit, ha, ha', hb, hb', h.symm]
  have a := sum_le_sum (s := S) (fun q _ => (e q).1)
  have b := sum_le_sum (s := S) (fun q _ => (e q).2)
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, mul_one] at a b
  unfold deg
  have := count_one S (i,i)
  have := count_one S (i,j)
  have := count_one S (j,i)
  have := count_one S (j,j)
  omega

lemma arithmetic_identity (p : Fin n → ℝ) (S : Finset (Fin n × Fin n)) :
    2 * (∑ q ∈ S, arithmetic p q.1 q.2) = ∑ i, (deg S i : ℝ) * p i := by
  simp only [deg, Nat.cast_sum, sum_mul]
  rw [mul_sum, sum_comm (s := univ)]
  refine sum_congr rfl ?_
  intro q _
  simp [hit, add_mul, ite_mul, Finset.sum_add_distrib, arithmetic]
  ring

lemma weight_cap {p : Fin n → ℝ} (hp : p ∈ simplex n)
    (N : Fin n → ℝ) (j : Fin n) (b : ℝ) (h : ∀ i, i ≠ j → N i ≤ b) :
    (∑ i, N i * p i) ≤ N j * p j + b * (1 - p j) := by
  rw [← sum_erase_add _ _ (mem_univ j), add_comm, ← hp.2,
    ← sum_erase_eq_sub (mem_univ j), mul_sum]
  exact add_le_add le_rfl (sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_right (h i (mem_erase.mp hi).1) (hp.1 i))

lemma arithmetic_bound {p : Fin n → ℝ} (hp : p ∈ simplex n)
    (c : Fin n) (hmax : ∀ i, p i ≤ p c) (S : Finset (Fin n × Fin n)) :
    let A := ∑ q ∈ S, arithmetic p q.1 q.2
    let h : ℝ := S.card
    A ≤ 1 + (h - 1) * p c / 2 ∨ A ≤ (h + 4) / 4 ∨ A ≤ 2 + (h - 4) * p c / 2 := by
  intro A h
  obtain ⟨j, _, hj⟩ := exists_max_image univ (deg S) ⟨c, mem_univ _⟩
  let N (i : Fin n) : ℝ := deg S i
  have hA : 2 * A = ∑ i, N i * p i := arithmetic_identity p S
  have hP := hmax j
  by_cases hs : deg S j = S.card + 1
  · left
    have he : N j = h + 1 := by simp [N, h, hs]
    have he' : 1 ≤ h := by
      by_contra! ht
      have hz : S.card = 0 := by
        have : S.card < 1 := by unfold h at ht; exact_mod_cast ht
        omega
      simp [card_eq_zero.mp hz, deg] at hs
    have k := weight_cap hp N j 2 (by
      intro i hi
      have : deg S i ≤ 2 := by have := (deg_pair S (Ne.symm hi)).2; omega
      unfold N
      exact_mod_cast this)
    rw [he] at k
    linarith only [k, hA, mul_nonneg (sub_nonneg.mpr he') (sub_nonneg.mpr hP)]
  right
  have hz : N j ≤ h := by
    have : deg S j ≤ S.card := by have := deg_one S j; omega
    unfold N h
    exact_mod_cast this
  by_cases hb : 2 * N j ≤ h + 4
  · left
    have a : (∑ i, N i * p i) ≤ ∑ i, N j * p i := by
      refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_right ?_ (hp.1 i)
      unfold N
      exact_mod_cast hj i hi
    rw [← mul_sum, hp.2, mul_one] at a
    linarith
  have k := weight_cap hp N j (h + 4 - N j) (by
    intro i hi
    rw [le_sub_iff_add_le]
    unfold N h
    exact_mod_cast (deg_pair S hi).1)
  by_cases hl : p j ≤ 1/2
  · left
    linarith only [k, hA, mul_nonneg (sub_nonneg.mpr (le_of_not_ge hb)) (sub_nonneg.mpr hl)]
  right
  have w : 0 ≤ h - 4 := by linarith
  linarith only [k, hA, mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr (le_of_not_ge hl)),
    mul_nonneg w (sub_nonneg.mpr hP)]

/- Two squares control all contributions at one index outside the center. -/

lemma coordinate_bound {x y β t s r : ℝ} (hb : 0 < β) (ht : β * t = x ^ 2 / 2)
    (hs : 0 ≤ s) (hs' : s ≤ 2) (hr : 0 ≤ r) (hc : s + r ≤ β) :
    s * (x * y - t) + r * (y ^ 2 - t) ≤ β * y ^ 2 := by
  rcases le_total (y ^ 2) t with hy | hy
  · have e : x * y - t ≤ β * y ^ 2 / 2 := by
      apply le_of_mul_le_mul_left _ hb
      linarith only [ht, sq_nonneg (x - β*y)]
    have hw := mul_le_mul_of_nonneg_left e hs
    have hz := mul_le_mul_of_nonneg_right hs' (show 0 ≤ β * y ^ 2 / 2 by positivity)
    linarith only [hw, hz, mul_nonpos_of_nonneg_of_nonpos hr (sub_nonpos.mpr hy)]
  have e : x * y - y ^ 2 ≤ x ^ 2 / 4 := by linarith only [sq_nonneg (x - 2*y)]
  linarith only [ht, mul_le_mul_of_nonneg_left e hs,
    mul_le_mul_of_nonneg_right hs' (show 0 ≤ x ^ 2 / 4 by positivity),
    mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hy)]

def spoke (c : Fin n) (q : Fin n × Fin n) (i : Fin n) : ℕ :=
  (if q = (c,i) then 1 else 0) + (if q = (i,c) then 1 else 0)

lemma spoke_bounds (U : Finset (Fin n × Fin n)) (c i : Fin n) :
    (∑ q ∈ U, spoke c q i) ≤ 2 ∧ (∑ q ∈ U, spoke c q i) ≤ deg U i := by
  constructor
  · unfold spoke
    rw [sum_add_distrib]
    exact Nat.add_le_add (count_one U _) (count_one U _)
  refine sum_le_sum ?_
  rintro ⟨a,b⟩ _
  unfold spoke hit
  rw [add_comm]
  simp only [Prod.mk.injEq]
  split_ifs <;> omega

def charge (p : Fin n → ℝ) (c : Fin n) (t : ℝ) (q : Fin n × Fin n) (i : Fin n) : ℝ :=
  (hit q i : ℝ) * ((p i - t) / 2) +
  (spoke c q i : ℝ) * ((Real.sqrt (p c) * Real.sqrt (p i) - t) - (p i - t) / 2)

lemma charge_index {p : Fin n → ℝ} (hp : p ∈ simplex n) (c i : Fin n)
    {β t : ℝ} (hb : 0 < β) (ht : β * t = p c / 2)
    (U : Finset (Fin n × Fin n)) (hu : (U.card : ℝ) + 3 ≤ 2 * β) :
    (∑ q ∈ U, charge p c t q i) ≤ β * p i := by
  obtain ⟨ha, hk⟩ := spoke_bounds U c i
  let b : ℕ := ∑ q ∈ U, spoke c q i
  have a : (b : ℝ) ≤ 2 := by exact_mod_cast (show b ≤ 2 from ha)
  have h : (b : ℝ) ≤ deg U i := by exact_mod_cast (show b ≤ deg U i from hk)
  have e : (deg U i : ℝ) ≤ (U.card : ℝ) + 1 := by exact_mod_cast deg_one U i
  have z := coordinate_bound (x := Real.sqrt (p c)) (y := Real.sqrt (p i))
    (t := t) (s := b) (r := ((deg U i : ℝ) - b) / 2) hb
    (by rw [Real.sq_sqrt (hp.1 c), ht]) (by positivity) a (by linarith) (by linarith)
  rw [Real.sq_sqrt (hp.1 i)] at z
  simp only [charge, sum_add_distrib, ← sum_mul, ← Nat.cast_sum]
  change (deg U i : ℝ) * _ + (b : ℝ) * _ ≤ _
  linarith only [z]

lemma charge_pair {p : Fin n → ℝ} (hp : p ∈ simplex n) (c : Fin n)
    (t : ℝ) (q : Fin n × Fin n) (hq : q ≠ (c,c)) :
    geometric p q.1 q.2 ≤ t + ∑ i ∈ univ.erase c, charge p c t q i := by
  obtain ⟨a,b⟩ := q
  by_cases ha : a = c
  · subst a
    have hb : b ≠ c := by simpa using hq
    simp [charge, hit, spoke, geometric, Real.sqrt_mul (hp.1 c), add_mul, ite_mul,
      Finset.sum_add_distrib, hb]
  by_cases hb : b = c
  · subst b
    simp [charge, hit, spoke, geometric, Real.sqrt_mul (hp.1 a), add_mul, ite_mul,
      Finset.sum_add_distrib, ha]
    linarith
  simp [charge, hit, spoke, geometric, Real.sqrt_mul (hp.1 a), add_mul, ite_mul,
    Finset.sum_add_distrib, ha, hb]
  linarith only [sq_nonneg (Real.sqrt (p a) - Real.sqrt (p b)),
      Real.sq_sqrt (hp.1 a), Real.sq_sqrt (hp.1 b)]

lemma off_center {p : Fin n → ℝ} (hp : p ∈ simplex n) (c : Fin n)
    {β t : ℝ} (hb : 0 < β) (ht : β * t = p c / 2)
    (U : Finset (Fin n × Fin n)) (hu : (U.card : ℝ) + 3 ≤ 2 * β)
    (hc : (c,c) ∉ U) :
    (∑ q ∈ U, geometric p q.1 q.2) ≤ U.card * t + β * (1 - p c) := by
  have e := sum_le_sum (s := U) (fun q hq =>
    charge_pair hp c t q (show q ≠ (c,c) from fun h => hc (h ▸ hq)))
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_comm (s := U)] at e
  refine e.trans (add_le_add le_rfl ?_)
  rw [← hp.2, ← sum_erase_eq_sub (mem_univ c), mul_sum]
  exact sum_le_sum fun i _ => charge_index hp c i hb ht U hu

lemma with_center {p : Fin n → ℝ} (hp : p ∈ simplex n) (c : Fin n)
    (hmax : ∀ i, p i ≤ p c) (T : Finset (Fin n × Fin n)) (hn : 0 < T.card) :
    ∃ U : Finset (Fin n × Fin n), U.card + 1 = T.card ∧ (c,c) ∉ U ∧
      (∑ q ∈ T, geometric p q.1 q.2) ≤
        p c + ∑ q ∈ U, geometric p q.1 q.2 := by
  have hq : ∃ q ∈ T, (c,c) ∉ T.erase q := by
    by_cases hc : (c,c) ∈ T
    · exact ⟨(c,c), hc, notMem_erase _ _⟩
    obtain ⟨q,hq⟩ := card_pos.mp hn
    exact ⟨q, hq, fun h => hc (mem_erase.mp h).2⟩
  obtain ⟨q,hq,hc⟩ := hq
  refine ⟨T.erase q, card_erase_add_one hq, hc, ?_⟩
  rw [← add_sum_erase _ _ hq]
  refine add_le_add ?_ le_rfl
  change Real.sqrt (p q.1 * p q.2) ≤ p c
  exact (Real.sqrt_le_sqrt (mul_le_mul (hmax q.1) (hmax q.2)
    (hp.1 q.2) (hp.1 c))).trans_eq (Real.sqrt_mul_self (hp.1 c))

/- Cauchy–Schwarz on any selection and the loss after removing the central loop. -/

lemma geom_sq {p : Fin n → ℝ} (hp : p ∈ simplex n)
    (S : Finset (Fin n × Fin n)) :
    (∑ q ∈ S, geometric p q.1 q.2) ^ 2 ≤
      (S.card : ℝ) * ∑ q ∈ S, p q.1 * p q.2 := by
  have z := sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ))
    (fun q => Real.sqrt (p q.1 * p q.2))
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one,
    Real.sq_sqrt (mul_nonneg (hp.1 _) (hp.1 _))] at z
  exact z

lemma mass_sq {p : Fin n → ℝ} (hp : p ∈ simplex n)
    (S : Finset (Fin n × Fin n)) :
    ∑ q ∈ S, p q.1 * p q.2 ≤ 1 := by
  have z := sum_le_sum_of_subset_of_nonneg (f := fun q : Fin n × Fin n => p q.1 * p q.2)
    (subset_univ S) (fun q _ _ => mul_nonneg (hp.1 _) (hp.1 _))
  rw [← univ_product_univ, sum_product] at z
  simp only [← mul_sum, hp.2, mul_one] at z
  exact z

lemma geom_all {p : Fin n → ℝ} (hp : p ∈ simplex n)
    (S : Finset (Fin n × Fin n)) :
    (∑ q ∈ S, geometric p q.1 q.2) ^ 2 ≤ S.card :=
  (geom_sq hp S).trans ((mul_le_mul_of_nonneg_left (mass_sq hp S)
    (Nat.cast_nonneg S.card)).trans_eq (mul_one _))

lemma mass_without {p : Fin n → ℝ} (hp : p ∈ simplex n)
    (c : Fin n) (U : Finset (Fin n × Fin n)) (hc : (c,c) ∉ U) :
    ∑ q ∈ U, p q.1 * p q.2 ≤ 1 - p c ^ 2 := by
  have z := mass_sq hp (insert (c,c) U)
  rw [sum_insert hc] at z
  simp only at z
  linarith only [z]

/- Scalar consequences of the bounds. All cardinalities in this part are real. -/

def sharp (D : ℝ) : ℝ := (D + Real.sqrt (D ^ 2 - 8)) / 2

lemma sharp_eq {D : ℝ} (h : 3 ≤ D) : sharp D ^ 2 - D * sharp D + 2 = 0 := by
  have e := Real.sq_sqrt (show 0 ≤ D ^ 2 - 8 by nlinarith)
  unfold sharp
  linarith only [e]

lemma sharp_range {D : ℝ} (h : 5 ≤ D) : D - 1/2 ≤ sharp D ∧ sharp D ≤ D := by
  have e := Real.sq_sqrt (show 0 ≤ D ^ 2 - 8 by nlinarith)
  have a := Real.sqrt_nonneg (D ^ 2 - 8)
  have b : D - 1 ≤ Real.sqrt (D ^ 2 - 8) := by
    nlinarith [sq_nonneg (D - 1 - Real.sqrt (D ^ 2 - 8))]
  have c : Real.sqrt (D ^ 2 - 8) ≤ D := by
    nlinarith [sq_nonneg (D - Real.sqrt (D ^ 2 - 8))]
  unfold sharp
  constructor <;> linarith

lemma sharp_five : 91/20 < sharp 5 := by
  have e := Real.sq_sqrt (show (0 : ℝ) ≤ 5 ^ 2 - 8 by norm_num)
  have a := Real.sqrt_nonneg ((5 : ℝ) ^ 2 - 8)
  have h : 41/10 < Real.sqrt ((5 : ℝ)^2-8) := by
    by_contra! ht
    have w := mul_self_le_mul_self a ht
    rw [← sq, e] at w
    norm_num at w
  unfold sharp
  linarith only [h]

lemma scalar_large {D A P : ℝ} (hd : 5 ≤ D) (hP : 2/3 ≤ P)
    (hA : A ≤ 1 + (2*D-5-1)*P/2 ∨ A ≤ (2*D-5+4)/4 ∨ A ≤ 2+(2*D-5-4)*P/2) :
    A ≤ 1 + (D-3)*P := by
  have w := mul_nonneg (show 0 ≤ D-3 by linarith) (show 0 ≤ P-2/3 by linarith)
  rcases hA with z | z | z <;> linarith

lemma scalar_small {D A P : ℝ} (hd : 5 ≤ D) (hP : P ≤ 2/3)
    (hA : A ≤ 1 + (2*D-5-1)*P/2 ∨ A ≤ (2*D-5+4)/4 ∨ A ≤ 2+(2*D-5-4)*P/2) :
    A ≤ 2*D/3 - 1 := by
  have w := mul_nonneg (show 0 ≤ D-3 by linarith) (show 0 ≤ 2/3-P by linarith)
  have v := mul_nonneg (show 0 ≤ 2*D-9 by linarith) (show 0 ≤ 2/3-P by linarith)
  rcases hA with z | z | z <;> linarith

lemma six_bound {D G : ℝ} (hd : 6 ≤ D) (hG : G ^ 2 ≤ 2*D-5) :
    G ≤ sharp D - 2*D/3 + 1 := by
  have e := sharp_eq (show 3 ≤ D by linarith)
  obtain ⟨a,b⟩ := sharp_range (show 5 ≤ D by linarith)
  have w : 2 * D - 5 ≤ (sharp D - 2*D/3 + 1) ^ 2 := by
    have z := mul_nonneg (show 0 ≤ D-6 by linarith) (show 0 ≤ 4*D-6-3*sharp D by linarith)
    linarith only [e, z]
  exact le_of_sq_le_sq (hG.trans w) (by linarith)

lemma scalar_center {D P t : ℝ} (hd : 5 ≤ D) (ht : (sharp D - 1) * t = P / 2) :
    1 + (D-3)*P + (P + ((2*D-6)*t + (sharp D-1)*(1-P))) = sharp D := by
  have h := sharp_eq (show 3 ≤ D by linarith)
  have w : (sharp D - D + 1) * (sharp D - 1) = D - 3 := by linarith
  have e : (2*D-6)*t = (sharp D - D + 1)*P := by
    calc
      (2*D-6)*t = 2 * (D-3)*t := by ring
      _ = 2 * ((sharp D - D + 1) * (sharp D - 1)) * t := by rw [w]
      _ = 2 * (sharp D - D + 1) * ((sharp D - 1) * t) := by ring
      _ = _ := by rw [ht]; ring
  rw [e]
  ring

/- Rigidity in the coordinate estimate. -/

lemma coordinate_rigid {x y β t s r : ℝ} (hb : 2 < β) (ht : β*t = x^2/2)
    (htp : 0 < t) (hs : 0 ≤ s) (hs' : s ≤ 2) (hr : 0 ≤ r) (hc : s+r < β)
    (he : β*y^2 ≤ s*(x*y-t) + r*(y^2-t)) :
    (y^2 = 0 ∧ s+r = 0) ∨ (x^2 = β^2*y^2 ∧ s+r = 2) := by
  have hp : 0 < β := by linarith
  rcases eq_or_lt_of_le (sq_nonneg y) with hy | hy
  · left
    refine ⟨hy.symm, le_antisymm ?_ (add_nonneg hs hr)⟩
    have hz : y = 0 := by nlinarith
    subst y
    apply le_of_mul_le_mul_right _ htp
    linarith only [he]
  right
  have hyt : y^2 ≤ t := by
    by_contra! hlt
    have e : x*y-y^2 ≤ x^2/4 := by linarith only [sq_nonneg (x-2*y)]
    linarith only [he, ht, mul_le_mul_of_nonneg_left e hs,
      mul_le_mul_of_nonneg_right hs' (show 0 ≤ x^2/4 by positivity),
      mul_lt_mul_of_pos_right hc (sub_pos.mpr hlt)]
  have e : x*y-t ≤ β*y^2/2 := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [ht, sq_nonneg (x-β*y)]
  have hw := mul_nonpos_of_nonneg_of_nonpos hr (sub_nonpos.mpr hyt)
  have hs2 : s = 2 := by
    apply le_antisymm hs'
    by_contra! hl
    have hu := mul_lt_mul_of_pos_right hl (show 0 < β*y^2/2 by positivity)
    linarith only [hu, he, hw, mul_le_mul_of_nonneg_left e hs]
  subst s
  have e' : x*y-t = β*y^2/2 := le_antisymm e (by linarith only [he, hw])
  have hx : x = β*y := by
    have z : (x-β*y)^2 = 0 := by
      linarith only [congrArg (fun u : ℝ => β*u) e', ht]
    nlinarith
  have hx' : x^2 = β^2*y^2 := by rw [hx, mul_pow]
  have hlt : y^2 < t := by
    apply lt_of_mul_lt_mul_left _ hp.le
    linarith only [ht, hx', mul_pos (sub_pos.mpr hb) (mul_pos hp hy)]
  have hz : r = 0 := by
    by_contra hne
    have hw' := mul_neg_of_pos_of_neg (lt_of_le_of_ne hr (Ne.symm hne)) (sub_neg.mpr hlt)
    linarith only [e', he, hw']
  exact ⟨hx', by rw [hz, add_zero]⟩

def units (U : Finset (Fin n × Fin n)) (c i : Fin n) : ℝ :=
  ((deg U i : ℝ) + (∑ q ∈ U, (spoke c q i : ℝ))) / 2

lemma charge_rigid {p : Fin n → ℝ} (hp : p ∈ simplex n) (c i : Fin n)
    {β t : ℝ} (hb : 2 < β) (ht : β*t = p c/2) (htp : 0 < t)
    (U : Finset (Fin n × Fin n)) (hu : (U.card : ℝ) + 3 < 2*β)
    (he : β * p i ≤ ∑ q ∈ U, charge p c t q i) :
    (p i = 0 ∧ units U c i = 0) ∨ (p c = β^2*p i ∧ units U c i = 2) := by
  obtain ⟨ha, hk⟩ := spoke_bounds U c i
  let b : ℕ := ∑ q ∈ U, spoke c q i
  have a : (b : ℝ) ≤ 2 := by exact_mod_cast (show b ≤ 2 from ha)
  have h : (b : ℝ) ≤ deg U i := by exact_mod_cast (show b ≤ deg U i from hk)
  have e : (deg U i : ℝ) ≤ (U.card : ℝ) + 1 := by exact_mod_cast deg_one U i
  simp only [charge, sum_add_distrib, ← sum_mul, ← Nat.cast_sum] at he
  change _ ≤ (deg U i : ℝ) * _ + (b : ℝ) * _ at he
  have z := coordinate_rigid (x := Real.sqrt (p c)) (y := Real.sqrt (p i))
    (t := t) (s := b) (r := ((deg U i : ℝ)-b)/2) hb
    (by rw [Real.sq_sqrt (hp.1 c), ht]) htp (by positivity) a (by linarith) (by linarith)
    (by rw [Real.sq_sqrt (hp.1 i)]; linarith only [he])
  rw [Real.sq_sqrt (hp.1 i), Real.sq_sqrt (hp.1 c)] at z
  have hh : units U c i = (b : ℝ) + ((deg U i : ℝ)-b)/2 := by
    unfold units b
    rw [← Nat.cast_sum]
    ring
  rwa [hh]

lemma units_total (c : Fin n) (U : Finset (Fin n × Fin n)) (hc : (c,c) ∉ U) :
    (∑ i ∈ univ.erase c, units U c i) = U.card := by
  have h (q : Fin n × Fin n) (hq : q ∈ U) :
      (∑ i ∈ univ.erase c, ((hit q i : ℝ) + (spoke c q i : ℝ))/2) = 1 := by
    obtain ⟨a,b⟩ := q
    by_cases ha : a = c
    · subst a
      have hb : b ≠ c := by rintro rfl; contradiction
      simp only [div_eq_mul_inv, ← sum_mul]
      simp [hit, spoke, Finset.sum_add_distrib, hb]
      norm_num
    by_cases hb : b = c
    · subst b
      simp only [div_eq_mul_inv, ← sum_mul]
      simp [hit, spoke, Finset.sum_add_distrib, ha]
      norm_num
    simp only [div_eq_mul_inv, ← sum_mul]
    simp [hit, spoke, Finset.sum_add_distrib, ha, hb]
    norm_num
  simp only [units, deg, Nat.cast_sum, ← sum_add_distrib, div_eq_mul_inv, sum_mul]
  rw [sum_comm]
  simp only [div_eq_mul_inv] at h
  exact (sum_congr rfl h).trans (by simp)

lemma all_tight {p : Fin n → ℝ} (hp : p ∈ simplex n) (c : Fin n)
    {β t : ℝ} (hb : 2 < β) (ht : β*t = p c/2) (htp : 0 < t)
    (U : Finset (Fin n × Fin n)) (hu : (U.card : ℝ) + 3 < 2*β)
    (hc : (c,c) ∉ U)
    (he : U.card*t + β*(1-p c) ≤ ∑ q ∈ U, geometric p q.1 q.2) :
    ∀ i ∈ univ.erase c, (p i = 0 ∧ units U c i = 0) ∨
      (p c = β^2*p i ∧ units U c i = 2) := by
  have e := sum_le_sum (s := U) (fun q hq =>
    charge_pair hp c t q (show q ≠ (c,c) from fun h => hc (h ▸ hq)))
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_comm (s := U)] at e
  have w : ∀ i ∈ univ.erase c, (∑ q ∈ U, charge p c t q i) ≤ β*p i :=
    fun i _ => charge_index hp c i (by linarith : 0 < β) ht U hu.le
  have a : (∑ i ∈ univ.erase c, ∑ q ∈ U, charge p c t q i) =
      ∑ i ∈ univ.erase c, β * p i := by
    apply le_antisymm (sum_le_sum w)
    rw [← mul_sum, sum_erase_eq_sub (mem_univ c), hp.2]
    exact le_of_add_le_add_left (he.trans e)
  intro i hi
  exact charge_rigid hp c i hb ht htp U hu ((sum_eq_sum_iff_of_le w).mp a i hi).symm.le

def starWeights (c : Fin n) (L : Finset (Fin n)) (b : ℝ) (i : Fin n) : ℝ :=
  (if i = c then b^2 / (b^2+L.card) else 0) +
  (if i ∈ L then 1 / (b^2+L.card) else 0)

lemma identify_weights {p : Fin n → ℝ} (hp : p ∈ simplex n) (c : Fin n)
    (hc : 0 < p c) {β : ℝ} (hb : 0 < β) (U : Finset (Fin n × Fin n))
    (hU : U.card = 2*(d-3)) (hn : (c,c) ∉ U)
    (ht : ∀ i ∈ univ.erase c, (p i = 0 ∧ units U c i = 0) ∨
      (p c = β^2*p i ∧ units U c i = 2)) :
    ∃ L : Finset (Fin n), c ∉ L ∧ L.card = d-3 ∧ p = starWeights c L β := by
  classical
  let L := (univ.erase c).filter fun i => p i ≠ 0
  have hout : c ∉ L := fun h => (notMem_erase _ _) (mem_filter.mp h).1
  have hu (i : Fin n) (hi : i ∈ univ.erase c) :
      units U c i = if p i ≠ 0 then 2 else 0 := by
    rcases ht i hi with ⟨a,b⟩ | ⟨a,b⟩
    · simp [a,b]
    · have ha : p i ≠ 0 := by
        intro h
        rw [h,mul_zero] at a
        exact hc.ne' a
      simp [ha,b]
  have hL : L.card = d-3 := by
    have z := units_total c U hn
    rw [sum_congr rfl hu, ← sum_filter, sum_const, nsmul_eq_mul] at z
    have w : (L.card : ℝ) * 2 = U.card := z
    have q : L.card * 2 = U.card := by exact_mod_cast w
    omega
  have he (i : Fin n) (hi : i ∈ L) : p c = β^2*p i := by
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    exact ((ht i hi).resolve_left fun h => hi' h.1).1
  have hw : 0 < β^2 + L.card := by positivity
  have w : p c = β^2 / (β^2 + L.card) := by
    have z : ∑ i ∈ L, p i = 1 - p c := by
      rw [← hp.2, ← sum_erase_eq_sub (mem_univ c)]
      refine sum_subset (filter_subset _ _) ?_
      intro i hi h
      by_contra hi'
      exact h (mem_filter.mpr ⟨hi,hi'⟩)
    have e : ∑ _i ∈ L, p c = ∑ i ∈ L, β^2 * p i := sum_congr rfl he
    rw [sum_const, nsmul_eq_mul, ← mul_sum, z] at e
    rw [eq_div_iff hw.ne']
    linarith only [e]
  refine ⟨L,hout,hL,?_⟩
  funext i
  by_cases hi : i = c
  · subst i; simpa [starWeights,hout] using w
  by_cases hil : i ∈ L
  · simp only [starWeights, ite_eq_right hi, ite_eq_left hil, zero_add]
    apply mul_left_cancel₀ (show β^2 ≠ 0 by positivity)
    rw [← he i hil, w]
    ring
  have hz : p i = 0 := by
    by_contra h
    exact hil (mem_filter.mpr ⟨mem_erase.mpr ⟨hi,mem_univ _⟩,h⟩)
  simp [starWeights, hi, hil, hz]

lemma scalar_small_strict {D A P : ℝ} (hd : 5 ≤ D) (hP : P < 2/3)
    (hA : A ≤ 1 + (2*D-5-1)*P/2 ∨ A ≤ (2*D-5+4)/4 ∨ A ≤ 2+(2*D-5-4)*P/2) :
    A < 2*D/3 - 1 := by
  have w := mul_pos (show 0 < D-3 by linarith) (show 0 < 2/3-P by linarith)
  have v := mul_pos (show 0 < 2*D-9 by linarith) (show 0 < 2/3-P by linarith)
  rcases hA with z | z | z <;> linarith

lemma five_strict {A G P E : ℝ} (hP : P ≤ 2/3)
    (hA : A ≤ 1 + (2*5-5-1)*P/2 ∨ A ≤ (2*5-5+4)/4 ∨ A ≤ 2+(2*5-5-4)*P/2)
    (hG : G ^ 2 ≤ 2*5-5) (hE : E ^ 2 ≤ 4*(1-P^2)) (h : G ≤ P + E) :
    A + G < sharp 5 := by
  have hn := sharp_five
  rcases le_total P (3/5) with hp | hp
  · have hA' : A ≤ 23/10 := by rcases hA with z | z | z <;> linarith
    have hG' : G ≤ 9/4 := by
      apply le_of_sq_le_sq _ (by norm_num)
      exact hG.trans (by norm_num)
    linarith
  have hA' := scalar_small (D := 5) (by norm_num) hP hA
  have hw : E ≤ 11/5-P := by
    apply le_of_sq_le_sq _ (by linarith)
    refine hE.trans ?_
    have z := mul_nonneg (show 0 ≤ 5*P-3 by linarith) (show 0 ≤ 25*P-7 by linarith)
    linarith only [z]
  linarith

lemma sharp_strict {D : ℝ} (h : 5 ≤ D) : D - 1/2 < sharp D := by
  have e := Real.sq_sqrt (show 0 ≤ D^2-8 by nlinarith)
  have h' : D - 1 < Real.sqrt (D^2-8) := by
    by_contra! z
    have w := mul_self_le_mul_self (Real.sqrt_nonneg _) z
    rw [← sq,e] at w
    linarith
  unfold sharp
  linarith

lemma selected_classify {p : Fin n → ℝ} (hp : p ∈ simplex n)
    (hd : 5 ≤ d) (S T : Finset (Fin n × Fin n))
    (hS : S.card = 2*d-5) (hT : T.card = 2*d-5) :
    let M := (∑ q ∈ S, arithmetic p q.1 q.2) + (∑ q ∈ T, geometric p q.1 q.2)
    M ≤ sharp d ∧ (sharp d ≤ M → ∃ c, ∃ L : Finset (Fin n), c ∉ L ∧
      L.card = d-3 ∧ p = starWeights c L (sharp d - 1)) := by
  intro M
  obtain ⟨q,_⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  have hn : (univ : Finset (Fin n)).Nonempty := ⟨q.1, mem_univ _⟩
  obtain ⟨c, _, hmax⟩ := exists_max_image univ p hn
  have hm : ∀ i, p i ≤ p c := fun i => hmax i (mem_univ i)
  have hD : 5 ≤ (d : ℝ) := by exact_mod_cast hd
  have hSr : (S.card : ℝ) = 2*d-5 := by rw [hS, Nat.cast_sub (by omega)]; push_cast; rfl
  have hTr : (T.card : ℝ) = 2*d-5 := by rw [hT, Nat.cast_sub (by omega)]; push_cast; rfl
  have hA := arithmetic_bound hp c hm S
  dsimp only at hA
  rw [hSr] at hA
  obtain ⟨U,hU,hc,h⟩ := with_center hp c hm T (by omega)
  have hUr : (U.card : ℝ) = 2*d-6 := by
    rw [← hU, Nat.cast_add, Nat.cast_one] at hTr
    linarith
  by_cases hP : 2/3 ≤ p c
  · have r := sharp_strict hD
    have hb : 2 < sharp d - 1 := by linarith
    have hb' : 0 < sharp d - 1 := by linarith
    let t : ℝ := (p c / 2) / (sharp d - 1)
    have ht : (sharp d - 1) * t = p c / 2 := mul_div_cancel₀ _ hb'.ne'
    have hu : (U.card : ℝ) + 3 < 2 * (sharp d-1) := by linarith
    have hG := off_center hp c hb' ht U hu.le hc
    rw [hUr] at hG
    have ha := scalar_large hD hP hA
    constructor
    · exact (add_le_add ha (h.trans (add_le_add le_rfl hG))).trans_eq (scalar_center hD ht)
    intro he
    have hpc : 0 < p c := by linarith
    have ht' : 0 < t := by unfold t; positivity
    refine ⟨c,identify_weights hp c hpc hb' U (by omega) hc (all_tight hp c hb ht ht' U hu hc ?_)⟩
    unfold M at he
    rw [hUr]
    linarith only [he, ha, h, scalar_center hD ht]
  have hlt : M < sharp d := by
    have hpc := lt_of_not_ge hP
    unfold M
    have hG := geom_all hp T
    rw [hTr] at hG
    by_cases hd6 : 6 ≤ d
    · have a := scalar_small_strict hD hpc hA
      have b := six_bound (by exact_mod_cast hd6 : (6 : ℝ) ≤ d) hG
      linarith only [a,b]
    have e : (d : ℝ) = 5 := by exact_mod_cast (show d = 5 by omega)
    rw [e] at hA hG hUr ⊢
    have hE := geom_sq hp U
    rw [hUr, show (2*5-6 : ℝ) = 4 by norm_num] at hE
    exact five_strict hpc.le hA hG (hE.trans (mul_le_mul_of_nonneg_left
      (mass_without hp c U hc) (by norm_num))) h
  exact ⟨hlt.le, fun h => (hlt.not_ge h).elim⟩

/- Attainment at a weighted star and passage to the two independent maxima. -/

def star (c : Fin n) (L : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  insert (c,c) (({c} ×ˢ L) ∪ (L ×ˢ {c}))

lemma star_disjoint {c : Fin n} {L : Finset (Fin n)} (h : c ∉ L) :
    Disjoint ({c} ×ˢ L) (L ×ˢ {c}) := by
  rw [disjoint_left]
  intro q ha hb
  have he := mem_singleton.mp (mem_product.mp ha).1
  exact h (he ▸ (mem_product.mp hb).1)

lemma star_card {c : Fin n} {L : Finset (Fin n)} (h : c ∉ L) :
    (star c L).card = 2 * L.card + 1 := by
  rw [star, card_insert_of_notMem (by simp [h]), card_union_of_disjoint (star_disjoint h)]
  simp [two_mul]

lemma star_sum {c : Fin n} {L : Finset (Fin n)} (h : c ∉ L)
    (f : Fin n × Fin n → ℝ) (b : ℝ)
    (ef : ∀ i ∈ L, f (c,i) + f (i,c) = b) :
    (∑ q ∈ star c L, f q) = f (c,c) + L.card * b := by
  rw [star, sum_insert (by simp [h]), sum_union (star_disjoint h),
    sum_product, sum_product, sum_singleton]
  simp only [sum_singleton, ← sum_add_distrib, ← nsmul_eq_mul, ← sum_const]
  exact congrArg _ (sum_congr rfl ef)

lemma top_attained (M : Matrix (Fin n) (Fin n) ℝ)
    {h : ℕ} {U : Finset (Fin n × Fin n)} (hU : U.card = h) :
    ∃ S : Finset (Fin n × Fin n), S.card = h ∧ topSum h M = (∑ q ∈ S, M q.1 q.2) ∧
      (∑ q ∈ U, M q.1 q.2) ≤ topSum h M := by
  let F (S : Finset (Fin n × Fin n)) := ∑ q ∈ S, M q.1 q.2
  have hu : U ∈ univ.powersetCard h := mem_powersetCard.mpr ⟨subset_univ _, hU⟩
  obtain ⟨S, hs, hf⟩ := exists_max_image _ F ⟨U, hu⟩
  have e := (mem_powersetCard.mp hs).2
  have w : IsGreatest {x : ℝ | ∃ V : Finset (Fin n × Fin n), V.card = h ∧ x = F V}
      (F S) := by
    refine ⟨⟨S, e, rfl⟩, ?_⟩
    rintro _ ⟨V,hV,rfl⟩
    exact hf V (mem_powersetCard.mpr ⟨subset_univ _, hV⟩)
  have a : topSum h M = F S := w.csSup_eq
  exact ⟨S, e, a, (hf U hu).trans_eq a.symm⟩

/- The two shortest odd selections. -/

lemma one_selected {p : Fin n → ℝ} (hp : p ∈ simplex n)
    (S T : Finset (Fin n × Fin n)) (hs : S.card = 1) (ht : T.card = 1) :
    let M := (∑ q ∈ S, arithmetic p q.1 q.2) + (∑ q ∈ T, geometric p q.1 q.2)
    M ≤ sharp 3 ∧ (sharp 3 ≤ M → ∃ c, ∃ L : Finset (Fin n), c ∉ L ∧
      L.card = 0 ∧ p = starWeights c L (sharp 3 - 1)) := by
  intro M
  obtain ⟨q, _⟩ := card_pos.mp (show S.card > 0 by omega)
  obtain ⟨c,_,hmax⟩ := exists_max_image univ p ⟨q.1,mem_univ _⟩
  have hm : ∀ i, p i ≤ p c := fun i => hmax i (mem_univ _)
  have hpc : p c ≤ 1 := (single_le_sum (s := univ) (fun i _ => hp.1 i)
    (mem_univ c)).trans_eq hp.2
  have ha : (∑ q ∈ S, arithmetic p q.1 q.2) ≤ p c := by
    have h := sum_le_card_nsmul S (fun q => arithmetic p q.1 q.2) (p c)
      (fun q _ => by
        change (p q.1 + p q.2)/2 ≤ p c
        linarith [hm q.1,hm q.2])
    simpa [hs] using h
  obtain ⟨U,hU,_,hg⟩ := with_center hp c hm T (by omega)
  have hz : U = ∅ := card_eq_zero.mp (by omega)
  simp [hz] at hg
  have he : sharp 3 = 2 := by
    unfold sharp
    rw [show (3:ℝ)^2-8 = 1 by norm_num, Real.sqrt_one]
    norm_num
  have hw : M ≤ p c + p c := add_le_add ha hg
  refine ⟨by linarith, fun heq => ⟨c,∅,by simp,rfl,?_⟩⟩
  have ec : p c = 1 := by linarith
  have eu : ∑ i ∈ univ.erase c, p i = 0 := by rw [sum_erase_eq_sub (mem_univ c), hp.2, ec, sub_self]
  funext i
  by_cases hi : i = c
  · subst i; norm_num [starWeights,he,ec]
  have ez := (sum_eq_zero_iff_of_nonneg (fun i _ => hp.1 i)).mp eu i
    (mem_erase.mpr ⟨hi,mem_univ _⟩)
  simp [ez,starWeights,hi]

lemma arithmetic_three {p : Fin n → ℝ} (hp : p ∈ simplex n) (c : Fin n)
    (hmax : ∀ i, p i ≤ p c) (S : Finset (Fin n × Fin n)) (hs : S.card = 3) :
    let A := ∑ q ∈ S, arithmetic p q.1 q.2
    A ≤ 1+p c ∨ A ≤ 3/2 := by
  intro A
  let N (i : Fin n) : ℝ := deg S i
  have hA : 2*A = ∑ i, N i * p i := arithmetic_identity p S
  by_cases h : ∀ i, deg S i ≤ 3
  · right
    have e : (∑ i, N i * p i) ≤ ∑ i, 3 * p i := by
      refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (hp.1 i)
      unfold N
      exact_mod_cast h i
    rw [← mul_sum, hp.2] at e
    linarith
  left
  push Not at h
  obtain ⟨j,hj⟩ := h
  have k := weight_cap hp N j 2 (by
    intro i hi
    have : deg S i ≤ 2 := by have := (deg_pair S (Ne.symm hi)).2; omega
    unfold N
    exact_mod_cast this)
  have e : N j = 4 := by
    have : deg S j = 4 := by have := deg_one S j; omega
    simp [N,this]
  rw [e] at k
  linarith only [k,hA,hmax j]

lemma scalar_three {P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) (h : P + Q ≤ 1) :
    1 + P + (P + 2*Real.sqrt (P*Q)) ≤ sharp 4 ∧
    (sharp 4 ≤ 1 + P + (P + 2*Real.sqrt (P*Q)) →
      P+Q = 1 ∧ P = (sharp 4-1)^2 * Q) := by
  let b := sharp 4-1
  have hb : 2 < b := by
    have e := Real.sqrt_nonneg ((4:ℝ)^2-8)
    have t := Real.sq_sqrt (show 0 ≤ (4:ℝ)^2-8 by norm_num)
    have w : 2 < Real.sqrt ((4:ℝ)^2-8) := by
      by_contra! ht
      have z := mul_self_le_mul_self e ht
      rw [← sq,t] at z
      norm_num at z
    unfold b sharp
    norm_num at w ⊢
    linarith only [w]
  have e : b^2 = 2*b+1 := by
    unfold b sharp
    norm_num
    linarith only [Real.sq_sqrt (show 0 ≤ (8:ℝ) by norm_num)]
  have hb' : 0 < b := by linarith
  have he : b*(sharp 4-(1 + P + (P + 2*Real.sqrt (P*Q)))) =
      (Real.sqrt P - b*Real.sqrt Q)^2 + b^2 * (1-P-Q) := by
    rw [Real.sqrt_mul hP, show sharp 4 = b+1 by unfold b; ring]
    linarith only [Real.sq_sqrt hP,congrArg (fun v => b^2*v) (Real.sq_sqrt hQ),
      congrArg (fun v => v*P) e]
  have ha := sq_nonneg (Real.sqrt P - b*Real.sqrt Q)
  have hc : 0 ≤ b^2 * (1-P-Q) := mul_nonneg (sq_nonneg b) (by linarith)
  constructor
  · apply le_of_mul_le_mul_left _ hb'
    linarith only [ha,hc,he]
  intro hz
  have hneg := mul_nonpos_of_nonneg_of_nonpos hb'.le (sub_nonpos.mpr hz)
  have hw : 1-P-Q = 0 := by
    apply (mul_eq_zero.mp (show b^2 * (1-P-Q) = 0 by linarith only [he,ha,hc,hneg])).resolve_left
    positivity
  have hy : Real.sqrt P = b*Real.sqrt Q := by nlinarith only [ha,hc,he,hneg]
  exact ⟨by linarith only [hw], by rw [← Real.sq_sqrt hP, hy, mul_pow, Real.sq_sqrt hQ]⟩

lemma three_selected {p : Fin n → ℝ} (hp : p ∈ simplex n) (hn : 2 ≤ n)
    (S T : Finset (Fin n × Fin n)) (hs : S.card = 3) (ht : T.card = 3) :
    let M := (∑ q ∈ S, arithmetic p q.1 q.2) + (∑ q ∈ T, geometric p q.1 q.2)
    M ≤ sharp 4 ∧ (sharp 4 ≤ M → ∃ c, ∃ L : Finset (Fin n), c ∉ L ∧
      L.card = 1 ∧ p = starWeights c L (sharp 4 - 1)) := by
  intro M
  have hn' : (univ : Finset (Fin n)).Nonempty := ⟨⟨0,by omega⟩,mem_univ _⟩
  obtain ⟨c,_,hmax⟩ := exists_max_image univ p hn'
  have hm : ∀ i, p i ≤ p c := fun i => hmax i (mem_univ _)
  rcases arithmetic_three hp c hm S hs with ha | ha
  case inr =>
    have hg := geom_all hp T
    rw [ht, Nat.cast_ofNat] at hg
    have hw : (∑ q ∈ T, geometric p q.1 q.2) ≤ 7/4 := by
      exact le_of_sq_le_sq (hg.trans (by norm_num)) (by norm_num)
    have hr : 13/4 < sharp 4 := by
      have h : (5:ℝ)/2 < Real.sqrt 8 := by
        by_contra! hz
        have k := mul_self_le_mul_self (Real.sqrt_nonneg _) hz
        rw [← sq,Real.sq_sqrt (by norm_num)] at k
        norm_num at k
      norm_num [sharp]
      linarith only [h]
    have hh : M < sharp 4 := by unfold M; linarith only [ha, hw, hr]
    exact ⟨hh.le,fun e => (hh.not_ge e).elim⟩
  obtain ⟨z,hz,hm'⟩ := exists_max_image (univ.erase c) p (by
    rw [← card_pos,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    omega)
  have he : (∑ i ∈ univ.erase c, p i) = 1-p c := by
    rw [sum_erase_eq_sub (mem_univ c), hp.2]
  have hz' : p c + p z ≤ 1 := by
    have w := (single_le_sum (fun i _ => hp.1 i) hz).trans_eq he
    linarith
  obtain ⟨U,hU,hc,h⟩ := with_center hp c hm T (by omega)
  have hu : U.card = 2 := by omega
  have hu' (i : Fin n) (hi : i ≠ c) : p i ≤ p z := hm' i (mem_erase.mpr ⟨hi,mem_univ i⟩)
  have hg : (∑ q ∈ U, geometric p q.1 q.2) ≤ 2*Real.sqrt (p c*p z) := by
    have hq (q : Fin n × Fin n) (hq : q ∈ U) :
        geometric p q.1 q.2 ≤ Real.sqrt (p c*p z) := by
      obtain ⟨a,b⟩ := q
      change Real.sqrt (p a * p b) ≤ _
      apply Real.sqrt_le_sqrt
      by_cases hb : b = c
      · subst b
        have hne : a ≠ c := by rintro rfl; contradiction
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (hu' _ hne) (hp.1 c)
      exact mul_le_mul (hm a) (hu' _ hb) (hp.1 b) (hp.1 c)
    simpa only [hu,nsmul_eq_mul,Nat.cast_ofNat] using sum_le_card_nsmul U _ _ hq
  have h' := add_le_add ha (h.trans (add_le_add le_rfl hg))
  obtain ⟨hw,eq⟩ := scalar_three (hp.1 c) (hp.1 z) hz'
  refine ⟨h'.trans hw, ?_⟩
  intro hM
  obtain ⟨h1,h2⟩ := eq (hM.trans h')
  have nz := (mem_erase.mp hz).1
  refine ⟨c,{z},by simp [Ne.symm nz],card_singleton _,?_⟩
  let b := sharp 4 - 1
  have hez : p z = 1/(b^2+1) := by
    rw [eq_div_iff (by positivity : b^2+1 ≠ 0)]
    unfold b
    linarith
  funext i
  by_cases hci : i = c
  · subst i
    simp [starWeights, Ne.symm nz, h2, hez]
    unfold b
    ring
  by_cases hzi : i = z
  · subst i
    simpa [starWeights,nz,b] using hez
  have zero : ∑ j ∈ (univ.erase c).erase z, p j = 0 := by
    rw [sum_erase_eq_sub hz, he]
    linarith
  have hzero := (sum_eq_zero_iff_of_nonneg (fun j _ => hp.1 j)).mp zero i
    (mem_erase.mpr ⟨hzi,mem_erase.mpr ⟨hci,mem_univ i⟩⟩)
  simp [starWeights,hci,hzi,hzero]

lemma all_selected {p : Fin n → ℝ} (hp : p ∈ simplex n)
    (hd : 3 ≤ d) (hn : d-2 ≤ n) (S T : Finset (Fin n × Fin n))
    (hS : S.card = 2*d-5) (hT : T.card = 2*d-5) :
    let M := (∑ q ∈ S, arithmetic p q.1 q.2) + (∑ q ∈ T, geometric p q.1 q.2)
    M ≤ sharp d ∧ (sharp d ≤ M → ∃ c, ∃ L : Finset (Fin n), c ∉ L ∧
      L.card = d-3 ∧ p = starWeights c L (sharp d - 1)) := by
  intro M
  by_cases hh : 5 ≤ d
  · exact selected_classify hp hh S T hS hT
  rcases (show d = 3 ∨ d = 4 by omega) with rfl | rfl
  · exact one_selected hp S T (by omega) (by omega)
  · exact three_selected hp (by omega) S T (by omega) (by omega)

lemma upper {p : Fin n → ℝ} (hp : p ∈ simplex n) (hd : 3 ≤ d) (hn : d-2 ≤ n)
    {U : Finset (Fin n × Fin n)} (hU : U.card = 2*d-5) :
    topSum (2*d-5) (arithmetic p) + topSum (2*d-5) (geometric p) ≤ sharp d := by
  obtain ⟨S,hS,e,_⟩ := top_attained (arithmetic p) hU
  obtain ⟨T,hT,f,_⟩ := top_attained (geometric p) hU
  rw [e,f]
  exact (all_selected hp hd hn S T hS hT).1

lemma star_value {p : Fin n → ℝ} {c : Fin n} {L : Finset (Fin n)} (hc : c ∉ L)
    {b W : ℝ} (hb : 0 ≤ b) (hw : 0 < W) (hp : p c = b^2/W) (hq : ∀ i ∈ L, p i = 1/W) :
    (∑ q ∈ star c L, arithmetic p q.1 q.2) +
      (∑ q ∈ star c L, geometric p q.1 q.2) =
    ((L.card + 2 : ℝ)*b^2 + 2*L.card*b + L.card) / W := by
  have e := star_sum hc (fun q => arithmetic p q.1 q.2) (b^2/W+1/W) (by
    intro i hi
    simp [arithmetic, hp, hq i hi]
    ring)
  have f := star_sum hc (fun q => geometric p q.1 q.2) (2*b/W) (by
    intro i hi
    have z : Real.sqrt (b^2/W * (1/W)) = b/W := by
      rw [show b^2/W * (1/W) = (b/W)^2 by ring, Real.sqrt_sq (by positivity)]
    simp only [geometric, Matrix.of_apply, hp, hq i hi]
    rw [mul_comm (1/W), z]
    ring)
  rw [e, f]
  simp only [arithmetic, geometric, Matrix.of_apply, hp,
    Real.sqrt_mul_self (show 0 ≤ b^2/W by positivity)]
  ring

lemma value_eq {D : ℝ} (hd : 3 ≤ D) :
    let b := sharp D - 1
    ((D-3+2)*b^2 + 2*(D-3)*b + (D-3)) / (b^2 + (D-3)) = sharp D := by
  intro b
  have hm : 0 ≤ D-3 := by linarith
  have hb : 0 < b := by unfold b sharp; linarith [Real.sqrt_nonneg (D^2-8)]
  rw [div_eq_iff (show b^2 + (D-3) ≠ 0 by positivity)]
  have e := sharp_eq hd
  unfold b
  linarith only [e, congrArg (fun z : ℝ => z * sharp D) e]

lemma weights_optimal (hd : 3 ≤ d) (hn : d-2 ≤ n) (c : Fin n) (L : Finset (Fin n))
    (hc : c ∉ L) (hL : L.card = d-3) :
    let p := starWeights c L (sharp d - 1)
    p ∈ simplex n ∧ sharp d =
      topSum (2*d-5) (arithmetic p) + topSum (2*d-5) (geometric p) := by
  have hD : 3 ≤ (d : ℝ) := by exact_mod_cast hd
  have hM : (L.card : ℝ) = (d : ℝ)-3 := by rw [hL, Nat.cast_sub (by omega)]; norm_num
  let b := sharp d - 1
  have hb : 0 < b := by unfold b sharp; linarith [Real.sqrt_nonneg ((d:ℝ)^2-8)]
  let W : ℝ := b ^ 2 + L.card
  have hw : 0 < W := by unfold W; positivity
  let p (i : Fin n) : ℝ :=
    (if i = c then b^2/W else 0) + (if i ∈ L then 1/W else 0)
  have he : p c = b^2/W := by simp [p, hc]
  have hf : ∀ i ∈ L, p i = 1/W := by
    intro i hi
    have hh : i ≠ c := fun h => hc (h ▸ hi)
    simp [p, hi, hh]
  have hp : p ∈ simplex n := by
    constructor
    · intro i
      unfold p
      split_ifs <;> positivity
    simp only [p, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, sum_ite_mem,
      univ_inter, sum_const, nsmul_eq_mul]
    field_simp
    unfold W
    ring
  have hU : (star c L).card = 2*d-5 := by rw [star_card hc]; omega
  refine ⟨hp, le_antisymm ?_ (upper hp hd hn hU)⟩
  obtain ⟨_,_,_,a⟩ := top_attained (arithmetic p) hU
  obtain ⟨_,_,_,g⟩ := top_attained (geometric p) hU
  apply le_trans _ (add_le_add a g)
  rw [star_value hc hb.le hw he hf]
  unfold W
  rw [hM]
  exact le_of_eq (value_eq hD).symm

/-- Classification without any assumption that the two maximizers use the same entries. -/
theorem equality_iff (hd : 3 ≤ d) (hn : d-2 ≤ n) (p : Fin n → ℝ) :
    (p ∈ simplex n ∧ topSum (2*d-5) (arithmetic p) + topSum (2*d-5) (geometric p) = sharp d) ↔
    ∃ c, ∃ L : Finset (Fin n), c ∉ L ∧ L.card = d-3 ∧ p = starWeights c L (sharp d-1) := by
  constructor
  · rintro ⟨hp,he⟩
    let c : Fin n := ⟨0, by omega⟩
    have hh : d-3 ≤ (univ.erase c).card := by
      rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
      omega
    obtain ⟨L,hl,hL⟩ := exists_subset_card_eq hh
    have hc : c ∉ L := fun h => (notMem_erase _ _) (hl h)
    have hU : (star c L).card = 2*d-5 := by rw [star_card hc]; omega
    obtain ⟨S,hS,e,_⟩ := top_attained (arithmetic p) hU
    obtain ⟨T,hT,f,_⟩ := top_attained (geometric p) hU
    rw [e,f] at he
    exact (all_selected hp hd hn S T hS hT).2 he.symm.le
  · rintro ⟨c,L,hc,hL,rfl⟩
    have z := weights_optimal hd hn c L hc hL
    exact ⟨z.1,z.2.symm⟩

/-- A maximum for every positive odd index. Here d is a numerical parameter.
The length n of the probability vector only needs to allow a central index and d-3 leaves. -/
theorem odd_max (hd : 3 ≤ d) (hn : d-2 ≤ n) :
    IsGreatest
      {x : ℝ | ∃ p ∈ simplex n,
        x = topSum (2*d-5) (arithmetic p) + topSum (2*d-5) (geometric p)}
      (sharp d) := by
  let c : Fin n := ⟨0, by omega⟩
  have hh : d-3 ≤ (univ.erase c).card := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    omega
  obtain ⟨L,hl,hL⟩ := exists_subset_card_eq hh
  have hc : c ∉ L := fun h => (notMem_erase _ _) (hl h)
  have hstar := weights_optimal hd hn c L hc hL
  refine ⟨⟨_, hstar.1, hstar.2⟩, ?_⟩
  rintro _ ⟨p,hp,rfl⟩
  exact upper (U := star c L) hp hd hn (by rw [star_card hc]; omega)

/-- A parameterization by the number of leaves m. The selection size is 2m+1. -/
theorem odd_top_sum {m : ℕ} (hn : m+1 ≤ n) :
    IsGreatest
      {x : ℝ | ∃ p ∈ simplex n,
        x = topSum (2*m+1) (arithmetic p) + topSum (2*m+1) (geometric p)}
      (sharp ((m : ℝ)+3)) := by
  have e := odd_max (n := n) (d := m+3) (by omega) (by omega)
  rw [show 2*(m+3)-5 = 2*m+1 by omega, Nat.cast_add, Nat.cast_ofNat] at e
  exact e

/-- All maximizers consist of a central weight, m equal positive leaves and zeros elsewhere. -/
theorem odd_top_equality {m : ℕ} (hn : m+1 ≤ n) (p : Fin n → ℝ) :
    (p ∈ simplex n ∧ topSum (2*m+1) (arithmetic p) + topSum (2*m+1) (geometric p) =
      sharp ((m : ℝ)+3)) ↔
    ∃ c, ∃ L : Finset (Fin n), c ∉ L ∧ L.card = m ∧
      p = starWeights c L (sharp ((m : ℝ)+3)-1) := by
  have e := equality_iff (n := n) (d := m+3) (by omega) (by omega) p
  rw [show 2*(m+3)-5 = 2*m+1 by omega, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_ofNat] at e
  exact e

end SharpMeans
end
