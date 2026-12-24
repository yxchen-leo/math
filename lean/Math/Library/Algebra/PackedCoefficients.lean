module

public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Verifying coefficient inequalities by integer arithmetic

A four-variable expression with subtraction is evaluated as two sums of
monomials. The two totals at (1, 1, 1, 1) bound all coefficients. Mixed radix
encoding separates the exponents, and an extra bit per digit compares the two
integers coefficient by coefficient without borrowing across digits.

`Formula.check_sound` works for any additive and multiplicative cone in a
commutative ring that contains the natural numbers. `Formula.nonneg`
specializes it to the nonnegative cone of an ordered ring. A negative test
result may indicate insufficient digit width.
-/

open Finset

namespace PackedCoefficients

/-- One guard bit at the top of each of n consecutive digits. -/
def frame (w n : ℕ) : ℕ :=
  2 ^ w * (((2 ^ (w+1)) ^ n - 1) / (2 ^ (w+1) - 1))

lemma base_geom (b n : ℕ) (hb : 1 < b) :
    (b ^ n - 1) / (b - 1) = ∑ i ∈ range n, b ^ i := by
  have h : (∑ i ∈ range n, b ^ i) * (b-1) + 1 = b ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, add_mul, add_right_comm, ih, pow_succ]
      nth_rw 1 [← mul_one (b ^ n)]
      rw [← mul_add, Nat.add_sub_of_le (by omega : 1 ≤ b)]
  rw [← h, Nat.add_sub_cancel, Nat.mul_div_cancel _ (by omega : 0 < b-1)]

lemma frame_eq (w n : ℕ) :
    frame w n = ∑ i ∈ range n, 2 ^ w * (2 ^ (w+1)) ^ i := by
  unfold frame
  rw [base_geom, mul_sum]
  exact Nat.one_lt_two_pow (by omega)

lemma digit (b n i : ℕ) (f : ℕ → ℕ) (hb : 1 < b) (hi : i < n)
    (hlt : ∀ j, j < n → f j < b) :
    (∑ j ∈ range n, f j * b ^ j) / b ^ i % b = f i := by
  induction i generalizing n f with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      rw [sum_range_succ', pow_zero, Nat.div_one, mul_one, add_comm]
      simp_rw [pow_succ, ← mul_assoc]
      rw [← sum_mul, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hlt 0 (by omega))]
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [sum_range_succ', pow_zero, mul_one, add_comm]
      simp_rw [pow_succ, ← mul_assoc]
      rw [← sum_mul, mul_comm (b ^ i), ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (hlt 0 (by omega)), zero_add]
      exact ih n (fun j => f (j+1)) (by omega) (fun j hj => hlt _ (by omega))

lemma bit_digit (w n i : ℕ) (f : ℕ → ℕ) (hi : i < n)
    (hlt : ∀ j, j < n → f j < 2 ^ (w+1)) :
    (∑ j ∈ range n, f j * (2 ^ (w+1)) ^ j).testBit (w+(w+1)*i) = true ↔
    2 ^ w ≤ f i := by
  rw [Nat.testBit_add, pow_mul, ← show
    ((∑ j ∈ range n, f j * (2 ^ (w+1)) ^ j) / (2 ^ (w+1)) ^ i %
        2 ^ (w+1)).testBit w =
      ((∑ j ∈ range n, f j * (2 ^ (w+1)) ^ j) / (2 ^ (w+1)) ^ i).testBit w from by
      rw [Nat.testBit_mod_two_pow, decide_eq_true (by omega), Bool.true_and],
      digit _ n i f (Nat.one_lt_two_pow (by omega)) hi hlt,
      Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff]
  have hh := hlt i hi
  rw [pow_succ] at hh
  by_cases h : 2 ^ w ≤ f i
  · rw [Nat.div_eq_of_lt_le (k := 1) (n := 2 ^ w) (by omega) (by omega)]
    exact iff_of_true rfl h
  · rw [Nat.div_eq_of_lt (by omega : f i < 2 ^ w)]
    exact iff_of_false (by decide) h

def bitcheck (w n a b : ℕ) : Bool :=
  (frame w n + a - b) &&& frame w n == frame w n

theorem bitcheck_sound (w n : ℕ) (p q : ℕ → ℕ)
    (hp : ∀ i, i < n → p i < 2 ^ w) (hq : ∀ i, i < n → q i < 2 ^ w)
    (h : bitcheck w n (∑ j ∈ range n, p j * (2 ^ (w+1)) ^ j)
      (∑ j ∈ range n, q j * (2 ^ (w+1)) ^ j) = true) :
    ∀ i < n, q i ≤ p i := by
  let r := fun i => 2 ^ w + p i - q i
  have he : (∑ j ∈ range n, r j * (2 ^ (w+1)) ^ j) +
      (∑ j ∈ range n, q j * (2 ^ (w+1)) ^ j) =
      frame w n + (∑ j ∈ range n, p j * (2 ^ (w+1)) ^ j) := by
    rw [frame_eq, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    have hq' := hq j (mem_range.mp hj)
    rw [← add_mul, ← add_mul]
    dsimp [r]
    congr 1
    omega
  intro i hi
  have hm : (frame w n).testBit (w+(w+1)*i) = true := by
    rw [frame_eq]
    exact (bit_digit w n i (fun _ => 2^w) hi (fun _ _ =>
      Nat.pow_lt_pow_right (by decide) (by omega))).mpr (le_refl _)
  unfold bitcheck at h
  rw [beq_iff_eq, ← he, Nat.add_sub_cancel] at h
  have hb := congrArg (fun x : ℕ => x.testBit (w+(w+1)*i)) h
  rw [Nat.testBit_land, hm, Bool.and_true] at hb
  have hh := (bit_digit w n i r hi (by
    intro j hj
    have := hp j hj
    dsimp [r]
    rw [pow_succ]
    omega)).mp hb
  have : 0 < 2^w := by positivity
  dsimp [r] at hh
  omega

abbrev Four (R : Type) := R × R × R × R
abbrev Mon := Four ℕ

def packed (d m : Mon) : ℕ :=
  m.1 + (d.1+1)*(m.2.1+(d.2.1+1)*(m.2.2.1+(d.2.2.1+1)*m.2.2.2))

lemma packed_add (d a b : Mon) : packed d (a+b) = packed d a + packed d b := by
  simp only [packed, Prod.fst_add, Prod.snd_add]
  ring

lemma packed_le (d m : Mon) (h : m ≤ d) : packed d m ≤ packed d d :=
  Nat.add_le_add h.1 (Nat.mul_le_mul_left _ (Nat.add_le_add h.2.1
    (Nat.mul_le_mul_left _ (Nat.add_le_add h.2.2.1 (Nat.mul_le_mul_left _ h.2.2.2)))))

lemma low_unique (a b i j d : ℕ) (ha : a ≤ d) (hb : b ≤ d)
    (h : a+(d+1)*i = b+(d+1)*j) : a = b ∧ i = j := by
  have hu := congrArg (· % (d+1)) h
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Nat.lt_succ_of_le ha),
    Nat.mod_eq_of_lt (Nat.lt_succ_of_le hb)] at hu
  subst b
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by omega : 0 < d+1) (Nat.add_left_cancel h)⟩

lemma packed_inj (d a b : Mon) (ha : a ≤ d) (hb : b ≤ d)
    (he : packed d a = packed d b) : a = b := by
  obtain ⟨h1,h⟩ := low_unique _ _ _ _ _ ha.1 hb.1 he
  obtain ⟨h2,h⟩ := low_unique _ _ _ _ _ ha.2.1 hb.2.1 h
  obtain ⟨h3,h4⟩ := low_unique _ _ _ _ _ ha.2.2.1 hb.2.2.1 h
  exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))

def monomial {R : Type} [CommSemiring R] (v : Four R) (m : Mon) : R :=
  v.1 ^ m.1 * v.2.1 ^ m.2.1 * v.2.2.1 ^ m.2.2.1 * v.2.2.2 ^ m.2.2.2

lemma monomial_add {R : Type} [CommSemiring R] (v : Four R) (a b : Mon) :
    monomial v (a+b) = monomial v a * monomial v b := by
  simp only [monomial, Prod.fst_add, Prod.snd_add, pow_add]
  ring

def weights (d : Mon) (b : ℕ) : Four ℕ :=
  (b, b ^ (d.1+1), b ^ ((d.1+1)*(d.2.1+1)), b ^ ((d.1+1)*(d.2.1+1)*(d.2.2.1+1)))

lemma weights_val (d : Mon) (b : ℕ) (m : Mon) :
    monomial (weights d b) m = b ^ packed d m := by
  simp only [weights, monomial, packed, ← pow_mul, ← pow_add]
  congr 1
  ring

def grid (a b : List Mon) : List Mon :=
  a.flatMap fun i => b.map fun j => i+j

def countAt (d : Mon) (a : List Mon) (i : ℕ) : ℕ :=
  (a.map fun m => if packed d m = i then 1 else 0).sum

def total {R : Type} [CommSemiring R] (v : Four R) (a : List Mon) : R :=
  (a.map (monomial v)).sum

lemma total_append {R : Type} [CommSemiring R] (v : Four R) (a b : List Mon) :
    total v (a++b) = total v a + total v b := by
  simp [total]

lemma total_grid {R : Type} [CommSemiring R] (v : Four R) (a b : List Mon) :
    total v (grid a b) = total v a * total v b := by
  induction a with
  | nil => simp [total, grid]
  | cons m a ih =>
    change total v ((b.map fun j => m+j) ++ grid a b) = _
    rw [total_append, ih]
    simp only [total, List.map_cons, List.sum_cons, add_mul, List.map_map, Function.comp_def,
      monomial_add, List.sum_map_mul_left]

lemma bound_grid (a b : List Mon) (x y : Mon) (ha : ∀ u ∈ a, u ≤ x)
    (hb : ∀ u ∈ b, u ≤ y) : ∀ u ∈ grid a b, u ≤ x+y := by
  intro u hu
  obtain ⟨i,hi,hj⟩ := List.mem_flatMap.mp hu
  obtain ⟨j,hj2,rfl⟩ := List.mem_map.mp hj
  have A := ha i hi
  have B := hb j hj2
  exact ⟨Nat.add_le_add A.1 B.1, Nat.add_le_add A.2.1 B.2.1,
    Nat.add_le_add A.2.2.1 B.2.2.1, Nat.add_le_add A.2.2.2 B.2.2.2⟩

lemma count_le (d : Mon) (a : List Mon) (i : ℕ) : countAt d a i ≤ a.length := by
  induction a with
  | nil => simp [countAt]
  | cons m a ih =>
    simp only [countAt, List.map_cons, List.sum_cons, List.length_cons] at *
    split <;> omega

lemma total_count {R : Type} [CommSemiring R] (v : Four R) (d : Mon) (a : List Mon)
    (ha : ∀ u ∈ a, u ≤ d) (g : ℕ → R)
    (he : ∀ m ≤ d, g (packed d m) = monomial v m) :
    total v a = ∑ i ∈ range (packed d d + 1), (countAt d a i : R) * g i := by
  induction a with
  | nil => simp [countAt, total]
  | cons m a ih =>
    have hm := ha m (List.mem_cons_self ..)
    have hs : packed d m ∈ range (packed d d + 1) := mem_range.mpr
      (Nat.lt_succ_of_le (packed_le d m hm))
    have hcnt : ∀ i, countAt d (m::a) i = (if packed d m = i then 1 else 0) + countAt d a i :=
      fun _ => rfl
    change monomial v m + total v a = _
    rw [ih (fun u hu => ha _ (List.mem_cons_of_mem _ hu))]
    simp only [hcnt, Nat.cast_add, add_mul, sum_add_distrib, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero, ite_mul, one_mul, zero_mul, sum_ite_eq, ite_eq_left hs, he m hm]

/-- Elements to which a coefficient comparison can be transferred. -/
structure Cone (R : Type) [CommRing R] where
  ok : R → Prop
  num : ∀ n : ℕ, ok n
  plus : ∀ {a b}, ok a → ok b → ok (a+b)
  times : ∀ {a b}, ok a → ok b → ok (a*b)

namespace Cone
variable {R : Type} [CommRing R] (c : Cone R)
lemma pow {a : R} (ha : c.ok a) (n : ℕ) : c.ok (a^n) := by
  induction n with
  | zero => simpa using c.num 1
  | succ n ih => rw [pow_succ]; exact c.times ih ha

lemma fsum {ι : Type*} {s : Finset ι} {f : ι → R} (h : ∀ i ∈ s, c.ok (f i)) :
    c.ok (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using c.num 0
  | @insert a s hn ih =>
    rw [sum_insert hn]
    exact c.plus (h a (by simp)) (ih fun i hi => h i (mem_insert_of_mem hi))

def good (v : Four R) := c.ok v.1 ∧ c.ok v.2.1 ∧ c.ok v.2.2.1 ∧ c.ok v.2.2.2

theorem compare_total (d : Mon) (v : Four R) (hv : c.good v) (a b : List Mon)
    (ha : ∀ u ∈ a, u ≤ d) (hb : ∀ u ∈ b, u ≤ d)
    (h : ∀ i < packed d d + 1, countAt d b i ≤ countAt d a i) :
    c.ok (total v a - total v b) := by
  classical
  let g (i : ℕ) : R := if hh : ∃ u ≤ d, packed d u = i then monomial v hh.choose else 0
  have hg : ∀ i, c.ok (g i) := by
    intro i
    dsimp [g]
    split
    · exact c.times (c.times (c.times (c.pow hv.1 _) (c.pow hv.2.1 _))
        (c.pow hv.2.2.1 _)) (c.pow hv.2.2.2 _)
    · simpa using c.num 0
  have he : ∀ m ≤ d, g (packed d m) = monomial v m := by
    intro m hm
    have hh : ∃ u ≤ d, packed d u = packed d m := ⟨m,hm,rfl⟩
    rw [show g (packed d m) = monomial v hh.choose from dite_eq_left hh]
    exact congrArg _ (packed_inj d _ m hh.choose_spec.1 hm hh.choose_spec.2)
  rw [total_count v d a ha g he, total_count v d b hb g he, ← sum_sub_distrib]
  refine c.fsum fun i hi => ?_
  rw [← sub_mul, ← Nat.cast_sub (h i (mem_range.mp hi))]
  exact c.times (c.num _) (hg i)
end Cone

/-- Arithmetic expressions with nonnegative integer literals and monomial variables. -/
inductive Formula where
  | num (a : ℕ)
  | var (m : Mon)
  | add (p q : Formula)
  | sub (p q : Formula)
  | mul (p q : Formula)

namespace Formula

instance : Add Formula := ⟨add⟩
instance : Sub Formula := ⟨sub⟩
instance : Mul Formula := ⟨mul⟩
instance (n : ℕ) : OfNat Formula n := ⟨num n⟩

def X : Formula := var (1,0,0,0)
def Y : Formula := var (0,1,0,0)
def Z : Formula := var (0,0,1,0)
def T : Formula := var (0,0,0,1)

def deg : Formula → Mon
  | num _ => 0
  | var m => m
  | add p q | sub p q => p.deg ⊔ q.deg
  | mul p q => p.deg + q.deg

def eval {R : Type} [CommRing R] (v : Four R) : Formula → R
  | num n => ↑n
  | var m => monomial v m
  | add p q => p.eval v + q.eval v
  | sub p q => p.eval v - q.eval v
  | mul p q => p.eval v * q.eval v

def calcPair (v : Four ℕ) : Formula → ℕ × ℕ
  | num n => (n,0)
  | var m => (monomial v m,0)
  | add p q =>
    let a := calcPair v p
    let b := calcPair v q
    (a.1+b.1,a.2+b.2)
  | sub p q =>
    let a := calcPair v p
    let b := calcPair v q
    (a.1+b.2,a.2+b.1)
  | mul p q =>
    let a := calcPair v p
    let b := calcPair v q
    (a.1*b.1+a.2*b.2,a.1*b.2+a.2*b.1)

def terms : Formula → List Mon × List Mon
  | num n => (List.replicate n 0,[])
  | var m => ([m],[])
  | add p q => (p.terms.1 ++ q.terms.1, p.terms.2 ++ q.terms.2)
  | sub p q => (p.terms.1 ++ q.terms.2, p.terms.2 ++ q.terms.1)
  | mul p q => (grid p.terms.1 q.terms.1 ++ grid p.terms.2 q.terms.2,
                  grid p.terms.1 q.terms.2 ++ grid p.terms.2 q.terms.1)

lemma calcPair_eq (v : Four ℕ) (e : Formula) :
    e.calcPair v = (total v e.terms.1, total v e.terms.2) := by
  induction e with
  | num n => simp [total, calcPair, terms, monomial]
  | var m => simp [total, calcPair, terms]
  | add _ _ ih jh | sub _ _ ih jh | mul _ _ ih jh =>
      simp only [calcPair, terms, total_append, total_grid, ih, jh]

lemma eval_eq {R : Type} [CommRing R] (v : Four R) (e : Formula) :
    e.eval v = total v e.terms.1 - total v e.terms.2 := by
  induction e with
  | num n => simp [total, eval, terms, monomial]
  | var m => simp [total, eval, terms]
  | add _ _ ih jh | sub _ _ ih jh | mul _ _ ih jh =>
      simp only [eval, terms, total_append, total_grid, ih, jh]
      ring

lemma bound (e : Formula) :
    (∀ u ∈ e.terms.1, u ≤ e.deg) ∧ (∀ u ∈ e.terms.2, u ≤ e.deg) := by
  induction e with
  | num n =>
    simp only [terms, deg, List.mem_replicate]
    simp
  | var m => simp [terms, deg]
  | add _ _ ih jh | sub _ _ ih jh =>
    simp only [terms, deg, List.mem_append]
    constructor <;> intro u hu <;> rcases hu with h|h
    all_goals first | exact le_sup_of_le_left (ih.1 u h)
                    | exact le_sup_of_le_left (ih.2 u h)
                    | exact le_sup_of_le_right (jh.1 u h)
                    | exact le_sup_of_le_right (jh.2 u h)
  | mul _ _ ih jh =>
    simp only [terms, deg, List.mem_append]
    constructor <;> intro u hu <;> rcases hu with h|h
    · exact bound_grid _ _ _ _ ih.1 jh.1 u h
    · exact bound_grid _ _ _ _ ih.2 jh.2 u h
    · exact bound_grid _ _ _ _ ih.1 jh.2 u h
    · exact bound_grid _ _ _ _ ih.2 jh.1 u h

/-- Compare both sums of monomials with w data bits per coefficient. -/
def check (w : ℕ) (e : Formula) : Bool :=
  let sz := calcPair (1,1,1,1) e
  let d := e.deg
  let args := calcPair (weights d (2^(w+1))) e
  decide (sz.1 < 2^w) && decide (sz.2 < 2^w) &&
    bitcheck w (packed d d + 1) args.1 args.2

lemma ones (a : List Mon) : total ((1,1,1,1) : Four ℕ) a = a.length := by
  induction a with
  | nil => simp [total]
  | cons m a ih =>
    change monomial ((1,1,1,1) : Four ℕ) m + total _ a = _
    simp [ih, monomial, Nat.add_comm]

theorem check_sound {R : Type} [CommRing R] (c : Cone R) (v : Four R) (hv : c.good v)
    (w : ℕ) (e : Formula) (h : e.check w = true) : c.ok (e.eval v) := by
  obtain ⟨ha,hb⟩ := e.bound
  rw [eval_eq]
  apply c.compare_total e.deg v hv _ _ ha hb
  simp only [check, calcPair_eq, ones, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hp,hq⟩,h⟩ := h
  apply bitcheck_sound w _ (countAt e.deg e.terms.1) (countAt e.deg e.terms.2) (fun i _ => (count_le _ _ i).trans_lt hp)
    (fun i _ => (count_le _ _ i).trans_lt hq)
  let g : ℕ → ℕ := fun i => (2^(w+1))^i
  have hg : ∀ m ≤ e.deg, g (packed e.deg m) = monomial (weights e.deg (2^(w+1))) m :=
    fun m _ => (weights_val _ _ m).symm
  rw [total_count _ _ _ ha g hg, total_count _ _ _ hb g hg] at h
  simpa only [Nat.cast_id] using h

section Eval
variable {R : Type} [CommRing R] (v : Four R)
@[simp] lemma val_add (p q : Formula) :
    (p+q).eval v = p.eval v + q.eval v := by rfl
@[simp] lemma val_sub (p q : Formula) :
    (p-q).eval v = p.eval v - q.eval v := by rfl
@[simp] lemma val_mul (p q : Formula) :
    (p*q).eval v = p.eval v * q.eval v := by rfl
@[simp] lemma val_n (n : ℕ) : (num n).eval v = (n:R) := by rfl
@[simp] lemma val_X : X.eval v = v.1 := by simp [X, eval, monomial]
@[simp] lemma val_Y : Y.eval v = v.2.1 := by simp [Y, eval, monomial]
@[simp] lemma val_Z : Z.eval v = v.2.2.1 := by simp [Z, eval, monomial]
@[simp] lemma val_T : T.eval v = v.2.2.2 := by simp [T, eval, monomial]

@[simp] lemma val0 : (0 : Formula).eval v = 0 := by
  change (num 0).eval _ = _
  simp [val_n]
@[simp] lemma val1 : (1 : Formula).eval v = 1 := by
  change (num 1).eval _ = _
  simp [val_n]
@[simp] lemma val_lit (n : ℕ) [n.AtLeastTwo] :
    (OfNat.ofNat n : Formula).eval v = (OfNat.ofNat n : R) := by
  rfl

end Eval

theorem nonneg {R : Type} [CommRing R] [PartialOrder R] [IsOrderedRing R]
    (x y z t : R) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (ht : 0 ≤ t)
    (w : ℕ) (e : Formula) (h : e.check w = true) :
    0 ≤ e.eval (x,y,z,t) := by
  let c : Cone R := ⟨fun a => 0 ≤ a, fun n => Nat.cast_nonneg n,
    fun a b => add_nonneg a b, fun a b => mul_nonneg a b⟩
  exact check_sound c _ ⟨hx,hy,hz,ht⟩ w e h


end Formula
end PackedCoefficients
