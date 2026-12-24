module

public import Math.Library.Algebra.WordSeries

@[expose] public section

/-!
# Integer polynomials in noncommuting binary letters

A finite tree stores one integer coefficient per path. Its evaluation,
finite support, product and comparison with a language are verified directly.
Every finitely supported series can be represented by such a tree.
-/

open FiniteBinaryCode WordSeries

namespace WordPolynomial

inductive Poly where
  | z
  | node (c : ℤ) (left right : Poly)

open Poly

def cf : Poly → Series
  | .z, _ => 0
  | .node c _ _, [] => c
  | .node _ a _, false :: w => cf a w
  | .node _ _ b, true :: w => cf b w

def trie : Poly → Trie
  | .z => .leaf
  | .node c a b => .node (decide (c ≠ 0)) (trie a) (trie b)

def support (p : Poly) := (trie p).words

theorem mem_support (p : Poly) (w : Word) : w ∈ support p ↔ cf p w ≠ 0 := by
  induction p generalizing w with
  | z => simp [support,trie,cf,Trie.words]
  | node c a b ha hb =>
    cases w with
    | nil => simp [support,cf,trie]
    | cons x w =>
      cases x <;> simp [cf,support,trie] at ha hb ⊢
      · exact ha w
      · exact hb w

def tabulate (f : Series) : ℕ → Poly
  | 0 => .node (f []) .z .z
  | n+1 => .node (f []) (tabulate (fun w => f (false :: w)) n)
      (tabulate (fun w => f (true :: w)) n)

theorem tabulate_cf (f : Series) (d : ℕ) (h : ∀ w : Word, d < w.length → f w = 0) :
    cf (tabulate f d) = f := by
  funext w
  induction d generalizing f w with
  | zero =>
    cases w with
    | nil => rfl
    | cons b w =>
      rw [h _ (by simp)]
      cases b <;> rfl
  | succ n ih =>
    cases w with
    | nil => rfl
    | cons b w =>
      have hv : ∀ v : Word, n < v.length → f (b :: v) = 0 :=
        fun v he => h _ (by simpa)
      cases b <;> exact ih _ hv w

theorem represent (f : Series) (A : Lang) (h : ∀ w, f w ≠ 0 → w ∈ A) :
    ∃ p : Poly, cf p = f := by
  refine ⟨tabulate f (A.sup List.length), tabulate_cf f _ ?_⟩
  intro w hw
  by_contra ne
  exact hw.not_ge (Finset.le_sup (h w ne))

/-- Evaluate both letters at one half. -/
def value : Poly → ℚ
  | .z => 0
  | .node c a b => c + (value a + value b)/2

def plus : Poly → Poly → Poly
  | .z, y => y
  | x, .z => x
  | .node c a b, .node d e f => .node (c+d) (plus a e) (plus b f)

def rawScale (k : ℤ) : Poly → Poly
  | .z => .z
  | .node c a b => .node (k*c) (rawScale k a) (rawScale k b)

def scale (k : ℤ) (p : Poly) := if k = 0 then z else rawScale k p

def times : Poly → Poly → Poly
  | .z, _ => .z
  | .node k a b, p => plus (scale k p) (.node 0 (times a p) (times b p))

instance : OfNat Poly 1 := ⟨.node 1 .z .z⟩
instance : Add Poly := ⟨plus⟩
instance : Sub Poly := ⟨fun x y => plus x (scale (-1) y)⟩
instance : Mul Poly := ⟨times⟩

theorem cf_one : cf 1 = unit := by
  funext w
  cases w with
  | nil => rfl
  | cons b w => cases b <;> rfl

theorem value_one : value 1 = 1 := by
  change value (node 1 z z) = 1
  simp [value]

theorem cf_plus (p q : Poly) (w : Word) : cf (p + q) w = cf p w + cf q w := by
  change cf (plus p q) w = _
  induction p generalizing q w with
  | z => simp [cf,plus]
  | node c a b ha hb =>
    cases q with
    | z => simp [cf,plus]
    | node d e f =>
      cases w with
      | nil => rfl
      | cons x w => cases x <;> simp [cf,plus,ha,hb]

theorem value_plus (p q : Poly) : value (p+q) = value p + value q := by
  change value (plus p q) = _
  induction p generalizing q with
  | z => simp [value,plus]
  | node c a b ha hb =>
    cases q with
    | z => simp [value,plus]
    | node d e f =>
      simp only [value,plus,ha,hb,Int.cast_add]
      ring

theorem cf_scale (k : ℤ) (p : Poly) (w : Word) : cf (scale k p) w = k * cf p w := by
  unfold scale
  split
  · next e => simp [cf,e]
  · induction p generalizing w with
    | z => simp [cf,rawScale]
    | node c a b ha hb =>
      cases w with
      | nil => rfl
      | cons x w => cases x <;> simp [rawScale,cf,ha,hb]

theorem value_scale (k : ℤ) (p : Poly) : value (scale k p) = k * value p := by
  unfold scale
  split
  · next e => simp [value,e]
  · induction p with
    | z => simp [rawScale,value]
    | node c a b ha hb =>
      simp only [rawScale,value,ha,hb,Int.cast_mul]
      ring

theorem cf_sub (p q : Poly) (w : Word) : cf (p - q) w = cf p w - cf q w := by
  change cf (p + scale (-1) q) w = _
  rw [cf_plus, cf_scale, neg_one_mul, sub_eq_add_neg]

theorem value_sub (p q : Poly) : value (p-q) = value p - value q := by
  change value (p + scale (-1) q) = _
  rw [value_plus, value_scale]
  simp [sub_eq_add_neg]

theorem cf_times (p q : Poly) : cf (p*q) = conv (cf p) (cf q) := by
  funext w
  induction p generalizing w with
  | z =>
    change cf z w = _
    exact (conv_zero _ _).symm
  | node c a b ha hb =>
    change cf (scale c q + node 0 (a*q) (b*q)) w = _
    rw [cf_plus, cf_scale]
    cases w with
    | nil => simp [conv,cf]
    | cons x w => cases x <;> simp only [conv,cf,ha,hb]

theorem value_times (p q : Poly) : value (p*q) = value p * value q := by
  induction p with
  | z =>
    change value z = value z * value q
    simp [value]
  | node c a b ha hb =>
    change value (scale c q + node 0 (a*q) (b*q)) = _
    rw [value_plus, value_scale,value,value,ha,hb,Int.cast_zero]
    ring

def letter (b : Bool) : Poly := if b then node 0 z 1 else node 0 1 z

theorem cf_letter (b : Bool) (w : Word) :
    cf (letter b) w = if w = [b] then 1 else 0 := by
  cases w with
  | nil => cases b <;> rfl
  | cons x w =>
    cases b <;> cases x <;> simp [cf, letter, cf_one]
    all_goals cases w <;> simp [unit]

theorem value_letter (b : Bool) : value (letter b) = 1/2 := by
  cases b <;> simp [letter,value]

def H : Poly := 1 - letter false - letter true

theorem cf_H : cf H = drift := by
  funext w
  simp only [H, cf_sub, cf_one, cf_letter]
  cases w with
  | nil => rfl
  | cons b w => cases b <;> cases w <;> simp [unit,drift]

theorem value_H : value H = 0 := by
  rw [H, value_sub, value_sub, value_one, value_letter, value_letter]
  ring

/-- The signed candidate for the characteristic polynomial. -/
def candidate (p q : Poly) : Poly := 1 - p*H*q

theorem candidate_constant {p q : Poly} (hp : cf p [] = 1) (hq : cf q [] = 1) :
    cf (candidate p q) [] = 0 := by
  simp [candidate,cf_sub,cf_times,cf_H,cf_one,conv,unit,hp,hq,drift]

theorem factorization (p q : Poly) :
    conv (conv (cf p) drift) (cf q) = fun w => unit w - cf (candidate p q) w := by
  funext w
  simp only [candidate,cf_sub,cf_times,cf_H,cf_one,sub_sub_cancel]

theorem candidate_value (p q : Poly) : value (candidate p q) = 1 := by
  simp [candidate,value_sub,value_times,value_one,value_H]

/-- Test a polynomial against a trie of words, allowing zero coefficients
below any of the unoccupied paths of the trie. -/
def compareTrie : Poly → Trie → Bool
  | .z, .leaf => true
  | .z, .node _ _ _ => false
  | .node c a b, .leaf =>
      decide (c = 0) && compareTrie a .leaf && compareTrie b .leaf
  | .node c a b, .node e u v =>
      decide (c = if e then 1 else 0) && compareTrie a u && compareTrie b v

theorem compare_sound (p : Poly) (t : Trie) (ok : compareTrie p t = true) (w : Word) :
    cf p w = if w ∈ t.words then 1 else 0 := by
  induction p generalizing t w with
  | z =>
    cases t with
    | leaf => simp [cf, Trie.words]
    | node e u v => contradiction
  | node c a b ha hb =>
    cases t with
    | leaf =>
      simp only [compareTrie, Bool.and_eq_true, decide_eq_true_eq] at ok
      cases w with
      | nil => simp [cf, Trie.words, ok.1.1]
      | cons x w =>
        cases x
        · simpa [cf,Trie.words] using ha .leaf ok.1.2 w
        · simpa [cf,Trie.words] using hb .leaf ok.2 w
    | node e u v =>
      simp only [compareTrie, Bool.and_eq_true, decide_eq_true_eq] at ok
      cases w with
      | nil => simpa [cf] using ok.1.1
      | cons x w =>
        cases x
        · simpa [cf] using ha u ok.1.2 w
        · simpa [cf] using hb v ok.2 w

end WordPolynomial
