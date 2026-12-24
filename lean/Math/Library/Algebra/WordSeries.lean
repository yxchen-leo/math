module

public import Math.Library.Combinatorics.BinaryCodes

@[expose] public section

/-!
# Formal series in two noncommuting letters

Multiplication uses all cuts of a word, including the two end cuts.
All equalities and cancellation arguments are coefficientwise. In particular
we can reason through an arbitrary finite degree without infinite sums.
-/

open Finset FiniteBinaryCode

namespace WordSeries

abbrev Series := Word → ℤ

def unit : Series
  | [] => 1
  | _ :: _ => 0

def drift : Series
  | [] => 1
  | [_] => -1
  | _ :: _ :: _ => 0

/-- The coefficient of a product at a given word. -/
def conv : Series → Series → Word → ℤ
  | f, g, [] => f [] * g []
  | f, g, x :: w => f [] * g (x :: w) + conv (fun u => f (x :: u)) g w

theorem cut_formula (f g : Series) (w : Word) :
    conv f g w = ∑ i ∈ range (w.length + 1), f (w.take i) * g (w.drop i) := by
  induction w generalizing f with
  | nil => simp [conv]
  | cons x w ih =>
    rw [conv, ih]
    conv_rhs => rw [List.length_cons, sum_range_succ']
    simp only [List.take_succ_cons, List.drop_succ_cons, List.take_zero, List.drop_zero]
    rw [add_comm (f [] * g (x :: w))]

theorem conv_zero (g : Series) (w : Word) : conv (fun _ => 0) g w = 0 := by
  simp [cut_formula]

theorem unit_left (g : Series) : conv unit g = g := by
  funext w
  cases w <;> simp [conv, unit, conv_zero]

theorem unit_right (f : Series) : conv f unit = f := by
  funext w
  induction w generalizing f with
  | nil => simp [conv, unit]
  | cons x w ih => simp [conv, unit, ih]

theorem diff_left (f g t : Series) :
    conv (fun u => f u - g u) t = fun w => conv f t w - conv g t w := by
  funext w
  simp only [cut_formula, sub_mul, sum_sub_distrib]

theorem distribute (f g t : Series) (a : ℤ) :
    conv (fun u => a*f u + g u) t = fun w => a*conv f t w + conv g t w := by
  funext w
  simp only [cut_formula, add_mul, mul_assoc, sum_add_distrib, mul_sum]

theorem assoc (f g t : Series) : conv (conv f g) t = conv f (conv g t) := by
  funext w
  induction w generalizing f with
  | nil => simp [conv, mul_assoc]
  | cons x w ih =>
    have tail : (fun u => conv f g (x :: u)) =
        fun u => f [] * g (x :: u) + conv (fun v => f (x :: v)) g u := by
      funext u
      rw [conv]
    rw [conv, tail, distribute (fun u => g (x :: u))]
    simp only [ih, conv]
    ring

/-- Multiplication by 1-a-b takes a coefficient difference along each edge. -/
theorem drift_cons (f : Series) (b : Bool) (w : Word) :
    conv drift f (b :: w) = f (b :: w) - f w := by
  have e : (fun v => drift (b :: v)) = fun v => (0:ℤ) - unit v := by
    funext v
    cases v <;> simp [drift, unit]
  rw [conv, e, diff_left (fun _ => 0) unit]
  simp [drift, conv_zero, unit_left, sub_eq_add_neg]

theorem agree (f g t : Series) (w : Word)
    (h : ∀ u : Word, u.length ≤ w.length → g u = t u) : conv f g w = conv f t w := by
  simp only [cut_formula]
  refine sum_congr rfl fun i _ => ?_
  rw [h _ (by simp)]

theorem agree_proper (f g t : Series) (hf : f [] = 0) (w : Word)
    (h : ∀ u : Word, u.length < w.length → g u = t u) : conv f g w = conv f t w := by
  cases w with
  | nil => simp [conv, hf]
  | cons x w =>
    rw [conv, conv, hf, zero_mul, zero_mul]
    exact congrArg (0 + ·) (agree _ _ _ w (fun u hu => h u (by simp; omega)))

theorem cancel_left (p g t : Series) (hp : p [] = 1) (n : ℕ)
    (h : ∀ u : Word, u.length ≤ n → conv p g u = conv p t u)
    (w : Word) (hw : w.length ≤ n) : g w = t w := by
  induction n using Nat.strong_induction_on generalizing w with
  | h n ih =>
    have e := h w hw
    cases w with
    | nil => simpa [conv,hp] using e
    | cons x u =>
      have hu : u.length < n := by simpa only [List.length_cons, Nat.succ_le_iff] using hw
      have eq : ∀ v : Word, v.length ≤ u.length → g v = t v :=
        fun v hv => ih _ hu (fun z hz => h z (hz.trans hu.le)) v hv
      rw [conv, conv, hp, one_mul, one_mul, agree _ _ _ u eq] at e
      exact add_right_cancel e

theorem split_nonzero {f g : Series} {w : Word} (h : conv f g w ≠ 0) :
    ∃ u v : Word, u ++ v = w ∧ f u ≠ 0 ∧ g v ≠ 0 := by
  rw [cut_formula] at h
  obtain ⟨i, _, hi⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨w.take i, w.drop i, List.take_append_drop _ _,
    left_ne_zero_of_mul hi, right_ne_zero_of_mul hi⟩

/-- Finite geometric sum, with a fixed right factor. -/
def partialSum (c p : Series) : ℕ → Series
  | 0 => p
  | n+1 => fun w => p w + conv c (partialSum c p n) w

theorem stable (c p : Series) (hc : c [] = 0) (n : ℕ) (w : Word)
    (h : w.length ≤ n) : partialSum c p (n+1) w = partialSum c p n w := by
  induction n generalizing w with
  | zero =>
    rw [List.length_eq_zero_iff.mp (by omega : w.length = 0)]
    simp [partialSum, conv, hc]
  | succ n ih =>
    change p w + conv c (partialSum c p (n+1)) w = p w + conv c (partialSum c p n) w
    exact congrArg (p w + ·) (agree_proper _ _ _ hc w (fun u hu => ih u (by omega)))

/-- If 1-c = p(1-a-b)q, then q(1+c+...+c^n)p has coefficient one
on every word of length at most n. -/
theorem inverse_through (p q c : Series) (hp : p [] = 1) (hc : c [] = 0)
    (factor : conv (conv p drift) q = fun w => unit w - c w)
    (n : ℕ) (w : Word) (hw : w.length ≤ n) : conv q (partialSum c p n) w = 1 := by
  let r := partialSum c p n
  have h (v : Word) (hv : v.length ≤ n) :
      conv p (conv drift (conv q r)) v = conv p unit v := by
    rw [← assoc p, ← assoc (conv p drift), factor, diff_left, unit_left, unit_right]
    have e := stable c p hc n v hv
    change p v + conv c r v = r v at e
    change r v - conv c r v = p v
    exact sub_eq_iff_eq_add.mpr e.symm
  have e := cancel_left p _ _ hp n h
  change conv q r w = 1
  induction w with
  | nil =>
    have g := e [] (Nat.zero_le _)
    simpa [conv,drift,unit] using g
  | cons b v ih =>
    have g := e (b :: v) hw
    rw [drift_cons, unit, sub_eq_zero] at g
    exact g.trans (ih (by simp at hw; omega))

end WordSeries
