/-
Developed by Chen Yanxi (@yxchen-leo) with OpenAI Codex.
Ported and extended from Left to Solve, PR #416684 (b2cf4b7c1c159aa7f17e7a892832dfd81b4f7642).
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Apache-2.0. See notices/left-to-solve/SOURCE.md for the statement and the changes.
-/
module

public import Math.NumberTheory.OEISA396785.Recurrence

/-!
# Forcing a large multiplier near a division returning a prime

Set the prime to -2 modulo the odd part of the base modulus and to -13 modulo its 2-primary
part. If all nearby multipliers were bounded, the first two predecessors would give k ≤ 100.
The kernel rules out every remaining backward path of length 18.
-/

@[expose] public section

open Finset

namespace OEISA396785

section
-- Concentrate p at -2 on the odd part U of a large modulus and at -13 on its 2-part V. At a
-- step k*p-r with multiplier x, the parts shared with U and V divide 2*k+r and 13*k+r
-- respectively.
structure Class (p U V : ℕ) : Prop where
  odd : U.Coprime 2
  pow : ∃ e : ℕ, V = 2^e
  left : U ∣ p+2
  right : V ∣ p+13

variable {p U V x y z k r : ℕ}

theorem Class.coprime (f : Class p U V) : U.Coprime V := by
  obtain ⟨e,he⟩ := f.pow
  rw [he]
  exact f.odd.pow_right _

theorem Class.split (f : Class p U V) (hx : x ∣ U*V) :
    x.gcd U * x.gcd V = x := by rw [←f.coprime.gcd_mul,Nat.gcd_eq_left hx]

theorem Class.low (f : Class p U V) (h : x ∣ y) (he : y+r = k*p) :
    x.gcd U ∣ 2*k+r := by
  have hd := (Nat.gcd_dvd_right x U).trans f.left
  have hy := (Nat.gcd_dvd_left x U).trans h
  apply (Nat.dvd_add_right hy).mp
  rw [show y + (2*k+r) = k*(p+2) by rw [mul_add,←he];ring]
  exact dvd_mul_of_dvd_right hd _

theorem Class.high (f : Class p U V) (h : x ∣ y) (he : y+r = k*p) :
    x.gcd V ∣ 13*k+r := by
  have hd := (Nat.gcd_dvd_right x V).trans f.right
  have hy := (Nat.gcd_dvd_left x V).trans h
  apply (Nat.dvd_add_right hy).mp
  rw [show y + (13*k+r) = k*(p+13) by rw [mul_add,←he];ring]
  exact dvd_mul_of_dvd_right hd _

theorem Class.two (f : Class p U V) (x : ℕ) : ∃ e : ℕ, x.gcd V = 2^e := by
  obtain ⟨e,he⟩ := f.pow
  obtain ⟨w,_,hw⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (show x.gcd V ∣ 2^e by rw [←he]; exact Nat.gcd_dvd_right _ _)
  exact ⟨w,hw⟩

theorem Class.high_dvd (f : Class p U V) {e : ℕ} (he : 2^e ≤ x.gcd V) :
    2^e ∣ x := by
  obtain ⟨w,hw⟩ := f.two x
  rw [hw] at he
  have hl := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp he
  exact (pow_dvd_pow 2 hl).trans (by rw [←hw]; exact Nat.gcd_dvd_left _ _)

def top (x : ℕ) : ℕ := x.gcd (2^64)
def cap (k r : ℕ) := (2*k+r)*top (13*k+r)

theorem cap_pos (hk : 0 < k) (r : ℕ) : 0 < cap k r :=
  Nat.mul_pos (by omega) (Nat.gcd_pos_of_pos_right _ (by decide))

theorem cap_bound (hk : 0 < k) (r : ℕ) : cap k r ≤ (2*k+r)*(13*k+r) :=
  Nat.mul_le_mul_left _ (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _))

theorem Class.below64 (f : Class p U V) (hx : x.gcd V ≤ 2^64) : x.gcd V ∣ 2^64 := by
  obtain ⟨w,hw⟩ := f.two x
  rw [hw] at hx ⊢
  exact pow_dvd_pow _ ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hx)

theorem Class.cap_dvd (f : Class p U V) (hx : x ∣ U*V) (hd : x ∣ y)
    (hy : y+r = k*p) (hk : 0 < k) (hr : 13*k+r ≤ 2^64) : x ∣ cap k r := by
  have h := f.high hd hy
  have h₂ := f.below64 ((Nat.le_of_dvd (by omega) h).trans hr)
  have hw := Nat.mul_dvd_mul (f.low hd hy) (Nat.dvd_gcd h h₂)
  rwa [f.split hx] at hw

theorem Class.top_eq (f : Class p U V) (hx : x ∣ U*V) (h0 : 0 < x)
    (hl : x ≤ 2^64) : top x = x.gcd V := by
  apply Nat.dvd_antisymm
  · have hd : top x ∣ x.gcd U*x.gcd V := by rw [f.split hx]; exact Nat.gcd_dvd_left _ _
    have hu := Nat.Coprime.of_dvd_left (Nat.gcd_dvd_right x U) f.odd
    have hc : (top x).Coprime (x.gcd U) :=
      (Nat.Coprime.of_dvd_right (Nat.gcd_dvd_right x (2^64)) (hu.pow_right _)).symm
    exact hc.dvd_of_dvd_mul_left hd
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (f.below64
      ((Nat.le_of_dvd h0 (Nat.gcd_dvd_left _ _)).trans hl))
end

section
-- For small divisors the exact gcd can be tested without knowing p.
variable {p U V x y z k r : ℕ}

theorem gcd_flip (h : x ∣ y+z) : y.gcd x = z.gcd x := by
  apply Nat.dvd_antisymm
  · have hd := Nat.gcd_dvd_right y x
    exact Nat.dvd_gcd ((Nat.dvd_add_right (Nat.gcd_dvd_left y x)).mp (hd.trans h)) hd
  · have hd := Nat.gcd_dvd_right z x
    exact Nat.dvd_gcd ((Nat.dvd_add_left (Nat.gcd_dvd_left z x)).mp (hd.trans h)) hd

def virt (k r x : ℕ) : ℕ :=
  (2*k+r).gcd (x/top x) * (13*k+r).gcd (top x)

theorem Class.virtual (f : Class p U V) (hx : x ∣ U*V) (h0 : 0 < x)
    (hl : x ≤ 2^64) (hy : y+r = k*p) : y.gcd x = virt k r x := by
  have h : (x.gcd U).Coprime (x.gcd V) :=
    (f.coprime.of_dvd_left (Nat.gcd_dvd_right x U)).of_dvd_right (Nat.gcd_dvd_right x V)
  have e := h.gcd_mul y
  rw [f.split hx] at e
  have hw : x/top x = x.gcd U := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < top x from Nat.gcd_pos_of_pos_left _ h0)
    rw [Nat.div_mul_cancel (show top x ∣ x from Nat.gcd_dvd_left _ _),f.top_eq hx h0 hl,
        f.split hx]
  unfold virt
  rw [hw, f.top_eq hx h0 hl,e]
  congr 1
  · apply gcd_flip
    rw [show y+(2*k+r)=k*(p+2) by rw [mul_add,←hy];ring]
    exact dvd_mul_of_dvd_right ((Nat.gcd_dvd_right x U).trans f.left) _
  · apply gcd_flip
    rw [show y+(13*k+r)=k*(p+13) by rw [mul_add,←hy];ring]
    exact dvd_mul_of_dvd_right ((Nat.gcd_dvd_right x V).trans f.right) _
end

section
-- The gap between divisions is the first eligible gap. The earlier gcd tests must all be one.
variable {m n j t : ℕ}

theorem Link.last (h : Link m n j t) : d (n-1) = 1 := by
  have hp := h.pos
  have he := h.eqn
  have hk := h.caps
  have hn : 0 < n-1 := by omega
  have hd := d_pos hn
  by_contra hf
  have := next_add hn (by omega)
  rw [Nat.sub_add_cancel (by omega)] at this
  exact h.right.ne' this

theorem Link.second (h : Link m n j t) (hj : 2 < j) : d (m+2) = 1 := by
  have hp := h.pos
  have he := h.last
  rw [h.eqn] at he
  rcases h.kind with h1|h1|h1
  · omega
  · rwa [show m+j-1=m+2 by omega] at he
  rw [show m+j-1=m+3 by omega] at he
  have hh := added (by omega : 0 < m+3) he
  rw [show m+3-1=m+2 by omega] at hh
  have hb := h.balance
  rw [h.eqn,h1.1,h1.2,show m+4-1=m+3 by omega] at hb
  have hl := d_pos (by omega : 0 < m+2)
  by_contra hn
  have := restored (by omega : 0 < m+2) (by omega)
  have he' := Nat.mul_le_mul_right (b (m+2)) (show 1 ≤ d (m+2) from hl)
  omega

theorem Link.third (h : Link m n j t) (hj : 3 < j) : d (m+3) = 1 := by
  have hz := h.last
  have := h.eqn
  have := h.caps
  rwa [show n-1=m+3 by omega] at hz

theorem Link.b2 (h : Link m n j t) : b (m+2-1)+1 = b m + (2-1)*(m+2) := by
  have he := added (by omega : 0 < m+1) (next_add h.pos h.left)
  rw [Nat.add_sub_cancel] at he
  rw [show m+2-1=m+1 by omega]
  omega

theorem Link.b3 (h : Link m n j t) (hj : 2 < j) :
    b (m+3-1)+3 = b m + (3-1)*(m+3) := by
  have he := added (by omega : 0 < m+2) (h.second hj)
  have := h.b2
  rw [show m+3-1=m+2 by omega]
  omega
end

section
-- Removing the preceding denominator gives the exact test by one gcd, including for
-- intermediate addition steps.
variable {m n g p k y U V r j t : ℕ}

theorem stage (hm : 0 < m) (hg : 1 < d m) (he : m = y+t*d m)
    (hb : b (m+j-1)+t=b m+(j-1)*(m+j)) :
    d m*d (m+j) = y.gcd (d m*(t*d m+j)) := by
  have h₀ : d m*b (m+j-1) = y+(j-1)*(d m*(m+j)) := by
    apply Nat.add_right_cancel (m := d m*t)
    rw [←mul_add, hb, mul_add, restored hm hg]
    conv_lhs => lhs; rw [he]
    ring
  have h₁ : d m*(m+j)=d m*(t*d m+j)+y*d m := by
    conv_lhs => rhs; lhs; rw [he]
    ring
  unfold d at *
  rw [←Nat.gcd_mul_left,h₀,Nat.gcd_add_mul_right_left,h₁,Nat.gcd_add_mul_left_right]

def entry (k r g j t : ℕ) : ℕ :=
  virt k (r+t*g) (g*(t*g+j))

theorem Class.entry_eq (f : Class p U V) (hm : 0 < m) (hg : 1 < d m)
    (hx : d m*(t*d m+j) ∣ U*V) (ht : 0 < j) (hl : d m*(t*d m+j) ≤ 2^64)
    (he : t*d m ≤ m) (hr : m+r = k*p)
    (hb : b (m+j-1)+t=b m+(j-1)*(m+j)) :
    entry k r (d m) j t = d m*d (m+j) := by
  obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le he
  rw [add_comm] at hy
  rw [stage hm hg hy hb, f.virtual hx (by positivity) hl (show y+(r+t*d m)=k*p by omega)]
  rfl
end

section
structure Context (p U V B : ℕ) extends Class p U V where
  pos : 1 ≤ B
  size : 6*B+300 < p
  scope : ∀ a b : ℕ, 0 < a → 0 < b → a ≤ 10*B → b ≤ 10*B → a*b ∣ U*V

variable {p U V B m n k r g h j t : ℕ}

theorem Context.covers (f : Context p U V B) (hg : 1 < g) (hg' : g ≤ B) : g ∣ U*V := by
  simpa using f.scope g 1 (by omega) (by omega) (by omega) (by omega)

def rule (k r h g j t : ℕ) : Bool :=
  decide (entry k (r+j) g j t = g*h) &&
  (decide (j ≤ 2) || decide (entry k (r+j) g 2 1 = g)) &&
  (decide (j ≤ 3) || decide (entry k (r+j) g 3 3 = g))

theorem Context.test (f : Context p U V B) (e : Link m n j t)
    (hk : 1 < k) (hk' : k ≤ 100) (hr : n+r = k*p) (hr' : r ≤ 72) (hg : d m ≤ B) :
    d m ∣ cap k (r+j) ∧ rule k r (d n) (d m) j t = true := by
  have hp := f.size
  have hc := e.caps
  have hn := e.eqn
  have hm : m+(r+j) = k*p := by omega
  have h₀ := f.toClass.cap_dvd (f.covers e.left hg) (div_n m) hm (by omega) (by omega)
  have h₁ := (Nat.le_of_dvd (cap_pos (by omega : 0 < k) _) h₀).trans
    (cap_bound (by omega : 0 < k) _)
  have hu : d m ≤ 400000 := h₁.trans (calc
    _ ≤ 276*1376 := by gcongr <;> omega
    _ ≤ _ := by decide)
  have hm' := Nat.mul_le_mul_right p (show 1 ≤ k by omega)
  have h₂ : ∀ a u : ℕ, 0 < a → a ≤ 4 → u ≤ 6 →
      b (m+a-1)+u = b m+(a-1)*(m+a) →
      entry k (r+j) (d m) a u = d m*d (m+a) := by
    intro a u ha ha' h₃ hb
    have ht : u*d m ≤ 6*d m := Nat.mul_le_mul_right _ h₃
    have hl := e.left
    refine f.toClass.entry_eq e.pos hl (f.scope _ _ (by omega) (by omega) (by omega)
      (by omega)) ha ?_ (by omega) hm hb
    calc
      _ ≤ 400000*(6*400000+4) := by gcongr
      _ ≤ _ := by decide
  refine ⟨h₀,?_⟩
  simp only [rule,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [hn]
    exact h₂ j t (by omega) (by omega) (by omega) (hn ▸ e.balance)
  · by_cases h : j ≤ 2
    · exact .inl h
    right
    rw [h₂ 2 1 (by decide) (by decide) (by decide) e.b2, e.second (by omega),mul_one]
  · by_cases h : j ≤ 3
    · exact .inl h
    right
    rw [h₂ 3 3 (by decide) (by decide) (by decide) (e.b3 (by omega)), e.third (by omega),
      mul_one]
end

section
-- A kernel-evaluated search over divisor pairs. The first successful test may stop the search.
def probe (m : ℕ) (P : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | n+1, i =>
    if m < i*i then false
    else (decide (m%i = 0) && (P i || P (m/i))) || probe m P n (i+1)

def anyDiv (m : ℕ) (P : ℕ → Bool) : Bool := probe m P m 1

theorem detect {m g i n : ℕ} {P : ℕ → Bool}
    (h : m%g = 0) (hu : g*g ≤ m) (h₁ : i ≤ g) (h₂ : g < i+n)
    (hp : P g = true ∨ P (m/g) = true) : probe m P n i = true := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    have hi := (Nat.mul_le_mul h₁ h₁).trans hu
    rw [probe,ite_eq_right hi.not_gt,Bool.or_eq_true]
    rcases eq_or_lt_of_le h₁ with rfl|h₀
    · left
      rw [Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true]
      exact ⟨h,hp⟩
    exact .inr (ih (by omega) (by omega))

theorem anyDiv_of_dvd {m g : ℕ} {P : ℕ → Bool} (hm : 0 < m)
    (hd : g ∣ m) (h : P g = true) : anyDiv m P = true := by
  obtain ⟨z,he⟩ := hd
  have hg : g ∣ m := ⟨z,he⟩
  have hz : z ∣ m := ⟨g,by rw [mul_comm,←he]⟩
  have h₁ := Nat.le_of_dvd hm hg
  have h₂ := Nat.le_of_dvd hm hz
  have h₃ := Nat.pos_of_dvd_of_pos hg hm
  have h₄ := Nat.pos_of_dvd_of_pos hz hm
  rcases le_total g z with h₅|h₅
  · exact detect (Nat.mod_eq_zero_of_dvd hg) ((Nat.mul_le_mul_left g h₅).trans_eq
      he.symm) h₃ (by omega) (.inl h)
  refine detect (Nat.mod_eq_zero_of_dvd hz) ((Nat.mul_le_mul_right z h₅).trans_eq
    he.symm) h₄ (by omega) (.inr ?_)
  rwa [he,mul_comm,Nat.mul_div_cancel_left _ h₄]

def multiple (a y : ℕ) := decide (100*a < y) && decide (y%a = 0)

def wide (a : ℕ) : Bool :=
  decide (100*a < 6*cap 1 a + 4) &&
    anyDiv (cap 1 a) fun g =>
      multiple a (g+2) || multiple a (3*g+3) || multiple a (6*g+4)
end

section
-- The first two bounded predecessors force k <= 100. If the first multiplier has large 2-part
-- the second has small 2-part, giving a <= 300. The short arithmetic check below rules out the
-- remaining large k.
variable {p U V B k a m n i j t : ℕ}

theorem Class.two_gap (f : Class p U V) {x y : ℕ} (hd : x ∣ m) (he : y ∣ n)
    (hmn : n = m+i) (hi : 0 < i) : x.gcd V ≤ i ∨ y.gcd V ≤ i := by
  have hx : x.gcd V ∣ m := (Nat.gcd_dvd_left _ _).trans hd
  have hy : y.gcd V ∣ m+i := hmn ▸ ((Nat.gcd_dvd_left _ _).trans he : y.gcd V ∣ n)
  obtain ⟨u,hu⟩ := f.two x
  obtain ⟨v,hv⟩ := f.two y
  rcases le_total u v with h|h
  · have hxy : x.gcd V ∣ y.gcd V := by rw [hu,hv]; exact pow_dvd_pow _ h
    exact .inl (Nat.le_of_dvd hi ((Nat.dvd_add_right hx).mp (hxy.trans hy)))
  have hyx : y.gcd V ∣ x.gcd V := by rw [hu,hv]; exact pow_dvd_pow _ h
  exact .inr (Nat.le_of_dvd hi ((Nat.dvd_add_right (hyx.trans hx)).mp hy))

theorem no_wide : (List.range 300).all (fun i => !(wide (i+1))) = true := by
  decide +kernel

theorem no_wide_factor (ha : 0 < a) (ha' : a ≤ 300)
    (hd : d m ∣ cap 1 a)
    (hc : (j = 2 ∧ t = 1) ∨ (j = 3 ∧ t = 3) ∨ (j = 4 ∧ t = 6))
    (hk : 100 < k) (he : t*d m+j=k*a) : False := by
  have hn := List.all_eq_true.mp no_wide (a-1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel ha,Bool.not_eq_true'] at hn
  have hy : 100*a < t*d m+j := he ▸ Nat.mul_lt_mul_of_pos_right hk ha
  have ht : t*d m ≤ 6*d m := Nat.mul_le_mul_right _ (by omega)
  have hg := Nat.le_of_dvd (cap_pos (by decide : 0<1) a) hd
  apply Bool.false_ne_true (hn.symm.trans ?_)
  rw [wide,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨by omega,anyDiv_of_dvd (cap_pos (by decide) _) hd ?_⟩
  have h : multiple a (t*d m+j) = true := by
    rw [multiple,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
    exact ⟨hy, Nat.mod_eq_zero_of_dvd ⟨k,by rw [he,mul_comm k a]⟩⟩
  rw [Bool.or_eq_true,Bool.or_eq_true]
  rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [one_mul] at h
    exact .inl (.inl h)
  · exact .inl (.inr h)
  exact .inr h

theorem Context.small {s u : ℕ} (f : Context p U V B) (h : Link m n j t)
    (e : Link s m i u) (hg : d m ≤ B) (hz : d s ≤ B)
    (hn : n=k*p) (hp : b n = p) (hk : 1 < k) : k ≤ 100 := by
  by_contra! hw
  have hs := f.size
  have hd : d n = k := by rw [hn] at hp ⊢; exact hit (by omega) hk hp
  have he := h.eqn
  have hf := e.eqn
  have hj := h.caps
  have hi := e.caps
  obtain ⟨q,a,_,ha,_,heq,hp'⟩ := h.transfer (by omega) (by omega)
  rw [hd] at heq
  rw [hp] at hp'
  have h₁ := f.covers h.left hg
  have h₂ := f.covers e.left hz
  have ht : t*d m ≤ 6*d m := Nat.mul_le_mul_right _ hj.2.2.2
  have hy : 100*a < k*a := Nat.mul_lt_mul_of_pos_right hw ha
  have hm : d m*q+a = 1*p := by omega
  have hu : a ≤ 300 := by
    rcases f.toClass.two_gap (div_n s) (div_n m) e.eqn (by omega) with h₃|h₃
    · have he' : s+(j+i)=k*p := by omega
      have hl := Nat.le_of_dvd (by omega : 0 < 2*k+(j+i)) (f.toClass.low (div_n s) he')
      have hz' := Nat.mul_le_mul hl (show (d s).gcd V ≤ 4 by omega)
      rw [f.toClass.split h₂] at hz'
      have := e.bound
      by_contra! hw'
      have := Nat.mul_le_mul_left k (show 301 ≤ a from hw')
      omega
    have hl := Nat.le_of_dvd (by omega : 0 < 2*1+a) (f.toClass.low (dvd_mul_right _ _) hm)
    have hg' := Nat.mul_le_mul hl (show (d m).gcd V ≤ 4 by omega)
    rw [f.toClass.split h₁] at hg'
    omega
  exact no_wide_factor ha hu (f.toClass.cap_dvd h₁ (dvd_mul_right _ _) hm
    (by decide) (by omega)) h.kind hw heq
end

section
-- Search backward from d(k*p)=k for eighteen division steps. All allowed predecessors must be
-- included.
def branch (k r h : ℕ) (next : ℕ → ℕ → Bool) (j t : ℕ) : Bool :=
  anyDiv (cap k (r+j)) fun g =>
    decide (1 < g) && rule k r h g j t && next (r+j) g

def possible (k : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | a+1, r, h =>
    branch k r h (possible k a) 2 1 ||
    branch k r h (possible k a) 3 3 ||
    branch k r h (possible k a) 4 6

theorem can_enter {a r m n j k t : ℕ} (e : Link m n j t) (hk : 1 < k)
    (he : d m ∣ cap k (r+j)) (hv : rule k r (d n) (d m) j t = true)
    (h : possible k a (r+j) (d m) = true) : possible k (a+1) r (d n) = true := by
  have hb : branch k r (d n) (possible k a) j t = true := by
    refine anyDiv_of_dvd (cap_pos (by omega) _) he ?_
    rw [Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨e.left,hv⟩,h⟩
  rw [possible,Bool.or_eq_true,Bool.or_eq_true]
  rcases e.kind with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl (.inl hb)
  · exact .inl (.inr hb)
  exact .inr hb
end

section
-- To keep reductions small the certificate supplies a list of children. The kernel checks that
-- no possible child lies outside that list and recursively rules out every listed child.
def excluded (L : List (ℕ × ℕ)) (r g : ℕ) := !(L.contains (r,g))

def uncovered (k r h : ℕ) (L : List (ℕ × ℕ)) : Bool :=
  branch k r h (excluded L) 2 1 || branch k r h (excluded L) 3 3 ||
  branch k r h (excluded L) 4 6

def closes (k a : ℕ) : List (ℕ × ℕ) → Prop
  | [] => True
  | (r,g)::L => possible k a r g = false ∧ closes k a L

theorem not_listed {k a r g : ℕ} {L : List (ℕ × ℕ)}
    (hL : closes k a L) (hp : possible k a r g = true) :
    excluded L r g = true := by
  have hl : (r,g) ∉ L := by
    induction L with
    | nil => simp
    | cons x l ih =>
      rcases x with ⟨b,c⟩
      rw [closes] at hL
      rw [List.mem_cons]
      rintro (h|h)
      · cases h
        exact Bool.false_ne_true (hL.1.symm.trans hp)
      exact ih hL.2 h
  simp [excluded,hl]

theorem probe_mono {P Q : ℕ → Bool} {m i n : ℕ}
    (h : ∀ g, P g = true → Q g = true)
    (hp : probe m P n i = true) : probe m Q n i = true := by
  induction n generalizing i with
  | zero => contradiction
  | succ n ih =>
    rw [probe] at hp ⊢
    split
    · split at hp <;> simp_all
    rename_i hn
    rw [ite_eq_right hn] at hp
    simp only [Bool.or_eq_true,Bool.and_eq_true] at hp ⊢
    exact hp.imp (fun p => ⟨p.1,p.2.imp (h _) (h _)⟩) (ih)

theorem prune {k a r h : ℕ} (L : List (ℕ × ℕ)) (he : uncovered k r h L = false)
    (hc : closes k a L) : possible k (a+1) r h = false := by
  have hm (j t : ℕ) (h₀ : branch k r h (possible k a) j t = true) :
      branch k r h (excluded L) j t = true := by
    unfold branch anyDiv at *
    refine probe_mono ?_ h₀
    intro g
    simp only [Bool.and_eq_true]
    exact fun hh => ⟨hh.1,not_listed hc hh.2⟩
  apply Bool.eq_false_iff.mpr
  intro h₀
  apply Bool.false_ne_true (he.symm.trans ?_)
  rw [possible,Bool.or_eq_true,Bool.or_eq_true] at h₀
  rw [uncovered,Bool.or_eq_true,Bool.or_eq_true]
  exact h₀.imp (Or.imp (hm _ _) (hm _ _)) (hm _ _)
end

section
-- The deepest search is for k = 9. The four indices of each pruned lemma are k, remaining
-- depth, offset and multiplier.
theorem pruned_9_3_39_6 : possible 9 3 39 6 = false :=
  by decide +kernel

theorem pruned_9_3_37_22 : possible 9 3 37 22 = false :=
  by decide +kernel

theorem pruned_9_4_37_55 : possible 9 4 37 55 = false :=
  by decide +kernel

theorem pruned_9_4_37_11 : possible 9 4 37 11 = false :=
  by decide +kernel

theorem pruned_9_4_36_27 : possible 9 4 36 27 = false :=
  by decide +kernel

theorem pruned_9_4_35_8 : possible 9 4 35 8 = false :=
  prune [(37,22),(39,6)] (by decide +kernel)
    ⟨pruned_9_3_37_22,pruned_9_3_39_6,trivial⟩

theorem pruned_9_5_35_212 : possible 9 5 35 212 = false :=
  by decide +kernel

theorem pruned_9_5_33_34 : possible 9 5 33 34 = false :=
  by decide +kernel

theorem pruned_9_5_33_2 : possible 9 5 33 2 = false :=
  prune [(35,8),(36,27),(37,11),(37,55)] (by decide +kernel)
    ⟨pruned_9_4_35_8,pruned_9_4_36_27,pruned_9_4_37_11,pruned_9_4_37_55,trivial⟩

theorem pruned_9_6_33_51 : possible 9 6 33 51 = false :=
  by decide +kernel

theorem pruned_9_6_33_3 : possible 9 6 33 3 = false :=
  by decide +kernel

theorem pruned_9_6_32_5 : possible 9 6 32 5 = false :=
  by decide +kernel

theorem pruned_9_6_31_196 : possible 9 6 31 196 = false :=
  by decide +kernel

theorem pruned_9_6_31_28 : possible 9 6 31 28 = false :=
  by decide +kernel

theorem pruned_9_6_31_4 : possible 9 6 31 4 = false :=
  prune [(33,2),(33,34),(35,212)] (by decide +kernel)
    ⟨pruned_9_5_33_2,pruned_9_5_33_34,pruned_9_5_35_212,trivial⟩

theorem pruned_9_7_31_49 : possible 9 7 31 49 = false :=
  by decide +kernel

theorem pruned_9_7_31_7 : possible 9 7 31 7 = false :=
  by decide +kernel

theorem pruned_9_7_29_2 : possible 9 7 29 2 = false :=
  prune [(31,4),(31,28),(31,196),(32,5),(33,3),(33,51)] (by decide +kernel)
    ⟨pruned_9_6_31_4,pruned_9_6_31_28,pruned_9_6_31_196,pruned_9_6_32_5,pruned_9_6_33_3,pruned_9_6_33_51,trivial⟩

theorem pruned_9_8_27_120 : possible 9 8 27 120 = false :=
  by decide +kernel

theorem pruned_9_8_27_60 : possible 9 8 27 60 = false :=
  by decide +kernel

theorem pruned_9_8_27_40 : possible 9 8 27 40 = false :=
  by decide +kernel

theorem pruned_9_8_27_30 : possible 9 8 27 30 = false :=
  by decide +kernel

theorem pruned_9_8_27_24 : possible 9 8 27 24 = false :=
  by decide +kernel

theorem pruned_9_8_27_15 : possible 9 8 27 15 = false :=
  by decide +kernel

theorem pruned_9_8_27_12 : possible 9 8 27 12 = false :=
  by decide +kernel

theorem pruned_9_8_27_10 : possible 9 8 27 10 = false :=
  by decide +kernel

theorem pruned_9_8_27_8 : possible 9 8 27 8 = false :=
  by decide +kernel

theorem pruned_9_8_27_5 : possible 9 8 27 5 = false :=
  by decide +kernel

theorem pruned_9_8_27_4 : possible 9 8 27 4 = false :=
  by decide +kernel

theorem pruned_9_8_27_3 : possible 9 8 27 3 = false :=
  by decide +kernel

theorem pruned_9_8_27_2 : possible 9 8 27 2 = false :=
  prune [(29,2),(31,7),(31,49)] (by decide +kernel)
    ⟨pruned_9_7_29_2,pruned_9_7_31_7,pruned_9_7_31_49,trivial⟩

theorem pruned_9_9_24_3 : possible 9 9 24 3 = false :=
  prune [(27,2),(27,3),(27,4),(27,5),(27,8),(27,10),(27,12),(27,15),(27,24),(27,30),(27,40),(27,60),(27,120)] (by decide +kernel)
    ⟨pruned_9_8_27_2,pruned_9_8_27_3,pruned_9_8_27_4,pruned_9_8_27_5,pruned_9_8_27_8,pruned_9_8_27_10,pruned_9_8_27_12,pruned_9_8_27_15,pruned_9_8_27_24,pruned_9_8_27_30,pruned_9_8_27_40,pruned_9_8_27_60,pruned_9_8_27_120,trivial⟩

theorem pruned_9_10_23_41 : possible 9 10 23 41 = false :=
  by decide +kernel

theorem pruned_9_10_22_5 : possible 9 10 22 5 = false :=
  prune [(24,3)] (by decide +kernel)
    ⟨pruned_9_9_24_3,trivial⟩

theorem pruned_9_10_21_26 : possible 9 10 21 26 = false :=
  by decide +kernel

theorem pruned_9_10_21_2 : possible 9 10 21 2 = false :=
  by decide +kernel

theorem pruned_9_11_19_74 : possible 9 11 19 74 = false :=
  by decide +kernel

theorem pruned_9_11_19_37 : possible 9 11 19 37 = false :=
  by decide +kernel

theorem pruned_9_11_19_2 : possible 9 11 19 2 = false :=
  prune [(21,2),(21,26),(22,5),(23,41)] (by decide +kernel)
    ⟨pruned_9_10_21_2,pruned_9_10_21_26,pruned_9_10_22_5,pruned_9_10_23_41,trivial⟩

theorem pruned_9_11_18_9 : possible 9 11 18 9 = false :=
  by decide +kernel

theorem pruned_9_11_17_14 : possible 9 11 17 14 = false :=
  by decide +kernel

theorem pruned_9_12_15_22 : possible 9 12 15 22 = false :=
  by decide +kernel

theorem pruned_9_12_15_11 : possible 9 12 15 11 = false :=
  by decide +kernel

theorem pruned_9_12_15_2 : possible 9 12 15 2 = false :=
  prune [(17,14),(18,9),(19,2),(19,37),(19,74)] (by decide +kernel)
    ⟨pruned_9_11_17_14,pruned_9_11_18_9,pruned_9_11_19_2,pruned_9_11_19_37,pruned_9_11_19_74,trivial⟩

theorem pruned_9_13_13_31 : possible 9 13 13 31 = false :=
  by decide +kernel

theorem pruned_9_13_12_15 : possible 9 13 12 15 = false :=
  by decide +kernel

theorem pruned_9_13_12_3 : possible 9 13 12 3 = false :=
  prune [(15,2),(15,11),(15,22)] (by decide +kernel)
    ⟨pruned_9_12_15_2,pruned_9_12_15_11,pruned_9_12_15_22,trivial⟩

theorem pruned_9_13_11_128 : possible 9 13 11 128 = false :=
  by decide +kernel

theorem pruned_9_14_11_928 : possible 9 14 11 928 = false :=
  by decide +kernel

theorem pruned_9_14_11_64 : possible 9 14 11 64 = false :=
  by decide +kernel

theorem pruned_9_14_11_58 : possible 9 14 11 58 = false :=
  by decide +kernel

theorem pruned_9_14_11_4 : possible 9 14 11 4 = false :=
  by decide +kernel

theorem pruned_9_14_10_7 : possible 9 14 10 7 = false :=
  by decide +kernel

theorem pruned_9_14_9_2 : possible 9 14 9 2 = false :=
  prune [(11,128),(12,3),(12,15),(13,31)] (by decide +kernel)
    ⟨pruned_9_13_11_128,pruned_9_13_12_3,pruned_9_13_12_15,pruned_9_13_13_31,trivial⟩

theorem pruned_9_15_9_27 : possible 9 15 9 27 = false :=
  by decide +kernel

theorem pruned_9_15_9_3 : possible 9 15 9 3 = false :=
  prune [(11,4),(11,58),(11,64),(11,928)] (by decide +kernel)
    ⟨pruned_9_14_11_4,pruned_9_14_11_58,pruned_9_14_11_64,pruned_9_14_11_928,trivial⟩

theorem pruned_9_15_7_100 : possible 9 15 7 100 = false :=
  by decide +kernel

theorem pruned_9_15_7_20 : possible 9 15 7 20 = false :=
  by decide +kernel

theorem pruned_9_15_7_4 : possible 9 15 7 4 = false :=
  prune [(9,2),(10,7)] (by decide +kernel)
    ⟨pruned_9_14_9_2,pruned_9_14_10_7,trivial⟩

theorem pruned_9_16_7_5 : possible 9 16 7 5 = false :=
  prune [(9,3)] (by decide +kernel)
    ⟨pruned_9_15_9_3,trivial⟩

theorem pruned_9_16_5_2 : possible 9 16 5 2 = false :=
  prune [(7,4),(7,20),(7,100),(9,27)] (by decide +kernel)
    ⟨pruned_9_15_7_4,pruned_9_15_7_20,pruned_9_15_7_100,pruned_9_15_9_27,trivial⟩

theorem pruned_9_17_3_14 : possible 9 17 3 14 = false :=
  by decide +kernel

theorem pruned_9_17_3_2 : possible 9 17 3 2 = false :=
  prune [(5,2),(7,5)] (by decide +kernel)
    ⟨pruned_9_16_5_2,pruned_9_16_7_5,trivial⟩

theorem pruned_9_18_0_9 : possible 9 18 0 9 = false :=
  prune [(3,2),(3,14)] (by decide +kernel)
    ⟨pruned_9_17_3_2,pruned_9_17_3_14,trivial⟩
end

section
theorem pruned_100_18_0_100 : possible 100 18 0 100 = false :=
  by decide +kernel

theorem pruned_99_18_0_99 : possible 99 18 0 99 = false :=
  by decide +kernel

theorem pruned_98_18_0_98 : possible 98 18 0 98 = false :=
  by decide +kernel

theorem pruned_97_18_0_97 : possible 97 18 0 97 = false :=
  by decide +kernel

theorem pruned_96_18_0_96 : possible 96 18 0 96 = false :=
  by decide +kernel

theorem pruned_95_18_0_95 : possible 95 18 0 95 = false :=
  by decide +kernel

theorem pruned_94_18_0_94 : possible 94 18 0 94 = false :=
  by decide +kernel

theorem pruned_93_18_0_93 : possible 93 18 0 93 = false :=
  by decide +kernel

theorem pruned_92_18_0_92 : possible 92 18 0 92 = false :=
  by decide +kernel

theorem pruned_91_18_0_91 : possible 91 18 0 91 = false :=
  by decide +kernel

theorem pruned_90_18_0_90 : possible 90 18 0 90 = false :=
  by decide +kernel

theorem pruned_89_18_0_89 : possible 89 18 0 89 = false :=
  by decide +kernel

theorem pruned_88_18_0_88 : possible 88 18 0 88 = false :=
  by decide +kernel

theorem pruned_87_18_0_87 : possible 87 18 0 87 = false :=
  by decide +kernel

theorem pruned_86_18_0_86 : possible 86 18 0 86 = false :=
  by decide +kernel

theorem pruned_85_18_0_85 : possible 85 18 0 85 = false :=
  by decide +kernel

theorem pruned_84_18_0_84 : possible 84 18 0 84 = false :=
  by decide +kernel

theorem pruned_83_18_0_83 : possible 83 18 0 83 = false :=
  by decide +kernel

theorem pruned_82_18_0_82 : possible 82 18 0 82 = false :=
  by decide +kernel

theorem pruned_81_18_0_81 : possible 81 18 0 81 = false :=
  by decide +kernel

theorem pruned_80_18_0_80 : possible 80 18 0 80 = false :=
  by decide +kernel

theorem pruned_79_18_0_79 : possible 79 18 0 79 = false :=
  by decide +kernel

theorem pruned_78_18_0_78 : possible 78 18 0 78 = false :=
  by decide +kernel

theorem pruned_77_18_0_77 : possible 77 18 0 77 = false :=
  by decide +kernel

theorem pruned_76_18_0_76 : possible 76 18 0 76 = false :=
  by decide +kernel

theorem pruned_75_18_0_75 : possible 75 18 0 75 = false :=
  by decide +kernel

theorem pruned_74_18_0_74 : possible 74 18 0 74 = false :=
  by decide +kernel

theorem pruned_73_18_0_73 : possible 73 18 0 73 = false :=
  by decide +kernel

theorem pruned_72_18_0_72 : possible 72 18 0 72 = false :=
  by decide +kernel

theorem pruned_71_18_0_71 : possible 71 18 0 71 = false :=
  by decide +kernel

theorem pruned_70_18_0_70 : possible 70 18 0 70 = false :=
  by decide +kernel

theorem pruned_69_18_0_69 : possible 69 18 0 69 = false :=
  by decide +kernel

theorem pruned_68_18_0_68 : possible 68 18 0 68 = false :=
  by decide +kernel

theorem pruned_67_18_0_67 : possible 67 18 0 67 = false :=
  by decide +kernel

theorem pruned_66_18_0_66 : possible 66 18 0 66 = false :=
  by decide +kernel

theorem pruned_65_18_0_65 : possible 65 18 0 65 = false :=
  by decide +kernel

theorem pruned_64_18_0_64 : possible 64 18 0 64 = false :=
  by decide +kernel

theorem pruned_63_18_0_63 : possible 63 18 0 63 = false :=
  by decide +kernel

theorem pruned_62_18_0_62 : possible 62 18 0 62 = false :=
  by decide +kernel

theorem pruned_61_18_0_61 : possible 61 18 0 61 = false :=
  by decide +kernel

theorem pruned_60_18_0_60 : possible 60 18 0 60 = false :=
  by decide +kernel

theorem pruned_59_18_0_59 : possible 59 18 0 59 = false :=
  by decide +kernel

theorem pruned_58_18_0_58 : possible 58 18 0 58 = false :=
  by decide +kernel

theorem pruned_57_18_0_57 : possible 57 18 0 57 = false :=
  by decide +kernel

theorem pruned_56_18_0_56 : possible 56 18 0 56 = false :=
  by decide +kernel

theorem pruned_55_18_0_55 : possible 55 18 0 55 = false :=
  by decide +kernel

theorem pruned_54_18_0_54 : possible 54 18 0 54 = false :=
  by decide +kernel

theorem pruned_53_18_0_53 : possible 53 18 0 53 = false :=
  by decide +kernel

theorem pruned_52_18_0_52 : possible 52 18 0 52 = false :=
  by decide +kernel

theorem pruned_51_18_0_51 : possible 51 18 0 51 = false :=
  by decide +kernel

theorem pruned_50_18_0_50 : possible 50 18 0 50 = false :=
  by decide +kernel

theorem pruned_49_18_0_49 : possible 49 18 0 49 = false :=
  by decide +kernel

theorem pruned_48_18_0_48 : possible 48 18 0 48 = false :=
  by decide +kernel

theorem pruned_47_18_0_47 : possible 47 18 0 47 = false :=
  by decide +kernel

theorem pruned_46_18_0_46 : possible 46 18 0 46 = false :=
  by decide +kernel

theorem pruned_45_18_0_45 : possible 45 18 0 45 = false :=
  by decide +kernel

theorem pruned_44_18_0_44 : possible 44 18 0 44 = false :=
  by decide +kernel

theorem pruned_43_18_0_43 : possible 43 18 0 43 = false :=
  by decide +kernel

theorem pruned_42_18_0_42 : possible 42 18 0 42 = false :=
  by decide +kernel

theorem pruned_41_18_0_41 : possible 41 18 0 41 = false :=
  by decide +kernel

theorem pruned_40_18_0_40 : possible 40 18 0 40 = false :=
  by decide +kernel

theorem pruned_39_18_0_39 : possible 39 18 0 39 = false :=
  by decide +kernel

theorem pruned_38_18_0_38 : possible 38 18 0 38 = false :=
  by decide +kernel

theorem pruned_37_18_0_37 : possible 37 18 0 37 = false :=
  by decide +kernel

theorem pruned_36_18_0_36 : possible 36 18 0 36 = false :=
  by decide +kernel

theorem pruned_35_18_0_35 : possible 35 18 0 35 = false :=
  by decide +kernel

theorem pruned_34_18_0_34 : possible 34 18 0 34 = false :=
  by decide +kernel

theorem pruned_33_18_0_33 : possible 33 18 0 33 = false :=
  by decide +kernel

theorem pruned_32_18_0_32 : possible 32 18 0 32 = false :=
  by decide +kernel

theorem pruned_31_18_0_31 : possible 31 18 0 31 = false :=
  by decide +kernel

theorem pruned_30_18_0_30 : possible 30 18 0 30 = false :=
  by decide +kernel

theorem pruned_29_18_0_29 : possible 29 18 0 29 = false :=
  by decide +kernel

theorem pruned_28_18_0_28 : possible 28 18 0 28 = false :=
  by decide +kernel

theorem pruned_27_18_0_27 : possible 27 18 0 27 = false :=
  by decide +kernel

theorem pruned_26_18_0_26 : possible 26 18 0 26 = false :=
  by decide +kernel

theorem pruned_25_18_0_25 : possible 25 18 0 25 = false :=
  by decide +kernel

theorem pruned_24_18_0_24 : possible 24 18 0 24 = false :=
  by decide +kernel

theorem pruned_23_18_0_23 : possible 23 18 0 23 = false :=
  by decide +kernel

theorem pruned_22_18_0_22 : possible 22 18 0 22 = false :=
  by decide +kernel

theorem pruned_21_18_0_21 : possible 21 18 0 21 = false :=
  by decide +kernel

theorem pruned_20_18_0_20 : possible 20 18 0 20 = false :=
  by decide +kernel

theorem pruned_19_18_0_19 : possible 19 18 0 19 = false :=
  by decide +kernel

theorem pruned_18_18_0_18 : possible 18 18 0 18 = false :=
  by decide +kernel

theorem pruned_17_18_0_17 : possible 17 18 0 17 = false :=
  by decide +kernel

theorem pruned_16_18_0_16 : possible 16 18 0 16 = false :=
  by decide +kernel

theorem pruned_15_18_0_15 : possible 15 18 0 15 = false :=
  by decide +kernel

theorem pruned_14_18_0_14 : possible 14 18 0 14 = false :=
  by decide +kernel

theorem pruned_13_18_0_13 : possible 13 18 0 13 = false :=
  by decide +kernel

theorem pruned_12_18_0_12 : possible 12 18 0 12 = false :=
  by decide +kernel

theorem pruned_11_18_0_11 : possible 11 18 0 11 = false :=
  by decide +kernel

theorem pruned_10_18_0_10 : possible 10 18 0 10 = false :=
  by decide +kernel

theorem pruned_8_9_24_320 : possible 8 9 24 320 = false :=
  by decide +kernel

theorem pruned_8_9_24_64 : possible 8 9 24 64 = false :=
  by decide +kernel

theorem pruned_8_9_23_39 : possible 8 9 23 39 = false :=
  by decide +kernel

theorem pruned_8_9_23_3 : possible 8 9 23 3 = false :=
  by decide +kernel

theorem pruned_8_9_22_2 : possible 8 9 22 2 = false :=
  by decide +kernel

theorem pruned_8_10_21_37 : possible 8 10 21 37 = false :=
  by decide +kernel

theorem pruned_8_10_20_36 : possible 8 10 20 36 = false :=
  by decide +kernel

theorem pruned_8_10_20_12 : possible 8 10 20 12 = false :=
  by decide +kernel

theorem pruned_8_10_20_4 : possible 8 10 20 4 = false :=
  prune [(22,2),(23,3),(23,39),(24,64),(24,320)] (by decide +kernel)
    ⟨pruned_8_9_22_2,pruned_8_9_23_3,pruned_8_9_23_39,pruned_8_9_24_64,pruned_8_9_24_320,trivial⟩

theorem pruned_8_11_20_9 : possible 8 11 20 9 = false :=
  by decide +kernel

theorem pruned_8_11_19_5 : possible 8 11 19 5 = false :=
  by decide +kernel

theorem pruned_8_11_18_34 : possible 8 11 18 34 = false :=
  by decide +kernel

theorem pruned_8_11_18_2 : possible 8 11 18 2 = false :=
  prune [(20,4),(20,12),(20,36),(21,37)] (by decide +kernel)
    ⟨pruned_8_10_20_4,pruned_8_10_20_12,pruned_8_10_20_36,pruned_8_10_21_37,trivial⟩

theorem pruned_8_12_16_2 : possible 8 12 16 2 = false :=
  prune [(18,2),(18,34),(19,5),(20,9)] (by decide +kernel)
    ⟨pruned_8_11_18_2,pruned_8_11_18_34,pruned_8_11_19_5,pruned_8_11_20_9,trivial⟩

theorem pruned_8_12_14_30 : possible 8 12 14 30 = false :=
  by decide +kernel

theorem pruned_8_12_14_6 : possible 8 12 14 6 = false :=
  by decide +kernel

theorem pruned_8_13_12_2 : possible 8 13 12 2 = false :=
  prune [(14,6),(14,30),(16,2)] (by decide +kernel)
    ⟨pruned_8_12_14_6,pruned_8_12_14_30,pruned_8_12_16_2,trivial⟩

theorem pruned_8_14_9_25 : possible 8 14 9 25 = false :=
  by decide +kernel

theorem pruned_8_14_9_5 : possible 8 14 9 5 = false :=
  by decide +kernel

theorem pruned_8_14_8_48 : possible 8 14 8 48 = false :=
  by decide +kernel

theorem pruned_8_14_8_16 : possible 8 14 8 16 = false :=
  prune [(12,2)] (by decide +kernel)
    ⟨pruned_8_13_12_2,trivial⟩

theorem pruned_8_15_8_24 : possible 8 15 8 24 = false :=
  by decide +kernel

theorem pruned_8_15_7_23 : possible 8 15 7 23 = false :=
  by decide +kernel

theorem pruned_8_15_6_2 : possible 8 15 6 2 = false :=
  prune [(8,16),(8,48),(9,5),(9,25)] (by decide +kernel)
    ⟨pruned_8_14_8_16,pruned_8_14_8_48,pruned_8_14_9_5,pruned_8_14_9_25,trivial⟩

theorem pruned_8_16_5_7 : possible 8 16 5 7 = false :=
  by decide +kernel

theorem pruned_8_16_4_4 : possible 8 16 4 4 = false :=
  prune [(6,2),(7,23),(8,24)] (by decide +kernel)
    ⟨pruned_8_15_6_2,pruned_8_15_7_23,pruned_8_15_8_24,trivial⟩

theorem pruned_8_17_2_6 : possible 8 17 2 6 = false :=
  prune [(4,4),(5,7)] (by decide +kernel)
    ⟨pruned_8_16_4_4,pruned_8_16_5_7,trivial⟩

theorem pruned_8_18_0_8 : possible 8 18 0 8 = false :=
  prune [(2,6)] (by decide +kernel)
    ⟨pruned_8_17_2_6,trivial⟩

theorem pruned_7_18_0_7 : possible 7 18 0 7 = false :=
  by decide +kernel

theorem pruned_6_18_0_6 : possible 6 18 0 6 = false :=
  by decide +kernel

theorem pruned_5_17_2_3 : possible 5 17 2 3 = false :=
  by decide +kernel

theorem pruned_5_18_0_5 : possible 5 18 0 5 = false :=
  prune [(2,3)] (by decide +kernel)
    ⟨pruned_5_17_2_3,trivial⟩

theorem pruned_4_17_4_12 : possible 4 17 4 12 = false :=
  by decide +kernel

theorem pruned_4_17_3_11 : possible 4 17 3 11 = false :=
  by decide +kernel

theorem pruned_4_17_2_10 : possible 4 17 2 10 = false :=
  by decide +kernel

theorem pruned_4_17_2_2 : possible 4 17 2 2 = false :=
  by decide +kernel

theorem pruned_4_18_0_4 : possible 4 18 0 4 = false :=
  prune [(2,2),(2,10),(3,11),(4,12)] (by decide +kernel)
    ⟨pruned_4_17_2_2,pruned_4_17_2_10,pruned_4_17_3_11,pruned_4_17_4_12,trivial⟩

theorem pruned_3_17_3_3 : possible 3 17 3 3 = false :=
  by decide +kernel

theorem pruned_3_18_0_3 : possible 3 18 0 3 = false :=
  prune [(3,3)] (by decide +kernel)
    ⟨pruned_3_17_3_3,trivial⟩

theorem pruned_2_16_6_80 : possible 2 16 6 80 = false :=
  by decide +kernel

theorem pruned_2_16_6_16 : possible 2 16 6 16 = false :=
  by decide +kernel

theorem pruned_2_16_4_2 : possible 2 16 4 2 = false :=
  by decide +kernel

theorem pruned_2_17_3_7 : possible 2 17 3 7 = false :=
  by decide +kernel

theorem pruned_2_17_2_12 : possible 2 17 2 12 = false :=
  by decide +kernel

theorem pruned_2_17_2_4 : possible 2 17 2 4 = false :=
  prune [(4,2),(6,16),(6,80)] (by decide +kernel)
    ⟨pruned_2_16_4_2,pruned_2_16_6_16,pruned_2_16_6_80,trivial⟩

theorem pruned_2_18_0_2 : possible 2 18 0 2 = false :=
  prune [(2,4),(2,12),(3,7)] (by decide +kernel)
    ⟨pruned_2_17_2_4,pruned_2_17_2_12,pruned_2_17_3_7,trivial⟩
end

section
def sweep (k : ℕ) : ℕ → Prop
  | 0 => True
  | l+1 => possible k 18 0 k = false ∧ sweep (k+1) l

theorem sweep_all : sweep 2 99 :=
  ⟨pruned_2_18_0_2,pruned_3_18_0_3,pruned_4_18_0_4,pruned_5_18_0_5,
    pruned_6_18_0_6,pruned_7_18_0_7,pruned_8_18_0_8,pruned_9_18_0_9,
    pruned_10_18_0_10,pruned_11_18_0_11,pruned_12_18_0_12,pruned_13_18_0_13,
    pruned_14_18_0_14,pruned_15_18_0_15,pruned_16_18_0_16,pruned_17_18_0_17,
    pruned_18_18_0_18,pruned_19_18_0_19,pruned_20_18_0_20,pruned_21_18_0_21,
    pruned_22_18_0_22,pruned_23_18_0_23,pruned_24_18_0_24,pruned_25_18_0_25,
    pruned_26_18_0_26,pruned_27_18_0_27,pruned_28_18_0_28,pruned_29_18_0_29,
    pruned_30_18_0_30,pruned_31_18_0_31,pruned_32_18_0_32,pruned_33_18_0_33,
    pruned_34_18_0_34,pruned_35_18_0_35,pruned_36_18_0_36,pruned_37_18_0_37,
    pruned_38_18_0_38,pruned_39_18_0_39,pruned_40_18_0_40,pruned_41_18_0_41,
    pruned_42_18_0_42,pruned_43_18_0_43,pruned_44_18_0_44,pruned_45_18_0_45,
    pruned_46_18_0_46,pruned_47_18_0_47,pruned_48_18_0_48,pruned_49_18_0_49,
    pruned_50_18_0_50,pruned_51_18_0_51,pruned_52_18_0_52,pruned_53_18_0_53,
    pruned_54_18_0_54,pruned_55_18_0_55,pruned_56_18_0_56,pruned_57_18_0_57,
    pruned_58_18_0_58,pruned_59_18_0_59,pruned_60_18_0_60,pruned_61_18_0_61,
    pruned_62_18_0_62,pruned_63_18_0_63,pruned_64_18_0_64,pruned_65_18_0_65,
    pruned_66_18_0_66,pruned_67_18_0_67,pruned_68_18_0_68,pruned_69_18_0_69,
    pruned_70_18_0_70,pruned_71_18_0_71,pruned_72_18_0_72,pruned_73_18_0_73,
    pruned_74_18_0_74,pruned_75_18_0_75,pruned_76_18_0_76,pruned_77_18_0_77,
    pruned_78_18_0_78,pruned_79_18_0_79,pruned_80_18_0_80,pruned_81_18_0_81,
    pruned_82_18_0_82,pruned_83_18_0_83,pruned_84_18_0_84,pruned_85_18_0_85,
    pruned_86_18_0_86,pruned_87_18_0_87,pruned_88_18_0_88,pruned_89_18_0_89,
    pruned_90_18_0_90,pruned_91_18_0_91,pruned_92_18_0_92,pruned_93_18_0_93,
    pruned_94_18_0_94,pruned_95_18_0_95,pruned_96_18_0_96,pruned_97_18_0_97,
    pruned_98_18_0_98,pruned_99_18_0_99,pruned_100_18_0_100,trivial⟩

theorem sweep_at {k l i : ℕ} (h : sweep k l) (hl : k ≤ i) (hu : i < k+l) :
    possible i 18 0 i = false := by
  induction l generalizing k with
  | zero => omega
  | succ l ih =>
    rw [sweep] at h
    rcases eq_or_lt_of_le hl with rfl|h₀
    · exact h.1
    exact ih h.2 h₀ (by omega)

theorem pruned {k : ℕ} (hk : 1 < k) (hk' : k ≤ 100) :
    possible k 18 0 k = false := sweep_at sweep_all hk (by omega)
end

section
-- The first main conclusion. Every hit has a multiplier above B at some position from k*p-72 to
-- k*p.
variable {p U V B k : ℕ}

def bounded (k p B : ℕ) := ∀ n r, n+r=k*p → r ≤ 72 → d n ≤ B

theorem Context.survives (f : Context p U V B) (hk : 1 < k) (h : k ≤ 100)
    (hc : bounded k p B) {a n r : ℕ} (hn : n+r=k*p) (hl : r+4*a ≤ 72)
    (hd : 1 < d n) : possible k a r (d n) = true := by
  induction a generalizing n r with
  | zero => rfl
  | succ a ih =>
    have hp := f.size
    have hz := Nat.mul_le_mul_right p (show 1 ≤ k by omega)
    obtain ⟨m,j,t,e⟩ := prev (by omega) hd
    have hj := e.caps
    have he := e.eqn
    have hr : m + (r+j) = k*p := by omega
    obtain ⟨h₀,h₁⟩ := f.test e hk h hn (by omega) (hc _ _ hr (by omega))
    exact can_enter e hk h₀ h₁ (ih hr (by omega) e.left)

theorem Context.escape (f : Context p U V B) (hk : 1 < k) (he : b (k*p)=p) :
    ∃ n r, n+r=k*p ∧ r ≤ 72 ∧ B < d n := by
  by_contra! hf
  have hc : bounded k p B := hf
  have hs := f.size
  have hz := Nat.mul_le_mul_right p (show 1 ≤ k by omega)
  have hd := hit (by omega) hk he
  have hk' : 1 < d (k*p) := by omega
  obtain ⟨m,j,t,e⟩ := prev (by omega) hk'
  have hj := e.caps
  have hm := e.eqn
  obtain ⟨s,i,u,v⟩ := prev (by omega) e.left
  have hii := v.caps
  have hh := v.eqn
  have hl := f.small e v (hc m j hm.symm (by omega))
    (hc s (i+j) (by omega) (by omega)) rfl he hk
  have ht := f.survives hk hl hc (a := 18) (r := 0) (Nat.add_zero _) (by decide) hk'
  rw [hd,pruned hk hl] at ht
  contradiction
end

end OEISA396785
