/-
Developed by Chen Yanxi (@yxchen-leo) with OpenAI Codex.
Ported and extended from Left to Solve, PR #416684 (b2cf4b7c1c159aa7f17e7a892832dfd81b4f7642).
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Apache-2.0. See notices/left-to-solve/SOURCE.md for the statement and the changes.
-/
module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Order.WellFoundedSet

/-!
# The division steps of A381466 and a decision procedure for A396785

The statement was formalized for Left to Solve by Sudharsan Rajendiran. At a division step kp
that returns p, the multiplier k is bounded by 6p - 2. Three consecutive division steps yield
the additional bound k² ≤ 4000000p. The Boolean scan is exact for all natural inputs.
-/

@[expose] public section

open Finset

namespace OEISA396785

section
-- The division index n has multiplier d n and output b n. The identity d n * b n = n applies
-- only at division steps.
/-- A381466(n). -/
def b : ℕ → ℕ
  | 0 => 4
  | n + 1 =>
    if Nat.gcd (b n) (n + 1) = 1 then b n + (n + 1) else (n + 1) / Nat.gcd (b n) (n + 1)

/-- `p` belongs to A396785: a prime with `b (k * p) ≠ p` for all `k > 1`. -/
def InSeq (p : ℕ) : Prop := p.Prime ∧ ∀ k : ℕ, 1 < k → b (k * p) ≠ p

def d (n : ℕ) := (b (n-1)).gcd n

theorem step {n : ℕ} (hn : 0 < n) :
    b n = if d n = 1 then b (n-1) + n else n / d n := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [b,d,Nat.succ_sub_one]

theorem div_n (n : ℕ) : d n ∣ n := Nat.gcd_dvd_right _ _

theorem div_prev (n : ℕ) : d n ∣ b (n-1) := Nat.gcd_dvd_left _ _

theorem d_pos {n : ℕ} (h : 0 < n) : 0 < d n :=
  Nat.pos_of_dvd_of_pos (div_n n) h

theorem added {n : ℕ} (hn : 0 < n) (hd : d n = 1) : b n = b (n-1) + n := by
  rw [step hn, ite_eq_left hd]

theorem restored {n : ℕ} (hn : 0 < n) (hd : 1 < d n) : d n * b n = n := by
  rw [step hn, ite_eq_right hd.ne']
  exact Nat.mul_div_cancel' (div_n n)

theorem b_pos (n : ℕ) : 0 < b n := by
  rcases eq_zero_or_pos n with h | h
  · rw [h,b]; decide
  rw [step h]
  split
  · omega
  exact Nat.div_pos (Nat.le_of_dvd h (div_n _)) (d_pos h)

theorem hit {p k : ℕ} (hp : 0 < p) (hk : 1 < k) (h : b (k*p) = p) :
    d (k*p) = k := by
  have hlt : p < k*p := by simpa using Nat.mul_lt_mul_of_pos_right hk hp
  have hh := d_pos (hp.trans hlt)
  by_cases hs : d (k*p) = 1
  · have := added (hp.trans hlt) hs
    omega
  have hr := restored (hp.trans hlt) (by omega)
  rw [h] at hr
  exact Nat.eq_of_mul_eq_mul_right hp hr

theorem next_add {m : ℕ} (hm : 0 < m) (hg : 1 < d m) : d (m+1) = 1 := by
  have hd := div_prev (m+1)
  simp only [Nat.add_sub_cancel] at hd
  have hn : d (m+1) ∣ m := hd.trans ⟨d m, by rw [mul_comm,restored hm hg]⟩
  exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right hn).mp (div_n _))
end

section
-- There cannot be four consecutive additions. Between successive divisions the gaps and
-- triangular corrections are (2,1), (3,3), (4,6).
theorem odd_before {m : ℕ} (hm : m % 2 = 0) (h : d m = 1) :
    b (m-1) % 2 = 1 := by
  by_contra! hn
  have hd : 2 ∣ d m := Nat.dvd_gcd (by omega) (by omega)
  omega

theorem even_gap {m : ℕ} (h : 0 < m) (hm : m % 2 = 0) (h₁ : d m = 1)
    (h₂ : d (m+1) = 1) (h₃ : d (m+2) = 1) : False := by
  have ha := odd_before hm h₁
  have hb := odd_before (m := m+2) (by omega) h₃
  have hc := added h h₁
  have he := added (show 0 < m+1 by omega) h₂
  rw [Nat.add_sub_cancel] at he
  rw [show m+2-1 = m+1 by omega] at hb
  omega

theorem short_run {m : ℕ} (h : 0 < m)
    (h₁ : d m = 1) (h₂ : d (m+1) = 1) (h₃ : d (m+2) = 1) (h₄ : d (m+3) = 1) :
    False := by
  by_cases he : m%2 = 0
  · exact even_gap h he h₁ h₂ h₃
  exact even_gap (m := m+1) (by omega) (by omega) h₂ h₃ h₄

structure Link (m n j t : ℕ) : Prop where
  pos : 0 < m
  left : 1 < d m
  right : 1 < d n
  eqn : n = m + j
  kind : (j = 2 ∧ t = 1) ∨ (j = 3 ∧ t = 3) ∨ (j = 4 ∧ t = 6)
  balance : b (n-1) + t = b m + (j-1)*n

theorem prev_aux {m : ℕ} (hm : 0 < m) (hd : 1 < d (m+4)) :
    ∃ s j t, Link s (m+4) j t := by
  have he : d (m+3) = 1 := by
    have hp := d_pos (by omega : 0 < m+3)
    by_contra hn
    have ha := next_add (m := m+3) (by omega) (by omega)
    exact hd.ne' ha
  have h₃ := added (by omega : 0 < m+3) he
  rw [show m+3-1=m+2 by omega] at h₃
  have hr : m+4-1=m+3 := by omega
  have e₂ := d_pos (by omega : 0 < m+2)
  rcases eq_or_lt_of_le (show 1 ≤ _ from e₂) with h₂ | h₂
  · have ha := added (by omega : 0 < m+2) h₂.symm
    rw [show m+2-1=m+1 by omega] at ha
    have e₁ := d_pos (by omega : 0 < m+1)
    rcases eq_or_lt_of_le (show 1 ≤ _ from e₁) with h₁ | h₁
    · have hb := added (by omega : 0 < m+1) h₁.symm
      rw [Nat.add_sub_cancel] at hb
      have h₀ : 1 < d m := lt_of_le_of_ne (show 1 ≤ d m from d_pos hm)
        (fun h => short_run hm h.symm h₁.symm h₂.symm he)
      refine ⟨m,4,6,hm,h₀,hd,rfl,.inr (.inr ⟨rfl,rfl⟩),?_⟩
      rw [hr]
      omega
    refine ⟨m+1,3,3,by omega,h₁,hd,rfl,.inr (.inl ⟨rfl,rfl⟩),?_⟩
    rw [hr]
    omega
  refine ⟨m+2,2,1,by omega,h₂,hd,rfl,.inl ⟨rfl,rfl⟩,?_⟩
  rw [hr]
  omega

theorem prev {n : ℕ} (hn : 4 < n) (hd : 1 < d n) : ∃ m j t, Link m n j t := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m + 4 := ⟨n-4,by omega⟩
  exact prev_aux (by omega) hd
end

section
-- Local transfer and the elementary linear cutoff. The latter is also recorded in A396785.
variable {m n j t : ℕ}

theorem Link.caps (h : Link m n j t) : 2 ≤ j ∧ j ≤ 4 ∧ 1 ≤ t ∧ t ≤ 6 := by
  have := h.kind
  omega

theorem Link.congr (h : Link m n j t) : b m ≡ t [MOD d n] := by
  have u := (Nat.modEq_zero_iff_dvd.mpr (div_prev n)).add_right t
  have v := ((Nat.modEq_zero_iff_dvd.mpr (div_n n)).mul_left (j-1)).add_left (b m)
  rw [h.balance,zero_add] at u
  rw [mul_zero,add_zero] at v
  exact v.symm.trans u

theorem Link.divisor (h : Link m n j t) : d n ∣ t * d m + j := by
  have u := (h.congr.mul_right (d m)).add_right j
  rw [mul_comm (b m),restored h.pos h.left, ← h.eqn] at u
  exact (u.dvd_iff dvd_rfl).mp (div_n n)

theorem Link.bound (h : Link m n j t) : d n ≤ 6 * d m + 4 := by
  obtain ⟨hj,hj',ht,ht'⟩ := h.caps
  apply (Nat.le_of_dvd (by omega : 0 < t*d m+j) h.divisor).trans
  gcongr

theorem Link.output_one (h : Link m n j t) (he : b m = t) : b n = 1 := by
  have hr := h.balance
  rw [he,add_comm t] at hr
  have hd : n ∣ b (n-1) := ⟨j-1,by rw [mul_comm]; exact Nat.add_right_cancel hr⟩
  have hp : 0 < n := by have := h.pos; have := h.eqn; omega
  rw [step hp,ite_eq_right h.right.ne',d,Nat.gcd_eq_right_iff_dvd.mpr hd,Nat.div_self hp]

theorem Link.jump (h : Link m n j t) (hp : 1 < b n) :
    d n ≤ b m + 6 := by
  have hu := h.caps
  by_contra! hf
  have he := h.congr.eq_of_lt_of_lt (by omega) (by omega)
  exact hp.ne' (h.output_one he)

theorem Link.left_lt (h : Link m n j t) (hp : 1 < b n) (hk : 6 < d n) :
    d m < b n := by
  have hs : d n ≤ b m := by
    by_contra! hf
    exact hp.ne' (h.output_one (h.congr.eq_of_lt_of_lt hf (h.caps.2.2.2.trans_lt hk)))
  have hmn : m < n := by have := h.eqn; have := h.caps; omega
  have he := restored (h.pos.trans hmn) h.right
  have hf : d n * d m < d n * b n := calc
    _ ≤ b m * d m := Nat.mul_le_mul_right _ hs
    _ = m := by rw [mul_comm,restored h.pos h.left]
    _ < _ := hmn.trans_eq he.symm
  exact Nat.lt_of_mul_lt_mul_left hf

theorem linear_bound (hn : 0 < n) (hp : 1 < b n) : d n + 2 ≤ 6 * b n := by
  by_cases h : 6 < d n
  · have hu := Nat.le_of_dvd hn (div_n n)
    obtain ⟨m,j,t,hl⟩ := prev (by omega) (by omega : 1 < d n)
    have := hl.bound
    have := hl.left_lt hp h
    omega
  omega

theorem finite_window {p k : ℕ} (hp : 1 < p) (hk : 1 < k) (h : b (k*p) = p) :
    k + 2 ≤ 6 * p := by
  simpa only [h,hit (by omega) hk h] using
    linear_bound (n := k*p) (by positivity) (by rwa [h])

theorem membership_iff (p : ℕ) :
    InSeq p ↔ p.Prime ∧ ∀ k ∈ Icc 2 (6*p-2), b (k*p) ≠ p := by
  constructor
  · exact fun h => ⟨h.1,fun _ hk => h.2 _ (mem_Icc.mp hk).1⟩
  rintro ⟨hp,he⟩
  refine ⟨hp,fun k hk h => he k (mem_Icc.mpr ⟨hk,?_⟩) h⟩
  have := finite_window hp.one_lt hk h
  omega
end

section
def advance (i x : ℕ) : ℕ :=
  if x.gcd i = 1 then x + i else i / x.gcd i

def scan (p : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | l+1, i, x =>
    let y := advance (i+1) x
    if y = p ∧ p < i+1 ∧ p ∣ i+1 then false else scan p l (i+1) y

theorem scan_ok {p l i n : ℕ} (hs : scan p l i (b i) = true)
    (hl : i < n) (hu : n ≤ i+l) (hn : p < n) (hd : p ∣ n) : b n ≠ p := by
  induction l generalizing i with
  | zero => omega
  | succ l ih =>
    have he : advance (i+1) (b i) = b (i+1) := by rw [b,advance]
    rw [scan] at hs
    rw [he] at hs
    split at hs
    · contradiction
    rename_i hf
    rcases eq_or_lt_of_le (show i+1 ≤ n from hl) with hm | hm
    · subst n
      exact fun h => hf ⟨h,hn,hd⟩
    exact ih hs hm (by omega)

theorem check_prime {p : ℕ} (hp : p.Prime) (hs : scan p ((6*p-2)*p) 0 4 = true) :
    InSeq p := by
  refine (membership_iff _).mpr ⟨hp,fun k hk => ?_⟩
  obtain ⟨h1,h2⟩ := mem_Icc.mp hk
  have hl : p < k*p := by simpa using Nat.mul_lt_mul_of_pos_right (show 1 < k from h1) hp.pos
  apply scan_ok (i := 0) (l := (6*p-2)*p) _ (hp.pos.trans hl) _ hl (dvd_mul_left _ _)
  · simpa only [b] using hs
  simpa using Nat.mul_le_mul_right p h2
end

section
theorem omitted_seventeen : InSeq 17 :=
  check_prime (by decide) (by decide +kernel)
end

section
theorem scan_complete {p l i : ℕ}
    (hall : ∀ n, i < n → n ≤ i+l → p < n → p ∣ n → b n ≠ p) :
    scan p l i (b i) = true := by
  induction l generalizing i with
  | zero => rfl
  | succ l ih =>
    have he : advance (i+1) (b i) = b (i+1) := by rw [b,advance]
    rw [scan, he]
    split
    · rename_i hf
      exact (hall _ (by omega : i < i+1) (by omega) hf.2.1 hf.2.2 hf.1).elim
    exact ih (fun n h₁ h₂ => hall n (by omega) (by omega))

def member (p : ℕ) : Bool :=
  decide (p.Prime) && scan p ((6*p-2)*p) 0 4

theorem member_correct (p : ℕ) : member p = true ↔ InSeq p := by
  simp only [member,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · exact fun h => check_prime h.1 h.2
  rintro ⟨hp,hu⟩
  refine ⟨hp,scan_complete (i := 0) ?_⟩
  rintro n _ _ hpn ⟨k,rfl⟩
  have hk : 1 < k := by
    by_contra! h
    have := Nat.mul_le_mul_left p h
    omega
  rw [mul_comm p]
  exact hu k hk

theorem member_false (p : ℕ) : member p = false ↔ ¬ InSeq p := by
  simp [← member_correct]

def membershipDecision (p : ℕ) : Decidable (InSeq p) :=
  decidable_of_iff (member p = true) (member_correct _)
end

section
def extendable : Prop := ∀ p, InSeq p → ∃ q, p < q ∧ InSeq q

theorem infinite_iff_extendable : {p : ℕ | InSeq p}.Infinite ↔ extendable := by
  constructor
  · intro h p _
    obtain ⟨q,hq,hl⟩ := h.exists_gt p
    exact ⟨q,hl,hq⟩
  intro h
  by_contra hf
  obtain ⟨p,hp,hm⟩ := Set.Finite.exists_maximalFor
    (fun p : ℕ => p) _ (Set.not_infinite.mp hf) (show {p : ℕ | InSeq p}.Nonempty from
      ⟨17,omitted_seventeen⟩)
  obtain ⟨q,hq,hq'⟩ := h p hp
  exact hq.not_ge (hm hq' hq.le)

def nextAfter (p : ℕ) (h : ∃ q, p < q ∧ InSeq q) : ℕ :=
  Nat.find (p := fun q => p < q ∧ member q = true)
    (by simpa only [member_correct] using h)

theorem nextAfter_spec (p : ℕ) (h : ∃ q, p < q ∧ InSeq q) :
    p < nextAfter p h ∧ InSeq (nextAfter p h) ∧
    ∀ r, p < r → InSeq r → nextAfter p h ≤ r := by
  unfold nextAfter
  generalize_proofs h'
  exact ⟨(Nat.find_spec h').1,(member_correct _).mp (Nat.find_spec h').2,
    fun _ hr he => Nat.find_min' h' ⟨hr,(member_correct _).mpr he⟩⟩
end

section
-- For three successive multipliers g,h,l, write u*g+i = h*a and b(m) = g*q+a. When a is small,
-- cancel g between successive transfers. This gives a positive multiple of l bounded by 264*q.
variable {s m n i j t u : ℕ}

theorem Link.rise (h : Link m n j t) : m < n := by
  have := h.eqn
  have := h.caps
  omega

theorem Link.big (h : Link m n j t) (hp : 1 < b n) (hd : 6 < d n) : d n ≤ b m := by
  by_contra! hf
  exact hp.ne' (h.output_one (h.congr.eq_of_lt_of_lt hf (h.caps.2.2.2.trans_lt hd)))

theorem Link.transfer (h : Link s m i u) (hp : 1 < b m) (hd : 6 < d m) :
    ∃ q a, 0 < q ∧ 0 < a ∧ b s = u + d m*q ∧ u*d s+i = d m*a ∧ b m = d s*q+a := by
  have hbs : u < b s := lt_of_le_of_lt h.caps.2.2.2 (hd.trans_le (h.big hp hd))
  obtain ⟨q,hq⟩ := (Nat.modEq_iff_dvd' hbs.le).mp h.congr.symm
  have hb : b s = u+d m*q := by omega
  obtain ⟨a,ha⟩ := h.divisor
  have hi := h.caps.1
  refine ⟨q,a,?_,?_,hb,ha,?_⟩
  · by_contra! hf
    rw [Nat.eq_zero_of_le_zero hf,mul_zero] at hq
    omega
  · by_contra! hf
    rw [Nat.eq_zero_of_le_zero hf,mul_zero] at ha
    omega
  apply Nat.eq_of_mul_eq_mul_left (show 0 < d m by omega)
  calc
    _ = m := restored (h.pos.trans h.rise) h.right
    _ = d s*(u+d m*q) + i := by rw [←hb,restored h.pos h.left,h.eqn]
    _ = d m*(d s*q+a) := by rw [mul_add (d m),←ha]; ring

theorem Link.cancel (h : Link m n j t) {g q a z : ℕ}
    (he : u*g+i = d m*a) (hm : b m = g*q+a) (hz : t = a+z) :
    d n ∣ (a*j+i*t)*q+u*t*z := by
  have hi : ((a*j+i*t)*q+u*t*z) + (u*t)*b m =
      (a*q)*(t*d m+j) + (u*t)*t := by
    calc
      _ = (a*j+(u*g+i)*t)*q+u*t*(a+z) := by rw [hm]; ring
      _ = _ := by rw [he,←hz]; ring
  have hd := (Nat.modEq_zero_iff_dvd.mpr h.divisor).mul_left (a*q)
  rw [mul_zero] at hd
  apply Nat.modEq_zero_iff_dvd.mp
  apply Nat.ModEq.add_right_cancel (h.congr.mul_left (u*t))
  rw [hi]
  exact hd.add_right ((u*t)*t)

theorem Link.local_estimate (h : Link m n j t) (f : Link s m i u)
    {q a : ℕ} (hq : 0 < q) (ha : 0 < a)
    (he : u*d s+i = d m*a) (hm : b m = d s*q+a) (hs : a ≤ t) :
    d s*d m*d n ≤ 264*m := by
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le hs
  have ht := h.caps
  have ht' := f.caps
  have h₁ : a*j+i*t ≤ 6*4+4*6 := by gcongr <;> omega
  have h₂ : u*t*z ≤ 6*6*6 := by gcongr <;> omega
  have hd : d n ≤ 264*q := calc
    _ ≤ (a*j+i*t)*q+u*t*z := Nat.le_of_dvd (by have : 0 < j := (by omega); positivity)
      (h.cancel he hm hz)
    _ ≤ 48*q+216 := Nat.add_le_add (Nat.mul_le_mul_right _ h₁) h₂
    _ ≤ _ := by omega
  calc
    _ ≤ d s*d m*(264*q) := Nat.mul_le_mul_left _ hd
    _ = 264*(d m*(d s*q)) := by ring
    _ ≤ 264*(d m*b m) := by rw [hm]; gcongr; omega
    _ = 264*m := by rw [restored h.pos h.left]
end

section
-- If a exceeds the next triangular correction, size cannot increase. Otherwise the preceding
-- cancellation bounds the product of three multipliers. Induction gives d(n)^3 <= 4000000*n
-- whenever the output is greater than one.
def size (m n t : ℕ) := min (t*d m) (6*d n)

theorem cube (n : ℕ) {m j t : ℕ} (h : Link m n j t) (hp : 1 < b n) :
    size m n t ^ 3 ≤ 500000*n := by
  induction n using Nat.strong_induction_on generalizing m j t with
  | h n ih =>
    have hl := h.rise
    have hv := h.caps
    have hx := Nat.mul_le_mul_right (d m) hv.2.2.2
    by_cases H : d m ≤ 6 ∨ d n ≤ 6
    · have hs : size m n t ≤ 36 := by unfold size; omega
      exact (Nat.pow_le_pow_left hs 3).trans (by omega)
    push Not at H
    obtain ⟨h₁,h₂⟩ := H
    have hb : 1 < b m := by have := h.big hp h₂; omega
    obtain ⟨s,i,u,f⟩ := prev (by have := Nat.le_of_dvd h.pos (div_n m); omega)
      (by omega : 1 < d m)
    obtain ⟨q,a,hq,ha,_,he,hm⟩ := f.transfer hb h₁
    rcases le_or_gt a t with hs | hs
    · have hz := h.local_estimate f hq ha he hm hs
      have hsm : size m n t ≤ 6*d m := by unfold size; omega
      have hsn : size m n t ≤ 6*d n := min_le_right _ _
      have hss : size m n t ≤ 48*d s := by have := f.bound; have := f.left; omega
      calc
        _ = size m n t*size m n t*size m n t := by ring
        _ ≤ (48*d s)*(6*d m)*(6*d n) := Nat.mul_le_mul (Nat.mul_le_mul hss hsm) hsn
        _ = 1728*(d s*d m*d n) := by ring
        _ ≤ _ := by omega
    have ht := Nat.mul_le_mul_left (d m) (show t+1 ≤ a from hs)
    rw [mul_add,mul_one,mul_comm (d m) t] at ht
    have hy : size m n t ≤ size s m u := by
      have := f.caps
      unfold size
      omega
    exact (Nat.pow_le_pow_left hy 3).trans ((ih m hl f hb).trans (by omega))

theorem cube_d {n : ℕ} (hn : 0 < n) (hp : 1 < b n) :
    d n ^ 3 ≤ 4000000*n := by
  by_cases he : d n < 8
  · exact (Nat.pow_le_pow_left (by omega : d n ≤ 7) 3).trans (by omega)
  obtain ⟨m,j,t,h⟩ := prev (by have := Nat.le_of_dvd hn (div_n n); omega)
    (by omega : 1 < d n)
  have hc := cube n h hp
  have hu := h.caps
  have hi := Nat.le_of_dvd (show 0 < t*d m+j by omega) h.divisor
  have h₂ : d n ≤ 2*size m n t := by unfold size; omega
  have h₃ := Nat.pow_le_pow_left h₂ 3
  rw [mul_pow] at h₃
  omega

theorem square_window {p k : ℕ} (hp : 1 < p) (hk : 1 < k) (h : b (k*p) = p) :
    k^2 ≤ 4000000*p := by
  have he := cube_d (n := k*p) (by positivity) (by rwa [h])
  rw [hit (by omega) hk h,pow_succ, mul_comm k p, ← mul_assoc] at he
  exact Nat.le_of_mul_le_mul_right he (by omega)

theorem membership_square (p : ℕ) :
    InSeq p ↔ p.Prime ∧ ∀ k, 1 < k → k^2 ≤ 4000000*p → b (k*p) ≠ p := by
  constructor
  · exact fun h => ⟨h.1,fun k hk _ => h.2 k hk⟩
  exact fun h => ⟨h.1,fun k hk he => h.2 k hk (square_window h.1.one_lt hk he) he⟩
end

section
-- Eliminate the exceptional output one by induction and a direct initial segment check.
theorem fall {n : ℕ} (hn : 0 < n) (hd : 1 < d n) : b n ≤ n := by
  have h := Nat.mul_le_mul_right (b n) (show 1 ≤ d n from hd.le)
  rwa [one_mul,restored hn hd] at h

def clean : ℕ → ℕ → ℕ → Bool
  | 0, _, x => decide (1 < x)
  | l+1, i, x => decide (1 < x) && clean l (i+1) (advance (i+1) x)

theorem clean_ok {n l i : ℕ} (h : clean l i (b i) = true) (h₁ : i ≤ n) (h₂ : n ≤ i+l) :
    1 < b n := by
  induction l generalizing i with
  | zero =>
    rw [clean,decide_eq_true_eq] at h
    rwa [show n=i by omega]
  | succ l ih =>
    have he : advance (i+1) (b i) = b (i+1) := by rw [b,advance]
    rw [clean,Bool.and_eq_true,decide_eq_true_eq,he] at h
    rcases eq_or_lt_of_le h₁ with rfl|h₃
    · exact h.1
    exact ih h.2 h₃ (by omega)

theorem above (n : ℕ) : 1 < b n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hl : n ≤ 208
    · exact clean_ok (i := 0) (l := 208) (by decide +kernel) (by omega) (by omega)
    have hn : 0 < n := by omega
    have hd := d_pos hn
    by_contra! hf
    have hn' : b n = 1 := by have := b_pos n; omega
    have hz : 1 < d n := by
      by_contra! h
      have := added hn (by omega)
      omega
    have h₀ := restored hn hz
    rw [hn',mul_one] at h₀
    obtain ⟨m,j,t,h⟩ := prev (by omega) hz
    have h₁ := h.rise
    have h₂ := h.caps
    have hp := ih m h₁
    have hp' := fall h.pos h.left
    have he := h.congr.eq_of_lt_of_lt (by omega) (by omega)
    have hu := linear_bound h.pos hp
    have hw := Nat.mul_le_mul (show d m ≤ 34 by omega) (show b m ≤ 6 by omega)
    rw [restored h.pos h.left] at hw
    have := h.eqn
    omega
end

end OEISA396785
