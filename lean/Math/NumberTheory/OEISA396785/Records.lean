/-
Developed by Chen Yanxi (@yxchen-leo) with OpenAI Codex.
Ported and extended from Left to Solve, PR #416684 (b2cf4b7c1c159aa7f17e7a892832dfd81b4f7642).
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Apache-2.0. See notices/left-to-solve/SOURCE.md for the statement and the changes.
-/
module

public import Math.NumberTheory.OEISA396785.Predecessors
public import Math.Library.NumberTheory.DivisorPower
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Counting records of consecutive divisions and controlling their moduli

A record of 64 transitions at scale t has at most O(t^26) possible descriptions. Each actual
record forces an extra modulus of size at least a constant times t^120. The constants are
uniform over the base moduli.
-/

@[expose] public section

open Finset

open DivisorPower

namespace OEISA396785

section
-- Encode a segment, latest step first, by pairs of gap and multiplier. The earliest multiplier
-- is specified separately.
abbrev Word := List (ℕ × ℕ)

inductive Run : ℕ → ℕ → Word → Prop where
  | nil {n : ℕ} (hn : 0 < n) (hd : 1 < d n) : Run n n []
  | add {s m n j t : ℕ} {L : Word} (h : Link m n j t) (f : Run s m L) :
      Run s n ((j,d n)::L)

def head (g : ℕ) : Word → ℕ
  | [] => g
  | (_,h)::_ => h

variable {s m n j t : ℕ} {L : Word}

theorem Run.basics (e : Run s n L) : 0 < s ∧ 1 < d s ∧ s ≤ n ∧
    1 < d n ∧ n ≤ s+4*L.length ∧ head (d s) L = d n := by
  induction e with
  | nil hp hd => exact ⟨hp,hd,le_rfl,hd,by simp,rfl⟩
  | add h _ ih =>
    have := h.rise
    have := h.eqn
    have := h.caps
    rw [List.length_cons]
    exact ⟨ih.1,ih.2.1,by omega,h.right,by omega,rfl⟩

theorem Link.eight (h : Link m n j t) : d n ≤ 8*d m := by
  have := h.bound
  have := h.left
  omega

theorem Run.growth (e : Run s n L) : d n ≤ 8^L.length * d s := by
  induction e with
  | nil => simp
  | add h _ ih =>
    rw [List.length_cons,pow_succ',mul_assoc]
    exact h.eight.trans (Nat.mul_le_mul_left 8 ih)

theorem trace_back (l : ℕ) (hn : 4*l < n) (hd : 1 < d n) :
    ∃ s L, Run s n L ∧ L.length=l := by
  induction l generalizing n with
  | zero => exact ⟨n,[],.nil (by omega) hd,rfl⟩
  | succ l ih =>
    obtain ⟨m,j,t,h⟩ := prev (by omega) hd
    have := h.eqn
    have := h.caps
    obtain ⟨s,L,e,hL⟩ := ih (n := m) (by omega) h.left
    exact ⟨s,_,.add h e,by rw [List.length_cons,hL]⟩
end

section
-- Relative to a fixed modulus M, only x/gcd(x,M) remains as a divisibility constraint on the
-- quotient of a difference by M.
def remnant (M x : ℕ) := x / x.gcd M

variable {p U V M x y z a b s m n k r : ℕ} {L : Word}

theorem remnant_dvd (M x : ℕ) : remnant M x ∣ x :=
  Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)

theorem remnant_pos (M : ℕ) (hx : 0 < x) : 0 < remnant M x :=
  Nat.pos_of_dvd_of_pos (remnant_dvd _ _) hx

theorem remnant_eq (M x : ℕ) : x.gcd M * remnant M x = x :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)

theorem remnant_of_dvd (hx : 0 < x) (hd : x ∣ M*y) : remnant M x ∣ y := by
  have hp := Nat.gcd_pos_of_pos_left M hx
  apply (Nat.coprime_div_gcd_div_gcd hp).dvd_of_dvd_mul_left
  apply (Nat.mul_dvd_mul_iff_left hp).mp
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left x M),← mul_assoc,
      Nat.mul_div_cancel' (Nat.gcd_dvd_right x M)]
  exact hd

theorem gcd_product (a b x : ℕ) : x.gcd (a*b) ∣ x.gcd a * x.gcd b := by
  obtain ⟨u,v,ha,hb,he⟩ := Nat.dvd_mul.mp (Nat.gcd_dvd_right x (a*b))
  have hx : u*v ∣ x := he ▸ Nat.gcd_dvd_left _ _
  rw [←he]
  exact Nat.mul_dvd_mul (Nat.dvd_gcd ((dvd_mul_right _ _).trans hx) ha)
    (Nat.dvd_gcd ((dvd_mul_left _ _).trans hx) hb)

def mass (M : ℕ) : Word → ℕ
  | [] => 1
  | (_,x)::xs => remnant M x * mass M xs

def period (M : ℕ) : Word → ℕ
  | [] => 1
  | (_,x)::xs => (remnant M x).lcm (period M xs)

theorem period_dvd (M : ℕ) (L : Word) : period M L ∣ mass M L := by
  induction L with
  | nil => exact dvd_rfl
  | cons z L ih =>
    rcases z with ⟨j,g⟩
    rw [period,mass]
    exact Nat.lcm_dvd (dvd_mul_right _ _) (ih.trans (dvd_mul_left _ _))

theorem Run.mass_pos (e : Run s n L) (M : ℕ) : 0 < mass M L := by
  induction e with
  | nil => exact Nat.zero_lt_one
  | add h _ ih =>
    rw [mass]
    exact Nat.mul_pos (remnant_pos M (by have := h.right; omega)) ih
end

section
-- Equal records force one progression. The loss on taking an lcm is bounded independently of
-- the scale since distinct nearby multipliers have gcd bounded by the distance.
variable {M x s n s' n' j g : ℕ} {L : Word}

theorem Run.uncons (e : Run s n ((j,g)::L)) : g = d n ∧
    ∃ m t, Link m n j t ∧ Run s m L := by
  cases e with
  | add h f => exact ⟨rfl,_,_,h,f⟩

theorem period_aligned (e : Run s n L) (f : Run s' n' L) (h : n'=n+M*x) :
    period M L ∣ x := by
  induction L generalizing s n s' n' with
  | nil => exact one_dvd _
  | cons a L ih =>
    rcases a with ⟨j,g⟩
    obtain ⟨hg,m,t,u,e⟩ := e.uncons
    obtain ⟨hg',m',t',v,f⟩ := f.uncons
    rw [period]
    have he := u.eqn
    have hf := v.eqn
    refine Nat.lcm_dvd (remnant_of_dvd (by have := u.right; omega) ?_)
      (ih e f (by omega))
    have h₀ : g ∣ n := by rw [hg]; exact div_n _
    have h₁ : g ∣ n' := by rw [hg']; exact div_n _
    rw [h] at h₁
    exact (Nat.dvd_add_right h₀).mp h₁

theorem Run.overlap (e : Run s n L) (h : n < n') (hl : n' ≤ s+256) (hx : x ∣ n') :
    x.gcd (mass M L) ≤ 256^L.length := by
  induction e with
  | nil => simp [mass]
  | @add m n j t L u f ih =>
    have hs := u.rise
    have hh := f.basics
    have hd : x.gcd (remnant M (d n)) ∣ n :=
      (Nat.gcd_dvd_right _ _).trans ((remnant_dvd _ _).trans (div_n _))
    have hw := Nat.dvd_sub ((Nat.gcd_dvd_left _ _).trans hx) hd
    have hb := Nat.le_of_dvd (by omega : 0 < n'-n) hw
    rw [mass,List.length_cons,pow_succ']
    have h₀ := (remnant_pos M (show 0 < d n by have := u.right; omega))
    have h₁ := f.mass_pos M
    have hp : 0 < x.gcd (remnant M (d n)) * x.gcd (mass M L) :=
      Nat.mul_pos (Nat.gcd_pos_of_pos_right _ h₀) (Nat.gcd_pos_of_pos_right _ h₁)
    exact (Nat.le_of_dvd hp (gcd_product _ _ _)).trans
      (Nat.mul_le_mul (by omega) (ih (hs.trans h)))

theorem Run.period_pos (e : Run s n L) (M : ℕ) : 0 < period M L :=
  Nat.pos_of_dvd_of_pos (period_dvd _ _) (e.mass_pos M)

theorem Run.loss (e : Run s n L) (hl : L.length ≤ 64) (M : ℕ) :
    mass M L ≤ (256^64)^L.length * period M L := by
  induction e with
  | nil => simp [mass,period]
  | @add m n j t L u f ih =>
    rw [List.length_cons] at hl
    have hs := (Run.add u f).basics
    rw [List.length_cons] at hs
    have hd : remnant M (d n) ∣ n := (remnant_dvd _ _).trans (div_n _)
    have ha := f.overlap (M := M) u.rise (by omega) hd
    have h₁ := Nat.gcd_dvd_gcd_of_dvd_right (remnant M (d n)) (period_dvd M L)
    have h₂ := Nat.gcd_pos_of_pos_right (remnant M (d n)) (f.mass_pos M)
    have hu : (remnant M (d n)).gcd (period M L) ≤ 256^64 :=
      ((Nat.le_of_dvd h₂ h₁).trans ha).trans (Nat.pow_le_pow_right (by decide) (by omega))
    rw [mass,period,List.length_cons,pow_succ]
    calc
      _ ≤ remnant M (d n) * ((256^64)^L.length * period M L) :=
        Nat.mul_le_mul_left _ (ih (by omega))
      _ = (256^64)^L.length * (remnant M (d n) * period M L) := by ac_rfl
      _ = (256^64)^L.length * ((remnant M (d n)).gcd (period M L) *
          (remnant M (d n)).lcm (period M L)) := by rw [Nat.gcd_mul_lcm]
      _ ≤ _ := by rw [←mul_assoc]; gcongr
end

section
-- At a pair of adjacent divisions the parts shared with U have product dividing
-- j*(2*k+r+j+t*g). Thus, when both 2-parts are small, the new constraints gain a factor
-- comparable to the last multiplier.
variable {p U V A m n j t k r : ℕ}

theorem common_divisor {x y i g h : ℕ} (hx : x ∣ i) (hx' : x ∣ t*g+j)
    (hy : y ∣ g) (hy' : y ∣ i+j) (hh : h=x*y) : h ∣ j*(i+j+t*g) := by
  obtain ⟨a,ha⟩ := hy
  obtain ⟨b,hb⟩ := hy'
  have hd : x ∣ j*(b+t*a) := by
    have he : i*(t*a)+j*(b+t*a)=b*(t*g+j) := by
      calc
        _ = (i+j)*(t*a)+b*j := by ring
        _ = _ := by rw [hb,ha];ring
    apply (Nat.dvd_add_right (dvd_mul_of_dvd_left hx (t*a))).mp
    rw [he]
    exact dvd_mul_of_dvd_right hx' _
  rw [hh,hb,ha,show j*(y*b+t*(y*a))=j*(b+t*a)*y by ring]
  exact Nat.mul_dvd_mul hd dvd_rfl

theorem Class.pair_low (f : Class p U V) (e : Link m n j t)
    (he : n+r=k*p) (hk : 0 < k) (hA : k+r+1 ≤ A*d n) :
    (d n).gcd U * (d m).gcd U ≤ (64*A+40)*d m := by
  have hi := f.low (div_n n) he
  have hs := e.eqn
  have hh := f.low (div_n m) (show m+(r+j)=k*p by omega)
  rw [←add_assoc] at hh
  have hd := common_divisor hi ((Nat.gcd_dvd_left _ _).trans e.divisor)
    (Nat.gcd_dvd_left _ _) hh rfl
  have h₀ := e.caps
  have h₁ := e.left
  have h₂ := Nat.mul_le_mul_left A e.eight
  rw [mul_left_comm A 8] at h₂
  have ht : t*d m ≤ 6*d m := Nat.mul_le_mul_right _ (by omega)
  refine (Nat.le_of_dvd (by have : 0 < j := (by omega); positivity) hd).trans ?_
  refine (Nat.mul_le_mul_right _ (show j ≤ 4 by omega)).trans ?_
  rw [add_mul,mul_assoc]
  omega

theorem Class.reassemble (f : Class p U V) (x : ℕ) :
    x.gcd U * x.gcd V * remnant (U*V) x = x := by
  rw [← f.coprime.gcd_mul,remnant_eq]

def cost (A : ℕ) := (64*A+40)*(12*12)

theorem Class.pair_bound (f : Class p U V) (e : Link m n j t)
    (he : n+r=k*p) (hk : 0 < k) (hA : k+r+1 ≤ A*d n)
    (h₁ : (d n).gcd V ≤ 12) (h₂ : (d m).gcd V ≤ 12) :
    d n ≤ cost A*(remnant (U*V) (d n)*remnant (U*V) (d m)) := by
  apply Nat.le_of_mul_le_mul_right _ (d_pos e.pos)
  calc
    _ = ((d n).gcd U * (d m).gcd U) * ((d n).gcd V * (d m).gcd V) *
        (remnant (U*V) (d n)*remnant (U*V) (d m)) := by
      conv_lhs => rw [← f.reassemble (d n), ← f.reassemble (d m)]
      ac_rfl
    _ ≤ ((64*A+40)*d m)*(12*12)*(remnant (U*V) (d n)*remnant (U*V) (d m)) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (f.pair_low e he hk hA)
        (Nat.mul_le_mul h₁ h₂))
    _ = _ := by unfold cost; ac_rfl
end

section
-- Among four consecutive divisions at most one multiplier can be divisible by 16. One of the
-- two disjoint pairs is therefore usable.
variable {p U V A a b c e j t i u l v k r : ℕ}

theorem Class.spare (f : Class p U V) (ha : a < b) (hb : b ≤ a+12)
    (hg : 12 < (d b).gcd V) : (d a).gcd V ≤ 12 := by
  rcases f.two_gap (div_n a) (div_n b) (Nat.add_sub_of_le ha.le).symm
    (by omega) with h|h <;> omega

theorem factor_four {x y z w q g C : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hw : 0 < w) (he : q ≤ 64*g)
    (h : q ≤ C*(x*y) ∨ g ≤ C*(z*w)) : q ≤ (64*C)*(x*(y*(z*w))) := by
  rw [←mul_assoc y,←mul_assoc x,←mul_assoc x]
  rcases h with h | h
  · exact h.trans (Nat.mul_le_mul (by omega) (by
      exact (Nat.le_mul_of_pos_right _ hz).trans (Nat.le_mul_of_pos_right _ hw)))
  apply he.trans
  have h' := Nat.mul_le_mul_left 64 h
  rw [←mul_assoc] at h'
  refine h'.trans (Nat.mul_le_mul_left _ ?_)
  rw [mul_assoc (x*y)]
  exact Nat.le_mul_of_pos_left _ (Nat.mul_pos hx hy)

theorem Class.four (f : Class p U V)
    (h : Link b a j t) (h' : Link c b i u) (h'' : Link e c l v)
    (he : a+r=k*p) (hk : 0 < k) (hA : k+r+300 ≤ A*d a) :
    d a ≤ (64*cost (A*64)) *
      (remnant (U*V) (d a)*(remnant (U*V) (d b)*
        (remnant (U*V) (d c)*remnant (U*V) (d e)))) := by
  have ha := h.rise
  have hb := h'.rise
  have hc := h''.rise
  have h₀ := h.eqn
  have h₁ := h'.eqn
  have h₂ := h''.eqn
  have _ := h.caps
  have _ := h'.caps
  have _ := h''.caps
  have hu : d a ≤ 64*d c := by have := h.eight; have := h'.eight; omega
  refine factor_four (remnant_pos _ (by have := h.right; omega))
    (remnant_pos _ (d_pos h.pos)) (remnant_pos _ (d_pos h'.pos))
    (remnant_pos _ (d_pos h''.pos)) hu ?_
  by_cases hy : (d a).gcd V ≤ 12 ∧ (d b).gcd V ≤ 12
  · left
    exact f.pair_bound h he hk (by
      have hw : d a ≤ 64*d a := by omega
      rw [mul_assoc]
      exact le_trans (by omega : k+r+1 ≤ A*d a) (Nat.mul_le_mul_left _ hw)) hy.1 hy.2
  right
  refine f.pair_bound h'' (r := r+j+i) (by omega) hk ?_ ?_ ?_
  · rw [mul_assoc]
    exact le_trans (by omega : k+(r+j+i)+1 ≤ A*d a) (Nat.mul_le_mul_left _ hu)
  · by_cases hx : 12 < (d a).gcd V
    · exact f.spare (by omega) (by omega) hx
    exact f.spare (by omega) (by omega) (by omega : 12 < (d b).gcd V)
  by_cases hx : 12 < (d a).gcd V
  · exact f.spare (by omega) (by omega) hx
  exact f.spare (by omega) (by omega) (by omega : 12 < (d b).gcd V)
end

section
-- Iterate the four-step estimate. There is no dependence on M in the resulting constant.
theorem run_cost (A q : ℕ) : ∃ C : ℕ, ∀ {p U V s n k r : ℕ} {L : Word},
    Class p U V → Run s n L → L.length = 4*q →
    n+r=k*p → 0 < k → k+r+300 ≤ A*d n →
    (d n)^q ≤ C*mass (U*V) L := by
  induction q generalizing A with
  | zero =>
    refine ⟨1,?_⟩
    intro p U V s n k r L f e _ _ _ _
    rw [one_mul,pow_zero]
    exact e.mass_pos _
  | succ q ih =>
    obtain ⟨C,ih⟩ := ih ((A+16)*4096)
    refine ⟨(64*cost (A*64))*(4096^q*C),?_⟩
    intro p U V s n k r L f e hl hn hk ha
    cases e with
    | nil => simp at hl
    | @add m n j t L h e =>
      cases e with
      | nil => simp at hl; omega
      | @add b m i u L h' e =>
        cases e with
        | nil => simp at hl; omega
        | @add c b w v L h'' e =>
          cases e with
          | nil => simp at hl; omega
          | @add a c l z L h₃ e =>
            simp only [List.length_cons] at hl
            have hw := f.four h h' h'' hn hk ha
            have hs : n ≤ a+16 := by
              have := h.eqn; have := h'.eqn; have := h''.eqn; have := h₃.eqn
              have := h.caps; have := h'.caps; have := h''.caps; have := h₃.caps
              omega
            have hd : d n ≤ 4096*d a := by
              have := h.eight; have := h'.eight; have := h''.eight; have := h₃.eight
              omega
            have he : a+(r+(n-a))=k*p := by
              have := h.rise; have := h'.rise; have := h''.rise; have := h₃.rise
              omega
            have hh : k+(r+(n-a))+300 ≤ (A+16)*4096*d a := by
              have h₀ := Nat.mul_le_mul_left (A+16) hd
              rw [←mul_assoc] at h₀
              have := h.right
              rw [add_mul] at h₀
              omega
            have hu := ih f e (by omega) he hk hh
            have hx := Nat.pow_le_pow_left hd q
            rw [mul_pow] at hx
            have hy := hx.trans (Nat.mul_le_mul_left _ hu)
            rw [pow_succ',mass,mass,mass,mass]
            exact (Nat.mul_le_mul hw hy).trans (le_of_eq (by ac_rfl))
end

section
-- Sixty-four steps yield an additional modulus of size at least a constant times t^120,
-- provided the last multiplier is at least t^8.
def extra (M k : ℕ) (L : Word) := remnant k (period M L)

theorem spread : ∃ C : ℕ, 0 < C ∧ ∀ {p U V s n k r t : ℕ} {L : Word},
    Class p U V → Run s n L → L.length = 64 →
    n+r=k*p → 0 < k → k ≤ d n → r ≤ 256*d n → t^8 ≤ d n →
    t^120 ≤ C*extra (U*V) k L := by
  obtain ⟨A,ha⟩ := run_cost 600 16
  refine ⟨(A+1)*(256^64)^64,by positivity,?_⟩
  intro p U V s n k r t L f e hl he hk h₁ h₂ ht
  have hb := ha f e hl he hk (by omega)
  have hu := e.loss hl.le (U*V)
  rw [hl] at hu
  have hc : period (U*V) L ≤ d n * extra (U*V) k L := calc
    _ = (period (U*V) L).gcd k * extra (U*V) k L := (remnant_eq _ _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ ((Nat.le_of_dvd hk (Nat.gcd_dvd_right _ _)).trans h₁)
  calc
    _ = (t^8)^15 := by rw [←pow_mul]
    _ ≤ (d n)^15 := Nat.pow_le_pow_left ht _
    _ ≤ _ := by
      apply Nat.le_of_mul_le_mul_right _ (hk.trans_le h₁)
      rw [←pow_succ]
      refine (hb.trans (Nat.mul_le_mul (Nat.le_succ A)
        (hu.trans (Nat.mul_le_mul_left _ hc)))).trans ?_
      exact le_of_eq (by rw [Nat.succ_eq_add_one]; ac_rfl)

theorem align {p p' M s s' n n' k r : ℕ} {L : Word} (e : Run s n L) (e' : Run s' n' L)
    (he : n+r=k*p) (he' : n'+r=k*p') (hp : p ≡ p' [MOD M]) :
    p ≡ p' [MOD M*extra M k L] := by
  wlog h : p ≤ p' generalizing p p' n n' s s'
  · exact (this e' e he' he hp.symm (le_of_not_ge h)).symm
  obtain ⟨x,hx⟩ := (Nat.modEq_iff_dvd' h).mp hp
  have h₀ : p'=p+M*x := by omega
  have hn : n'=n+M*(k*x) := by rw [h₀,mul_add,mul_left_comm k M] at he'; omega
  have hd := remnant_of_dvd (e.period_pos M) (period_aligned e e' hn)
  rw [Nat.modEq_iff_dvd' h,hx]
  exact Nat.mul_dvd_mul_left _ hd
end

section
-- Starting from a large multiplier h, look back 64 steps. If the earliest multiplier exceeds
-- h^2, restart there. The index decreases strictly.
structure Spot (T p k n r : ℕ) : Prop where
  eqn : n+r=k*p
  high : T^20 ≤ d n
  one : 1 < k
  small : k ≤ d n
  type : k = d n ∨ k^2 ≤ d n
  near : r ≤ 256*d n
  shift : r^16 ≤ 256^16*d n

variable {p U V T k n r s : ℕ} {L : Word}

theorem begin_at (f : Context p U V (T^40)) (hk : 1 < k) (he : b (k*p)=p) :
    ∃ n r, Spot T p k n r := by
  by_cases hl : T^20 ≤ k
  · have hd := hit (by have := f.size; omega : 0 < p) hk he
    exact ⟨k*p,0,rfl,by omega,hk,by omega,.inl hd.symm,by omega,by simp⟩
  obtain ⟨n,r,hn,hr,hd⟩ := f.escape hk he
  have ht := f.pos
  have hh : k^2 ≤ d n :=
    (Nat.pow_le_pow_left (le_of_not_ge hl) 2).trans (by rw [←pow_mul]; exact hd.le)
  have hz : k ≤ k^2 := by simpa using Nat.pow_le_pow_right (show 0 < k by omega) (by decide : 1 ≤ 2)
  have hT : 0 < T := by by_contra! h; rw [Nat.eq_zero_of_le_zero h] at ht; contradiction
  have ha : T^20 ≤ T^40 := Nat.pow_le_pow_right (by omega)
    (by decide : 20 ≤ 40)
  exact ⟨n,r,hn,ha.trans hd.le,hk,hz.trans hh,.inr hh,by omega,
    (Nat.pow_le_pow_left (by omega : r ≤ 256) _).trans
      (Nat.le_mul_of_pos_right _ (by omega))⟩

theorem Spot.high16 (h : Spot T p k n r) (ht : 8^64 ≤ T) : 2^16 ≤ d n := by
  have hh : T ≤ T^20 := by simpa using Nat.pow_le_pow_right (show 0 < T by omega) (by decide : 1 ≤ 20)
  exact (show 2^16 ≤ T by omega).trans (hh.trans h.high)

theorem Spot.move (h : Spot T p k n r) (ht : 8^64 ≤ T) (e : Run s n L)
    (hl : L.length=64) (he : d n^2 < d s) : Spot T p k s (r+(n-s)) := by
  have hs := e.basics
  rw [hl] at hs
  have hu := h.high16 ht
  have hv : 2^16*d n ≤ d n^2 := by rw [sq]; exact Nat.mul_le_mul_right _ hu
  have hh := h.high
  have hn := h.near
  have hf := h.eqn
  have hm := h.small
  refine ⟨by omega,by omega,h.one,by omega,.inr ((Nat.pow_le_pow_left hm 2).trans he.le),
    by omega,?_⟩
  have hi : r+(n-s) ≤ 2*max r 256 := by omega
  have hj : (max r 256)^16 ≤ 256^16*d n := by
    rcases le_total r 256 with h₁|h₁
    · rw [max_eq_right h₁]
      exact Nat.le_mul_of_pos_right _ (by omega)
    rw [max_eq_left h₁]; exact h.shift
  calc
    _ ≤ (2*max r 256)^16 := Nat.pow_le_pow_left hi _
    _ = 2^16*(max r 256)^16 := mul_pow _ _ _
    _ ≤ 2^16*(256^16*d n) := Nat.mul_le_mul_left _ hj
    _ ≤ _ := by omega

theorem Spot.select (h : Spot T p k n r) (ht : 8^64 ≤ T) :
    ∃ s m z L, Spot T p k m z ∧ Run s m L ∧ L.length = 64 ∧ d s ≤ d m^2 := by
  induction n using Nat.strong_induction_on generalizing r with
  | h n ih =>
    have hu := h.high16 ht
    have hn : 0 < n := by
      by_contra! hf
      rw [Nat.eq_zero_of_le_zero hf] at hu
      exact (by decide : ¬2^16 ≤ d 0) hu
    have hh := Nat.le_of_dvd hn (div_n n)
    obtain ⟨s,L,e,hl⟩ := trace_back 64 (by omega : 4*64 < n) (by omega)
    rcases le_or_gt (d s) (d n^2) with he|he
    · exact ⟨s,n,r,L,h,e,hl,he⟩
    have hs : s < n := by
      have h₀ := e.basics.2.2.1
      by_contra! hf
      rw [show s=n by omega] at he
      have hv : d n ≤ d n^2 := by simpa using Nat.pow_le_pow_right (by omega : 0 < d n) (by decide : 1 ≤ 2)
      exact he.not_ge hv
    exact ih s hs (h.move ht e hl he)
end

section
-- Group the earliest multiplier G by t^16 <= G < (t+1)^16. The cubic estimate puts p above a
-- constant times t^32.
def scaleCost : ℕ := 8^64*2^16

theorem scale_pos : 0 < scaleCost := by unfold scaleCost; positivity

theorem shell {G T : ℕ} (hG : 0 < G) (hT : T^16 ≤ G) :
    ∃ t : ℕ, T ≤ t ∧ t^16 ≤ G ∧ G ≤ 2^16*t^16 ∧ 0 < t := by
  let t := Nat.findGreatest (fun x : ℕ => x^16 ≤ G) G
  have hm : t^16 ≤ G := Nat.findGreatest_spec (P := fun x : ℕ => x^16 ≤ G)
    ((Nat.le_self_pow (by decide) T).trans hT) hT
  have hg : ∀ k, t < k → G < k^16 := by
    intro k hk
    by_contra! h
    exact Nat.findGreatest_is_greatest hk ((Nat.le_self_pow (by decide) k).trans h) h
  have hl : T ≤ t := le_of_not_gt fun he => (hg _ he).not_ge hT
  have hp : 0 < t := by
    by_contra! he
    have hh := hg 1 (by omega)
    rw [one_pow] at hh
    omega
  refine ⟨t,hl,hm,?_,hp⟩
  rw [←mul_pow]
  exact (hg _ (show t < 2*t by omega)).le

variable {T p k n r s t : ℕ} {L : Word}

theorem Spot.first_scale (h : Spot T p k n r) (ht : 8^64 ≤ T)
    (e : Run s n L) (hl : L.length=64) : T^16 ≤ d s := by
  have hu := e.growth
  rw [hl] at hu
  have hh : 8^64 ≤ T^4 := ht.trans (Nat.le_self_pow (by decide) T)
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 8^64)
  calc
    _ ≤ T^4*T^16 := Nat.mul_le_mul_right _ hh
    _ = T^20 := (pow_add T 4 16).symm
    _ ≤ _ := h.high.trans hu

theorem Spot.scale_bounds (h : Spot T p k n r)
    (e : Run s n L) (hl : L.length=64) (he : d s ≤ d n^2)
    (ht : 0 < t) (htl : t^16 ≤ d s) (htu : d s ≤ 2^16*t^16) :
    t^8 ≤ d n ∧ r ≤ (256*scaleCost)*t ∧
    (k = head (d s) L ∨ k ≤ scaleCost*t^8) ∧
    t^32 ≤ (4000000*scaleCost)*p := by
  have h₀ := e.growth
  rw [hl] at h₀
  have h₁ : d n ≤ scaleCost * t^16 := by
    unfold scaleCost
    rw [mul_assoc]
    exact h₀.trans (Nat.mul_le_mul_left _ htu)
  have h₂ := h.small
  have hw : scaleCost ≤ scaleCost^2 := Nat.le_self_pow (by decide) _
  have ha : 0 < s := e.basics.1
  have hh := e.basics.2.2.1
  have hz := h.eqn
  refine ⟨?_,?_,?_,?_⟩
  · apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [←pow_mul]
    exact htl.trans he
  · apply (Nat.pow_le_pow_iff_left (by decide : 16 ≠ 0)).mp
    rw [mul_pow,mul_pow,mul_assoc]
    exact h.shift.trans (Nat.mul_le_mul_left _
      (h₁.trans (Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _))))
  · rw [e.basics.2.2.2.2.2]
    refine h.type.imp_right fun hk => ?_
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [mul_pow,←pow_mul]
    exact hk.trans (h₁.trans (Nat.mul_le_mul_right _ hw))
  apply Nat.le_of_mul_le_mul_right _ (show 0 < t^16 by positivity)
  calc
    _ = (t^16)^3 := by rw [←pow_add,←pow_mul]
    _ ≤ d s^3 := Nat.pow_le_pow_left htl _
    _ ≤ 4000000*s := cube_d ha (above s)
    _ ≤ 4000000*(k*p) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ 4000000*((scaleCost*t^16)*p) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (h₂.trans h₁))
    _ = _ := by ac_rfl
end

section
-- Each forward move chooses a gap and a divisor of a number linear in the preceding multiplier.
def degree (t : ℕ) := (Icc 1 (10*scaleCost*t^16)).sup (fun n => n.divisors.card)

theorem degree_bound : ∃ C : ℕ, ∀ t : ℕ, 0 < t → (3*degree t)^64 ≤ C*t := by
  obtain ⟨A,hA,h⟩ := tau_power (64*16)
  refine ⟨3^64*(A*(10*scaleCost)),fun t ht => ?_⟩
  have hs := scale_pos
  let D := A*(10*scaleCost)
  have hd : 0 < D := by unfold D; positivity
  have he : (Icc 1 (10*scaleCost*t^16)).Nonempty :=
    ⟨1,mem_Icc.mpr ⟨le_rfl,Nat.mul_pos (Nat.mul_pos (by decide) hs) (by positivity)⟩⟩
  obtain ⟨n,hn,hh⟩ := exists_mem_eq_sup _ he (fun n => n.divisors.card)
  obtain ⟨hn₁,hn₂⟩ := mem_Icc.mp hn
  unfold degree
  rw [hh,mul_pow,mul_assoc]
  apply Nat.mul_le_mul_left
  apply (Nat.pow_le_pow_iff_left (by decide : 16 ≠ 0)).mp
  rw [←pow_mul,mul_pow]
  have hu := (h n hn₁).trans (Nat.mul_le_mul_left A hn₂)
  rw [←mul_assoc] at hu
  exact hu.trans (Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _))

def choices (g : ℕ) : Finset (ℕ × ℕ) :=
  ((g+2).divisors.image (fun x => (2,x)) ∪
   (3*g+3).divisors.image (fun x => (3,x))) ∪
   (6*g+4).divisors.image (fun x => (4,x))

theorem count_choices {g t : ℕ} (ht : 0 < t) (hg : g ≤ scaleCost*t^16) :
    (choices g).card ≤ 3*degree t := by
  have he := Nat.mul_pos scale_pos (show 0 < t^16 by positivity)
  have h (n j : ℕ) (hn : 1 ≤ n) (hn' : n ≤ 6*g+4) :
      (n.divisors.image (fun x => (j,x))).card ≤ degree t := by
    apply card_image_le.trans
    exact le_sup (f := fun a : ℕ => a.divisors.card)
      (mem_Icc.mpr ⟨hn,by rw [mul_assoc]; omega⟩)
  unfold choices
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add_right (card_union_le _ _) _).trans
  have := h (g+2) 2 (by omega) (by omega)
  have := h (3*g+3) 3 (by omega) (by omega)
  have := h (6*g+4) 4 (by omega) (by omega)
  omega
end

section
variable {g m n j u s t l : ℕ} {L : Word}

theorem Link.choice (h : Link m n j u) : (j,d n) ∈ choices (d m) := by
  have hi := h.caps
  have hd := Nat.mem_divisors.mpr ⟨h.divisor,by omega⟩
  unfold choices
  rw [mem_union,mem_union]
  rcases h.kind with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [one_mul] at hd
    exact .inl (.inl (mem_image.mpr ⟨_,hd,rfl⟩))
  · exact .inl (.inr (mem_image.mpr ⟨_,hd,rfl⟩))
  exact .inr (mem_image.mpr ⟨_,hd,rfl⟩)

def extend (g t : ℕ) (L : Word) : Finset Word :=
  if head g L ≤ scaleCost*t^16 then (choices (head g L)).image fun a => a::L else ∅

def words (g t : ℕ) : ℕ → Finset Word
  | 0 => {[]}
  | l+1 => (words g t l).biUnion (extend g t)

theorem count_words (g l : ℕ) (ht : 0 < t) :
    (words g t l).card ≤ (3*degree t)^l := by
  induction l with
  | zero => simp [words]
  | succ l ih =>
    rw [words,pow_succ]
    refine (card_biUnion_le_card_mul _ _ _ ?_).trans (Nat.mul_le_mul_right _ ih)
    intro L _
    unfold extend
    split
    · exact card_image_le.trans (count_choices ht (by assumption))
    simp

theorem Run.mem_words (e : Run s n L) (hl : L.length ≤ 64) (hg : d s ≤ 2^16*t^16) :
    L ∈ words (d s) t L.length := by
  induction e with
  | nil => simp [words]
  | @add m n j u L h e ih =>
    rw [List.length_cons,words]
    rw [List.length_cons] at hl
    have he := e.basics.2.2.2.2.2
    have h₀ : d m ≤ scaleCost*t^16 := by
      unfold scaleCost
      rw [mul_assoc]
      exact e.growth.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) hg)
    refine mem_biUnion.mpr ⟨L,ih (by omega),?_⟩
    unfold extend
    rw [he,ite_eq_left h₀]
    exact mem_image.mpr ⟨_,h.choice,rfl⟩
end

section
-- There are O(t^16) choices for G, O(t) for the whole word, O(t) offsets and O(t^8) multipliers
-- k, including the option that k is the last multiplier.
abbrev Record := ℕ × ℕ × Word

def tags (t g : ℕ) (L : Word) : Finset Record :=
  ((insert (head g L) (Icc 1 (scaleCost*t^8))) ×ˢ
    range ((256*scaleCost)*t+1)).image fun z => (z.1,z.2,L)

def table (t : ℕ) : Finset Record :=
  (Icc 1 (2^16*t^16)).biUnion fun g =>
    (words g t 64).biUnion (tags t g)

theorem count_tags {t : ℕ} (ht : 0 < t) (g : ℕ) (L : Word) :
    (tags t g L).card ≤ ((scaleCost+1)*t^8)*((256*scaleCost+1)*t) := by
  unfold tags
  refine card_image_le.trans ?_
  rw [card_product,card_range]
  apply Nat.mul_le_mul
  · apply (card_insert_le _ _).trans
    rw [Nat.card_Icc,add_mul,one_mul]
    have : 0 < t^8 := by positivity
    omega
  rw [add_mul]
  omega

theorem count_table : ∃ C : ℕ, ∀ t : ℕ, 0 < t → (table t).card ≤ C*t^26 := by
  obtain ⟨A,hA⟩ := degree_bound
  refine ⟨2^16*A*(scaleCost+1)*(256*scaleCost+1),fun t ht => ?_⟩
  have hw (g : ℕ) : (words g t 64).card ≤ A*t := (count_words _ _ ht).trans (hA _ ht)
  unfold table
  refine (card_biUnion_le_card_mul _ _ (A*t*(((scaleCost+1)*t^8)*((256*scaleCost+1)*t)))
      ?_).trans ?_
  · exact fun g _ => (card_biUnion_le_card_mul _ _ _ (fun L _ => count_tags ht g L)).trans
      (Nat.mul_le_mul_right _ (hw g))
  rw [Nat.card_Icc,Nat.add_sub_cancel]
  exact le_of_eq (by ring)
end

section
-- Every prime missed by the desired set belongs to a record in some band t >= T.
def bottom := 4000000*scaleCost

def occurs (t : ℕ) (z : Record) (p : ℕ) : Prop :=
  t^32 ≤ bottom*p ∧ ∃ s n, Run s n z.2.2 ∧ z.2.2.length=64 ∧
    n+z.2.1=z.1*p ∧ 0 < z.1 ∧ z.1 ≤ d n ∧ z.2.1 ≤ 256*d n ∧ t^8 ≤ d n

def modulus (M : ℕ) (z : Record) := extra M z.1 z.2.2

theorem occurs.congr {t p p' M : ℕ} {z : Record} (h : occurs t z p)
    (h' : occurs t z p') (hp : p ≡ p' [MOD M]) :
    p ≡ p' [MOD M*modulus M z] := by
  obtain ⟨_,s,n,e,_,he,_⟩ := h
  obtain ⟨_,s',n',e',_,he',_⟩ := h'
  exact align e e' he he' hp

theorem occurs.pos {t p : ℕ} {z : Record} (h : occurs t z p) (M : ℕ) :
    0 < modulus M z := by
  obtain ⟨_,s,n,e,_⟩ := h
  exact remnant_pos _ (e.period_pos _)

theorem large_modulus : ∃ C : ℕ, 0 < C ∧ ∀ {p U V t : ℕ} {z : Record},
    Class p U V → occurs t z p → t^120 ≤ C*modulus (U*V) z := by
  obtain ⟨C,hC,h⟩ := spread
  refine ⟨C,hC,?_⟩
  rintro p U V t z f ⟨_,s,n,e,hl,he,h₁,h₂,h₃,h₄⟩
  exact h f e hl he h₁ h₂ h₃ h₄

theorem cover {U V T p : ℕ} (ht : 8^64 ≤ T) (f : Context p U V (T^40))
    (hp : p.Prime) (hs : ¬InSeq p) : ∃ t ≥ T, ∃ z ∈ table t, occurs t z p := by
  have h : ¬∀ k : ℕ, 1 < k → b (k*p) ≠ p := fun e => hs ⟨hp,e⟩
  push Not at h
  obtain ⟨k,hk,h⟩ := h
  obtain ⟨n,r,H⟩ := begin_at f hk h
  obtain ⟨s,n,r,L,J,e,hl,he⟩ := H.select ht
  obtain ⟨t,hT,h₁,h₂,h₃⟩ := shell (by have := e.basics; omega)
    (J.first_scale ht e hl)
  obtain ⟨ha,hb,hc,hd⟩ := J.scale_bounds e hl he h₃ h₁ h₂
  refine ⟨t,hT,(k,r,L),?_,hd,s,n,e,hl,J.eqn,by exact Nat.zero_lt_of_lt hk,J.small,J.near,ha⟩
  have hw := e.mem_words hl.le h₂
  rw [hl] at hw
  rw [table,mem_biUnion]
  refine ⟨d s,mem_Icc.mpr ⟨by have := e.basics; omega,h₂⟩,?_⟩
  rw [mem_biUnion]
  generalize words (d s) t 64 = w at hw ⊢
  refine ⟨L,hw,?_⟩
  rw [tags,mem_image]
  refine ⟨(k,r),mem_product.mpr ⟨?_,mem_range.mpr (Nat.lt_succ_of_le hb)⟩,rfl⟩
  exact mem_insert.mpr (hc.imp_right fun h₀ => mem_Icc.mpr ⟨by omega,h₀⟩)
end

section
-- The base modulus is the square of (10*T^40) factorial. Its logarithm is at most 200*T^80.
def base (T : ℕ) := (10*T^40).factorial^2

theorem base_pos (T : ℕ) : 0 < base T := pow_pos (Nat.factorial_pos _) _

theorem Class.base_coprime {a U V : ℕ} (f : Class a U V) : a.Coprime (U*V) := by
  apply Nat.Coprime.mul_right
  · show a.gcd U = 1
    rw [gcd_flip f.left]
    exact f.odd.symm
  show a.gcd V = 1
  rw [gcd_flip f.right]
  obtain ⟨e,he⟩ := f.pow
  rw [he]
  exact Nat.Coprime.pow_right _ (show Nat.Coprime 13 2 by decide)

theorem base_exists (T : ℕ) : ∃ a U V, Class a U V ∧ U*V=base T := by
  obtain ⟨e,U,h₁,h₂⟩ := Nat.exists_eq_two_pow_mul_odd (base_pos T).ne'
  let V := 2^e
  have hv : 0 < V := by unfold V; positivity
  have hu : 0 < U := Nat.pos_of_dvd_of_pos (show U ∣ base T from ⟨2^e,by rw [h₂,mul_comm]⟩)
    (base_pos T)
  have ho := Nat.coprime_two_right.mpr h₁
  obtain ⟨a,h₃,h₄⟩ := Nat.chineseRemainder (ho.pow_right e) (2*U-2) (13*V-13)
  refine ⟨a,U,V,⟨ho,⟨e,rfl⟩,?_,?_⟩,by rw [h₂,mul_comm]⟩
  · have h := h₃.add_right 2
    rw [Nat.sub_add_cancel (by omega)] at h
    exact (h.dvd_iff dvd_rfl).mpr (dvd_mul_left _ _)
  have h := h₄.add_right 13
  rw [Nat.sub_add_cancel (by omega)] at h
  exact (h.dvd_iff dvd_rfl).mpr (dvd_mul_left _ _)

theorem Class.shift {a U V p : ℕ} (f : Class a U V) (h : p ≡ a [MOD U*V]) :
    Class p U V := by
  refine ⟨f.odd,f.pow,?_,?_⟩
  · have he := (h.of_dvd (dvd_mul_right _ _)).add_right 2
    exact (he.dvd_iff dvd_rfl).mpr f.left
  have he := (h.of_dvd (dvd_mul_left _ _)).add_right 13
  exact (he.dvd_iff dvd_rfl).mpr f.right

theorem Class.context {a U V p T : ℕ} (f : Class a U V) (he : U*V=base T)
    (ht : 0 < T) (h : p ≡ a [MOD U*V]) (hp : 6*T^40+300 < p) :
    Context p U V (T^40) := by
  refine ⟨f.shift h,one_le_pow₀ ht,hp,?_⟩
  intro i j hi hj hi' hj'
  rw [he,base,sq]
  exact Nat.mul_dvd_mul (Nat.dvd_factorial hi hi') (Nat.dvd_factorial hj hj')

open Real

theorem base_log {T : ℕ} (ht : 0 < T) : log (base T) ≤ 200*(T:ℝ)^80 := by
  let n := 10*T^40
  have hn : 0 < n := by unfold n; positivity
  have h : log (n.factorial:ℝ) ≤ (n:ℝ)*n := calc
    _ ≤ log ((n:ℝ)^n) := Real.log_le_log
      (by exact_mod_cast Nat.factorial_pos n) (by exact_mod_cast Nat.factorial_le_pow n)
    _ = (n:ℝ)*log n := log_pow _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (log_le_self (by positivity)) (by positivity)
  change log ((n.factorial^2 : ℕ):ℝ) ≤ _
  rw [Nat.cast_pow,log_pow]
  push_cast
  apply (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)).trans
  unfold n
  push_cast
  exact le_of_eq (by ring)
end

end OEISA396785
