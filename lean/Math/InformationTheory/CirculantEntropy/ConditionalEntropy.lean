module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.InformationTheory.CirculantEntropy.Entropy

-- Adapted and reorganized for Lean 4.35.0. See NOTICE for attribution.

@[expose] public section

/-!
# Conditional entropy for the partial circulant product

The target in MO176987 only asks about H(Y).  Here we retain the
conditional average H(Y | v) through all three ranges.  In the small range
a collision with one bit string fixed maps injectively to the zero fibre of
the binary product. Reversing both strings interchanges the two conditionings.
The large range also works with floor(15 n / (2 log n)) rows.

Based on the proof in MO176987, including the small-size argument of para1lel.
-/

noncomputable section
namespace Circulant.Conditional
open Finset OMA.S_mo_176987

section General
variable {Ω V Y : Type} [Fintype Ω] [Fintype V] [DecidableEq Y]

/-- Average Shannon entropy in bits with the second input held fixed. -/
def given (f : Ω × V → Y) : ℝ :=
  (∑ v, entropy (sec f v)) / Fintype.card V

theorem collision_entropy [Nonempty Ω] [Nonempty V] (f : Ω × V → Y)
    (b : ℝ) (h : (2:ℝ)^b * pairs f ≤ Fintype.card V * (Fintype.card Ω:ℝ)^2) :
    b ≤ given f := by
  have hn : 0 < (Fintype.card Ω : ℝ) := by positivity
  have hm : 0 < (Fintype.card V : ℝ) := by positivity
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let N : ℝ := Fintype.card Ω
  let M : ℝ := Fintype.card V
  let I (v : V) (w : Ω) := -(Real.log ((fibre (sec f v) (f (w,v)):ℝ)/N)/Real.log 2)
  have hi (v : V) (w : Ω) :
      b - ((2:ℝ)^b * (fibre (sec f v) (f (w,v)):ℝ)/N - 1) / Real.log 2 ≤ I v w := by
    have hr : 0 < (fibre (sec f v) (f (w,v)):ℝ) / N :=
      div_pos (by exact_mod_cast fibpos (sec f v) w) hn
    have ht := Real.log_le_sub_one_of_pos (mul_pos (by positivity : 0 < (2:ℝ)^b) hr)
    rw [Real.log_mul (by positivity) hr.ne',Real.log_rpow (by norm_num : (0:ℝ) < 2)] at ht
    unfold I
    rw [mul_div_assoc]
    field_simp
    rw [← mul_div_assoc] at ht
    linarith
  unfold given
  rw [le_div_iff₀ hm]
  change b*M ≤ ∑ v, entropy (sec f v)
  have en (v : V) : entropy (sec f v) = (∑ w, I v w) / N := entropy_eq_average_information _
  simp_rw [en]
  rw [← Finset.sum_div,le_div_iff₀ hn]
  apply le_trans _ (sum_le_sum (s:=univ) (fun v _ => sum_le_sum (s:=univ) (fun w _ => hi v w)))
  simp only [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,← sum_div,← mul_sum,mul_one]
  unfold N M
  apply le_trans (b:=(Fintype.card V:ℝ)*(Fintype.card Ω*b)) (le_of_eq (by ring))
  rw [le_sub_iff_add_le,add_le_iff_nonpos_right]
  apply div_nonpos_of_nonpos_of_nonneg _ hl.le
  rw [sub_nonpos,div_le_iff₀ hn]
  unfold pairs at h
  linarith only [h]

lemma change_input (e : Ω ≃ Ω) (f : Ω → Y) : entropy (f ∘ e) = entropy f := by
  have he (x : Ω) : fibre (f ∘ e) ((f ∘ e) x) = fibre f (f (e x)) := by
    simp only [fibre,Function.comp_apply,Finset.card_filter]
    exact e.sum_comp (fun y => if f y = f (e x) then (1:ℕ) else 0)
  rw [entropy_eq_average_information,entropy_eq_average_information]
  simp_rw [he]
  exact congrArg (fun r : ℝ => r/(Fintype.card Ω:ℝ))
    (e.sum_comp (fun y => -(Real.log ((fibre f (f y):ℝ)/Fintype.card Ω)/Real.log 2)))

end General

section Reflection
variable {n m : ℕ}

lemma shift_val (hn : 0 < n) (i : ℕ) (j : Fin n) :
    (shiftIdx n hn i j).val =
      if i%n ≤ j.val then j.val - i%n else j.val + n - i%n := by
  change (j.val+n-i%n)%n = _
  have := Nat.mod_lt i hn
  split
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    omega
  · exact Nat.mod_eq_of_lt (by omega)

lemma reflect_twice (hn : 0 < n) (i : ℕ) (j : Fin n) :
    (shiftIdx n hn i (shiftIdx n hn i j).rev).rev = j := by
  apply Fin.ext
  have := Nat.mod_lt i hn
  simp only [Fin.val_rev,shift_val]
  split_ifs <;> omega

def reflect (hn : 0 < n) (i : ℕ) : Fin n ≃ Fin n where
  toFun j := (shiftIdx n hn i j).rev
  invFun j := (shiftIdx n hn i j).rev
  left_inv := reflect_twice hn i
  right_inv := reflect_twice hn i

def revBits (n : ℕ) : Bits n ≃ Bits n where
  toFun v j := v j.rev
  invFun v j := v j.rev
  left_inv _ := by funext j; simp
  right_inv _ := by funext j; simp

lemma swapped (hn : 0 < n) (v x : Bits n) :
    bitsOut n m hn (revBits n x,revBits n v) = bitsOut n m hn (v,x) := by
  funext i
  unfold bitsOut circ
  rw [← (reflect hn i.val).sum_comp]
  apply Finset.sum_congr rfl
  intro j _
  change bit (x (shiftIdx n hn i.val (shiftIdx n hn i.val j).rev).rev) *
    bit (v (shiftIdx n hn i.val j).rev.rev) = bit (v (shiftIdx n hn i.val j)) * bit (x j)
  rw [reflect_twice,Fin.rev_rev,mul_comm]

lemma interchange (hn : 0 < n) :
    given (bitsOut n m hn) =
    (∑ r, entropy (fun v => bitsOut n m hn (r,v))) / Fintype.card (Bits n) := by
  unfold given
  rw [← (revBits n).sum_comp]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  rw [← change_input (revBits n) (sec _ _)]
  congr 1
  funext v
  exact swapped hn r v

end Reflection

section Binary
variable {n m s : ℕ}

def subtractBits (x : Bits n) (p : Bits n × Bits n) :
    (Fin n → ZMod 2) × (Fin n → ZMod 2) :=
  (fun j => (bit (p.1 j):ZMod 2) - bit (x j),fun j => (bit (p.2 j):ZMod 2))

lemma sub_inj (x : Bits n) : Function.Injective (subtractBits x) := by
  have hi : Function.Injective (fun b : Bool => (bit b:ZMod 2)) := by decide
  intro p q he
  apply Prod.ext
  · funext j
    exact hi (sub_left_inj.mp (congrFun (congrArg Prod.fst he) j))
  · funext j
    exact hi (congrFun (congrArg Prod.snd he) j)

lemma pair_slice (hn : 0 < n) (hs : s ≤ m) (x : Bits n) :
    ∑ v, fibre (sec (bitsOut n m hn) v) (bitsOut n m hn (x,v))
      ≤ fibre (parOut n s hn) 0 := by
  let f := bitsOut n m hn
  have ht : ∑ v, fibre (sec f v) (f (x,v)) =
      (univ.filter fun p : Bits n × Bits n => f p = f (x,p.2)).card := by
    rw [card_filter,Fintype.sum_prod_type_right]
    apply sum_congr rfl
    intro v _
    unfold fibre
    rw [card_filter]
    rfl
  rw [ht]
  apply Finset.card_le_card_of_injOn (subtractBits x) _ (sub_inj x).injOn
  rintro ⟨z,v⟩ hp
  have he : f (z,v) = f (x,v) := (mem_filter.mp hp).2
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  funext i
  have h := congrArg (fun u : ℤ => (u : ZMod 2)) (congrFun he (Fin.castLE hs i))
  simp [f,circ] at h
  simp only [parOut,subtractBits,sub_mul,sum_sub_distrib,Pi.zero_apply]
  exact sub_eq_zero.mpr h

lemma par_bound (hn : 0 < n) (hs : 0 < s) (hsn : s ≤ n) :
    fibre (parOut n s hn) 0 * 2^s ≤ 2^n*(2^n+(2^s-1)*2^(s-1)) := by
  have h := fibre_binaryMatrix_mul_pow_le
    (fun (r : Fin n → ZMod 2) (i : Fin s) (j : Fin n) => r (shiftIdx n hn i.val j))
    0 _ (circKernel_card_le n s hn hs hsn)
  simpa [parOut,Fintype.card_pi,ZMod.card] using h

lemma via_prefix (hn : 0 < n) (hs : s ≤ m) (b : ℝ)
    (h : (2:ℝ)^b * fibre (parOut n s hn) 0 ≤ (Fintype.card (Bits n):ℝ)^2) :
    b ≤ given (bitsOut n m hn) := by
  apply collision_entropy
  unfold pairs
  rw [Finset.sum_comm,Finset.mul_sum]
  have he (x : Bits n) :
      (2:ℝ)^b * ∑ v, (fibre (sec (bitsOut n m hn) v) (bitsOut n m hn (x,v)):ℝ)
        ≤ (Fintype.card (Bits n):ℝ)^2 := by
    apply le_trans _ h
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact_mod_cast pair_slice hn hs x
  simpa only [sum_const,card_univ,nsmul_eq_mul] using
    (sum_le_sum (s:=univ) (fun x _ => he x))

lemma two (m : ℕ) (hm : 0 < m) : (2:ℝ)/10 ≤ given (bitsOut 2 m (by decide)) := by
  apply via_prefix (s:=1) (by decide) hm
  have hb := par_bound (n:=2) (s:=1) (by decide) (by decide) (by decide)
  have hf : fibre (parOut 2 1 (by decide)) 0 ≤ 10 := by norm_num at hb; omega
  have hfR : (fibre (parOut 2 1 (by decide)) 0:ℝ) ≤ 10 := by exact_mod_cast hf
  have hp : (2:ℝ)^((2:ℝ)/10) ≤ Real.sqrt 2 := by
    rw [Real.sqrt_eq_rpow]; apply Real.rpow_le_rpow_of_exponent_le <;> norm_num
  have hr : Real.sqrt 2 ≤ 3/2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  rw [sizeBits]
  exact (mul_le_mul (hp.trans hr) hfR (Nat.cast_nonneg _) (by norm_num)).trans (by norm_num)

lemma small (n : ℕ) (hn : 2≤n) (hlog : Real.log n ≤ 99) :
    (n:ℝ)/10 ≤ given (bitsOut n ⌊(10:ℝ)*n/Real.log n⌋₊ (by omega)) := by
  have hl : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast (show 1<n by omega))
  by_cases h2 : n=2
  · subst n
    apply two
    apply (Nat.one_le_floor_iff _).mpr
    apply (le_div_iff₀ hl).mpr
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at *
    linarith
  let s := (n+9)/10+1
  have hs : 0<s := by dsimp [s]; omega
  have hfit : 2*s-1≤n := by dsimp [s]; omega
  have hval : n ≤ 10*(s-1) := by dsimp [s]; omega
  have hs_le : 10*s ≤ n+19 := by dsimp [s]; omega
  have hsize : (s:ℝ) ≤ (10:ℝ)*n/Real.log n := by
    apply (le_div_iff₀ hl).mpr
    by_cases hn' : 2000≤n
    · have h99 : s*99≤10*n := by omega
      exact (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg s)).trans (by exact_mod_cast h99)
    · have h11 : Real.log (n:ℝ) ≤ 11 := by
        have h := Real.log_le_log (by positivity : (0:ℝ)<n) (show (n:ℝ) ≤ 2^11 by exact_mod_cast (show n ≤ 2^11 by omega))
        rw [Real.log_pow] at h
        have h2' := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
        norm_num at h
        linarith
      have hsmall : s*11≤10*n := by dsimp [s]; omega
      exact (mul_le_mul_of_nonneg_left h11 (Nat.cast_nonneg s)).trans (by exact_mod_cast hsmall)
  have hb := scaled_fibre_le hs hfit
    (par_bound (by omega : 0<n) hs (by omega : s ≤ n))
  have hm : (2:ℝ)^(((s-1:ℕ):ℝ)) * fibre (parOut n s (by omega)) 0
      ≤ (Fintype.card (Bits n):ℝ)^2 := by
    rw [sizeBits,Real.rpow_natCast,sq]
    exact_mod_cast hb
  apply le_trans _ (via_prefix _ (Nat.le_floor hsize) _ hm)
  exact (div_le_iff₀ (by norm_num)).mpr (by exact_mod_cast (by omega : n≤(s-1)*10))

end Binary

theorem medium (n : ℕ) (hn : 2 ≤ n) (hl : 99 < Real.log n) (hu : Real.log n ≤ 250) :
    (n:ℝ)/10 ≤ given (bitsOut n (rows n) (by omega)) := by
  have hn0 : 0<n := by omega
  have hn' : 30000 ≤ n := by
    by_contra hc
    have h := Real.log_le_log (by positivity : (0:ℝ)<n)
      (show (n:ℝ) ≤ 2^15 by exact_mod_cast (show n ≤ 2^15 by omega))
    rw [Real.log_pow] at h
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at h
    linarith
  let s := n/25
  have hs : 0<s := by unfold s;omega
  have h25 : s*25 ≤ n := Nat.div_mul_le_self n 25
  have h : fit s n := by unfold fit; linarith only [h25,hn']
  have hsm : s ≤ rows n := by
    apply Nat.le_floor
    rw [le_div_iff₀ (by linarith : (0:ℝ)<Real.log n)]
    apply (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg s)).trans
    exact_mod_cast (show s*250 ≤ 10*n by clear_value s;omega)
  obtain ⟨bad,hbad,hgood⟩ := good_blocks h hn0 hs
  let good := (univ : Finset (Bits n)) \ bad
  have hc : 999*(Fintype.card (Bits n):ℝ) ≤ 1000*(good.card:ℝ) := by
    have he := card_sdiff_add_card_eq_card (subset_univ bad)
    rw [card_univ] at he
    have hnB : Fintype.card (Bits n) = 2^n := by simp [Bits]
    change good.card+bad.card = Fintype.card (Bits n) at he
    exact_mod_cast (show 999*Fintype.card (Bits n) ≤ 1000*good.card by omega)
  let R : ℝ := 51/20*((s:ℝ)+15)-60
  have hr : (n:ℝ)/10 ≤ 999/1000 * R := by
    have hsn : n ≤ 25*s+24 := by unfold s;omega
    have hsn' : (n:ℝ) ≤ 25*s+24 := by exact_mod_cast hsn
    have hn'' : (30000:ℝ) ≤ n := by exact_mod_cast hn'
    unfold R
    linarith
  have hr0 : 0 ≤ R := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  rw [interchange]
  rw [le_div_iff₀ (by positivity : (0:ℝ)<Fintype.card (Bits n))]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ good)
    (fun _ _ _ => nonneg_entropy _))
  apply le_trans _ (sum_le_sum (s:=good) (f:=fun _ => R)
    (fun r hr' => good_entropy h hn0 hsm r (hgood r (mem_sdiff.mp hr').2)))
  rw [sum_const,nsmul_eq_mul]
  have hp := mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (Fintype.card (Bits n)))
  linarith only [hp,mul_le_mul_of_nonneg_right hc hr0]

open Real

/-- Three quarters of the original number of rows before rounding. -/
def fewer (n : ℕ) := ⌊(15/2:ℝ)*n/log n⌋₊

lemma log_loss {L : ℝ} (h : 250 < L) : log ((88/15)*L) ≤ (4/125)*L := by
  have hp : 0 < L := by linarith
  have hs := Real.log_le_sub_one_of_pos (show 0 < L/250 by positivity)
  rw [show (88/15)*L=((88/15)*250)*(L/250) by ring,
    Real.log_mul (by norm_num) (by positivity)]
  have hh := Real.log_le_log (by norm_num : (0:ℝ)<(88/15)*250)
    (by norm_num : (88/15:ℝ)*250 ≤ 2^11)
  rw [Real.log_pow] at hh
  norm_num only [Nat.cast_ofNat] at hh
  linarith [log_two_lt_d9]

lemma pick_size (n : ℕ) (hn : 2 ≤ n) (h : 250 < log n) :
    ∃ k : ℕ, 22*2^(k+1) ≤ fewer n ∧ 600*2^(k+1) ≤ n ∧
      (n:ℝ) < (88/15)*(2^(k+1):ℕ)*log n := by
  have hp : 0 < log n := by linarith
  have hr : 44 ≤ fewer n := by
    have hw := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ)<n/10)
    rw [Real.log_div (by positivity) (by norm_num)] at hw
    apply Nat.le_floor
    rw [le_div_iff₀ hp]
    norm_num only [Nat.cast_ofNat]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10)]
  let b := fewer n/22
  have hb : 2 ≤ b := by unfold b;omega
  have ha := Nat.pow_log_le_self 2 (show b≠0 by omega)
  have hc := Nat.lt_pow_succ_log_self (by decide : 1 < 2) b
  have he : Nat.log 2 b≠0 := by intro e;rw [e] at hc;norm_num at hc;omega
  refine ⟨Nat.log 2 b-1,?_⟩
  rw [Nat.sub_add_cancel (by omega)]
  let m := 2^Nat.log 2 b
  have hm : 22*m ≤ fewer n := by
    rw [mul_comm];exact (Nat.le_div_iff_mul_le (by decide : 0<22)).mp ha
  have hu : fewer n < 44*m := by
    rw [pow_succ] at hc
    unfold m b at *;omega
  have h1 := (show ((22*m:ℕ):ℝ) ≤ fewer n by exact_mod_cast hm).trans
    (Nat.floor_le (by positivity : (0:ℝ) ≤ (15/2)*n/log n))
  rw [le_div_iff₀ hp] at h1
  push_cast at h1
  have h2 := (Nat.floor_lt (by positivity : (0:ℝ) ≤ (15/2)*n/log n)).mp hu
  rw [div_lt_iff₀ hp] at h2
  push_cast at h2
  refine ⟨by omega,?_,?_⟩
  · have h3 : 600*(m:ℝ) ≤ n := by nlinarith [Nat.cast_nonneg (α:=ℝ) m]
    exact_mod_cast h3
  change (n:ℝ) < (88/15)*m*log n
  nlinarith [Nat.cast_nonneg (α:=ℝ) n]

lemma numeric (n m : ℕ) (hm : 2 ≤ m) (hl : 250 < log n) (hn : 600*m ≤ n)
    (hu : (n:ℝ)<(88/15)*m*log n) :
    (2:ℝ)^((n:ℝ)/10)*((exp (-2)^m)^(n/(24*m))+(exp 18/√m)^m) ≤ exp (-(n:ℝ)/20000) := by
  have hm0 : 0 < m := by omega
  have hp : 0 < n := by omega
  have hh : 0 < log n := by linarith
  have h5 := log_le_log (by positivity : (0:ℝ)<n) hu.le
  rw [show (88/15)*(m:ℝ)*log n=m*((88/15)*log n) by ring,log_mul (by positivity) (by positivity)] at h5
  have hlm : (121/125)*log n ≤ log m := by linarith [log_loss hl]
  have hn' : 600*(m:ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : (exp 18/√m)^m ≤ exp (-7/100*n) := by
    have he : exp 18/√m=exp (18-log m/2) := by
      rw [←log_sqrt (by positivity),Real.exp_sub,Real.exp_log (by positivity)]
    rw [he,←Real.exp_nat_mul,Real.exp_le_exp]
    linarith only [hu,mul_le_mul_of_nonneg_left hlm (Nat.cast_nonneg (α:=ℝ) m),
      mul_le_mul_of_nonneg_left hl.le (Nat.cast_nonneg (α:=ℝ) m),Nat.cast_nonneg (α:=ℝ) n]
  have h₂ : (exp (-2)^m)^(n/(24*m)) ≤ exp (-7/100*n) := by
    let r := n/(24*m)
    have hw : (n:ℝ) < 24*m*((r:ℝ)+1) := by
      exact_mod_cast Nat.lt_mul_div_succ n (by positivity : 0 < 24*m)
    rw [←Real.exp_nat_mul,←Real.exp_nat_mul,Real.exp_le_exp]
    change (r:ℝ)*((m:ℝ)* -2) ≤ _
    linarith only [hw,hn',Nat.cast_nonneg (α:=ℝ) n]
  apply (mul_le_mul_of_nonneg_left (add_le_add h₂ h₁) (by positivity :
    0 ≤ (2:ℝ)^((n:ℝ)/10))).trans
  rw [←two_mul,Real.rpow_def_of_pos (by norm_num),←Real.exp_log (by norm_num : (0:ℝ)<2)]
  rw [Real.log_exp,←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
  have he : (1200:ℝ) ≤ n := by exact_mod_cast (by omega : 1200 ≤ n)
  linarith only [he,Real.log_two_lt_d9,mul_le_mul_of_nonneg_right Real.log_two_lt_d9.le
    (Nat.cast_nonneg (α:=ℝ) n)]

/-- Count collisions with the same second vector. Divide by 2^(3n)
to convert the right hand side to a probability bound. -/
theorem fewer_collisions (n h : ℕ) (hn : 2 ≤ n) (hl : 250 < log n)
    (hh : fewer n ≤ h) :
    (2:ℝ)^((n:ℝ)/10) * pairs (bitsOut n h (by omega)) ≤
      (2:ℝ)^(3*n) * exp (-(n:ℝ)/20000) := by
  obtain ⟨k,hk,hs,hu⟩ := pick_size n hn hl
  let m := 2^(k+1)
  let r := n/(24*m)
  have hm : 0 < m := by unfold m;positivity
  let _ : NeZero m := ⟨hm.ne'⟩
  have he : m=2^k+2^k := by rw [←mul_two,←pow_succ]
  have hfit : 24*m*r ≤ n := by rw [mul_comm];exact Nat.div_mul_le_self _ _
  let f := bitsOut n h (by omega)
  have hb := Osc.pair_bound hfit (by omega) (k+1) rfl he (sec f)
    (fun v x z hx => Osc.proj_eq (by omega) (hk.trans hh) v x z hx)
  apply (mul_le_mul_of_nonneg_left hb (by positivity :
    (0:ℝ) ≤ 2^((n:ℝ)/10))).trans
  rw [mul_left_comm]
  have h2 : 2 ≤ m := by
    unfold m
    rw [pow_succ]
    have : 0 < (2:ℕ)^k := by positivity
    omega
  exact mul_le_mul_of_nonneg_left (numeric n m h2 hl hs hu) (by positivity)

theorem fewer_rows (n h : ℕ) (hn : 2 ≤ n) (hl : 250 < log n)
    (hh : fewer n ≤ h) :
    (n:ℝ)/10 ≤ given (bitsOut n h (by omega)) := by
  apply collision_entropy
  rw [sizeBits,← pow_mul,← pow_add,show n+n*2=3*n by omega]
  exact (fewer_collisions n h hn hl hh).trans
    (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by norm_num))))

/-- The conditional version for every n ≥ 2, in the same conventions as
the original problem. -/
theorem all_n (n : ℕ) (hn : 2 ≤ n) :
    (n:ℝ)/10 ≤ given (bitsOut n (rows n) (by omega)) ∧
    given (bitsOut n (rows n) (by omega)) ≤ entropy (bitsOut n (rows n) (by omega)) := by
  refine ⟨?_,conditioned _⟩
  rcases le_or_gt (Real.log n) 99 with hs|hs
  · exact small n hn hs
  rcases le_or_gt (Real.log n) 250 with hc|hc
  · exact medium n hn hs hc
  apply fewer_rows n (rows n) hn hc
  exact Nat.floor_mono (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num : (15/2:ℝ) ≤ 10) (Nat.cast_nonneg _))
    (by linarith))

end Circulant.Conditional
end
