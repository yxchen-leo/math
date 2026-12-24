module

-- Math collection. Rebased imports where needed and qualified the shared name OMA.solution as OMA.S_mo_176987.solution. See notices/sources.json.

public import Math.InformationTheory.CirculantEntropy.Fourier
public import Math.InformationTheory.CirculantEntropy.Binary

-- Adapted and reorganized for Lean 4.35.0. See NOTICE for attribution.

@[expose] public section

open OMA.S_mo_176987 Finset
namespace Circulant

theorem small : H1 := entropy_log_le_99

-- Conditional entropy and the reduction to collisions.
variable {Ω V Y : Type} [Fintype Ω] [Fintype V] [DecidableEq Y]
theorem fibpos (f : Ω → Y) (w : Ω) : 0 < fibre f (f w) := by
  apply Finset.card_pos.mpr
  exact ⟨w,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩

theorem sum_fib (f : Ω → Y) : ∑ y ∈ univ.image f, (fibre f y:ℝ) = Fintype.card Ω := by
  have h := Finset.sum_fiberwise_of_maps_to' (s:=(univ : Finset Ω)) (t:=univ.image f)
    (fun x hx => mem_image_of_mem f hx) (fun _ => (1:ℝ))
  simpa [fibre] using h

def sec (f : Ω × V → Y) (v : V) := fun w => f (w,v)

theorem fib_prod (f : Ω × V → Y) (y : Y) :
    (fibre f y:ℝ) = ∑ v, (fibre (sec f v) y:ℝ) := by
  unfold fibre sec
  rw [card_filter,Fintype.sum_prod_type_right,Nat.cast_sum]
  apply sum_congr rfl
  intro v _
  rw [card_filter]

theorem info_sum [Nonempty Ω] (f : Ω → Y) (q : Y → ℝ)
    (hq : ∀ w, 0 < q (f w)) (hb : ∑ y ∈ univ.image f, q y ≤ 1) :
    ∑ w, Real.log (q (f w)) ≤ ∑ w, Real.log ((fibre f (f w):ℝ)/Fintype.card Ω) := by
  let N : ℝ := Fintype.card Ω
  have hN : 0 < N := by unfold N; positivity
  let a (y : Y) := (fibre f y:ℝ)/N
  have h (w : Ω) : Real.log (q (f w)) - Real.log (a (f w)) ≤ q (f w)/a (f w)-1 := by
    have ha : 0 < a (f w) := div_pos (by exact_mod_cast fibpos f w) hN
    rw [← Real.log_div (hq w).ne' ha.ne']
    exact Real.log_le_sub_one_of_pos (div_pos (hq w) ha)
  apply sub_nonpos.mp
  rw [← sum_sub_distrib]
  apply (sum_le_sum (fun w _ => h w)).trans
  rw [sum_sub_distrib,Finset.sum_const,card_univ,nsmul_eq_mul,mul_one,sub_nonpos]
  have he := sum_fiberwise_of_maps_to' (s:=(univ : Finset Ω)) (t:=univ.image f)
    (fun x hx => mem_image_of_mem f hx) (fun y => q y/a y)
  rw [← he]
  apply le_trans (b:=N * ∑ y ∈ univ.image f, q y)
  · rw [mul_sum]
    apply le_of_eq
    apply sum_congr rfl
    intro y hy
    obtain ⟨w,_,rfl⟩ := mem_image.mp hy
    rw [Finset.sum_const,nsmul_eq_mul]
    have hF : (fibre f (f w):ℝ) ≠ 0 := by exact_mod_cast (fibpos f w).ne'
    change (fibre f (f w):ℝ)*(q (f w)/((fibre f (f w):ℝ)/N)) = _
    field_simp
  · exact mul_le_of_le_one_right hN.le hb

theorem conditioned [Nonempty Ω] [Nonempty V] (f : Ω × V → Y) :
    (∑ v, entropy (sec f v))/Fintype.card V ≤ entropy f := by
  let q (y : Y) := (fibre f y:ℝ)/Fintype.card (Ω × V)
  have hq (w : Ω × V) : 0 < q (f w) := div_pos (by exact_mod_cast fibpos f w) (by positivity)
  have hb (v : V) : ∑ y ∈ univ.image (sec f v), q y ≤ 1 := by
    have e : (univ.image (sec f v)) ⊆ univ.image f := by
      intro y hy
      obtain ⟨w,_,rfl⟩ := mem_image.mp hy
      exact mem_image.mpr ⟨(w,v),mem_univ _,rfl⟩
    apply (sum_le_sum_of_subset_of_nonneg e (f:=q) (by intro;intros;unfold q;positivity)).trans
    unfold q
    rw [← sum_div,sum_fib,div_self (by positivity)]
  have h (v : V) := info_sum (sec f v) q (fun w => hq (w,v)) (hb v)
  simp_rw [entropy_eq_average_information]
  rw [Fintype.sum_prod_type_right,Fintype.card_prod,Nat.cast_mul]
  rw [← Finset.sum_div,div_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro v _
  simp only [Finset.sum_neg_distrib,← Finset.sum_div]
  have hh := h v
  simp only [q,Fintype.card_prod,Nat.cast_mul] at hh
  exact neg_le_neg (div_le_div_of_nonneg_right hh (by positivity))

def pairs (f : Ω × V → Y) : ℝ := ∑ v, ∑ w, (fibre (sec f v) (f (w,v)):ℝ)

theorem pairs_entropy [Nonempty Ω] [Nonempty V] (f : Ω × V → Y)
    (b : ℝ) (h : (2:ℝ)^b * pairs f ≤ Fintype.card V * (Fintype.card Ω:ℝ)^2) :
    b ≤ entropy f := by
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
  apply le_trans _ (conditioned f)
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

abbrev Bits (n : ℕ) := Fin n → Bool
noncomputable abbrev rows (n : ℕ) := ⌊(10:ℝ)*n/Real.log n⌋₊
theorem sizeBits (n : ℕ) : (Fintype.card (Bits n):ℝ) = 2^n := by simp [Bits]

theorem reducePairs (h : ∀ (n : ℕ) (hn : 2 ≤ n), 99 < Real.log n →
    (2:ℝ)^((n:ℝ)/10) * pairs (bitsOut n (rows n) (by omega)) ≤ (2:ℝ)^(3*n)) :
    OMA.S_mo_176987.FullStatement := by
  apply close small
  intro n hn hl
  apply pairs_entropy
  rw [sizeBits,← pow_mul,← pow_add,show n+n*2=3*n by omega]
  exact h n hn hl

-- A finite Fourier argument modulo 16 up to log n <= 250.

abbrev Z := ZMod 16
noncomputable def chi : AddChar Z ℂ := ZMod.stdAddChar

theorem chi_sum {T : Type} (s : Finset T) (f : T → Z) :
    chi (∑ i ∈ s, f i) = ∏ i ∈ s, chi (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih => rw [sum_insert ha,prod_insert ha,AddChar.map_add_eq_mul,ih]

theorem chi_orth (a : Z) : ∑ z : Z, chi (a*z) = if a = 0 then 16 else 0 := by
  split_ifs with h
  · simp [h,Z,ZMod.card]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar 16 h)

theorem chi_orth_pi {s : ℕ} (a : Fin s → Z) :
    (∑ w : Fin s → Z, chi (∑ i, a i * w i)) = if a = 0 then 16^s else 0 := by
  simp_rw [chi_sum]
  rw [← Fintype.prod_sum (κ:=fun _ : Fin s => Z) (fun i b => chi (a i*b))]
  simp_rw [chi_orth]
  split_ifs with h
  · simp [h]
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    apply Finset.prod_eq_zero (mem_univ i)
    exact ite_eq_right hi

noncomputable def fac (z : Z) : ℝ := ‖1+chi z‖
theorem fac_nonneg (z : Z) : 0 ≤ fac z := norm_nonneg _
theorem fac_le (z : Z) : fac z ≤ 2 := (norm_add_le _ _).trans (by simp [AddChar.norm_apply]; norm_num)



theorem fac_pow (z : Z) : ((fac z ^ 22:ℝ):ℂ) =
    ∑ i ∈ range 23, chi (((i:Z)-11)*z) * ↑(Nat.choose 22 i) := by
  have hz : chi z * chi (-z) = 1 := by rw [← AddChar.map_add_eq_mul];simp
  have h : (((fac z)^2:ℝ):ℂ) = (chi z + 1)^2 * chi (-z) := by
    unfold fac
    rw [Complex.sq_norm,←Complex.mul_conj,map_add,map_one,← AddChar.map_neg_eq_conj]
    linear_combination -(chi z+1) * hz
  rw [show 22 = 2*11 from rfl,pow_mul,Complex.ofReal_pow,h,mul_pow,←pow_mul,
    ←AddChar.map_nsmul_eq_pow,add_pow,Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  rw [one_pow,mul_one,←AddChar.map_nsmul_eq_pow]
  rw [mul_right_comm,←AddChar.map_add_eq_mul,nsmul_eq_mul,nsmul_eq_mul]
  push_cast
  rw [sub_mul,mul_neg,sub_eq_add_neg]

theorem fac_moment : (∑ z : Z, fac z ^ 22) = 16 * 705432 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [fac_pow]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul,chi_orth]
  rw [sum_eq_single_of_mem 11 (by simp)]
  · have h : Nat.choose 22 11 = 705432 := by decide
    rw [h]
    norm_num
  · intro b hb he
    replace hb := mem_range.mp hb
    have : (b:Z)-11 ≠ 0 := by revert he;interval_cases b <;> decide
    rw [ite_eq_right this,zero_mul]


variable {n s : ℕ}
abbrev charcol (D : Fin s → Fin n → Z) (w : Fin s → Z) (j : Fin n) : Z :=
  ∑ i, D i j * w i
abbrev output (D : Fin s → Fin n → Z) (x : Bits n) (i : Fin s) : Z :=
  ∑ j, D i j * (bit (x j):Z)
theorem charcol_sum (D : Fin s → Fin n → Z) (w : Fin s → Z) (y : Fin s → Z) :
    ‖∑ x : Bits n, chi (∑ i, (output D x i-y i)*w i)‖ =
    ∏ j, fac (charcol D w j) := by
  have e (x : Bits n) : chi (∑ i, (output D x i-y i)*w i) =
      chi (-(∑ i, y i*w i)) * ∏ j, chi (charcol D w j*(bit (x j) : Z)) := by
    rw [←chi_sum,← AddChar.map_add_eq_mul]
    simp only [output,charcol,sub_mul,sum_sub_distrib,Finset.sum_mul]
    rw [sub_eq_neg_add,sum_comm]
    congr 2
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro i _
    ring
  simp_rw [e]
  rw [← Finset.mul_sum,norm_mul,AddChar.norm_apply,one_mul]
  rw [← Fintype.prod_sum (κ:=fun _ : Fin n => Bool)
    (fun j b => chi (charcol D w j * (bit b:Z))),norm_prod]
  apply prod_congr rfl
  intro j _
  simp [fac,bit,add_comm]

theorem fibre_fourier (D : Fin s → Fin n → Z) (y : Fin s → Z) :
    (fibre (output D) y:ℝ)*16^s ≤ ∑ w : Fin s → Z, ∏ j, fac (charcol D w j) := by
  have e :
      (∑ x : Bits n, ∑ w : Fin s → Z, chi (∑ i, (output D x i-y i)*w i)) =
      (fibre (output D) y:ℂ)*(16:ℂ)^s := by
    have he (x : Bits n) : (∑ w : Fin s → Z, chi (∑ i, (output D x i-y i)*w i)) =
        if output D x = y then 16^s else 0 := by
      simpa only [Pi.sub_apply,sub_eq_zero] using chi_orth_pi (output D x-y)
    simp_rw [he]
    simp [fibre,←Finset.sum_filter]
  rw [Finset.sum_comm] at e
  have h := norm_sum_le (univ : Finset (Fin s → Z))
    (fun w => ∑ x : Bits n, chi (∑ i, (output D x i-y i)*w i))
  rw [e,norm_mul,norm_pow] at h
  simpa [charcol_sum] using h



noncomputable def u (z : Z) := fac z/2
noncomputable def c : ℝ := 705432 / 2^22
theorem hc : 0 < c := by unfold c;positivity
theorem unon (z : Z) : 0 ≤ u z := div_nonneg (fac_nonneg _) (by norm_num)
theorem ule (z : Z) : u z ≤ 1 := (div_le_one (by norm_num : (0:ℝ)<2)).mpr (fac_le z)
theorem umoment : (∑ z : Z, (u z) ^ 22) = 16 * c := by
  simp only [u,div_pow,←Finset.sum_div,fac_moment,c,mul_div_assoc]

theorem amgm22 (f : Fin 22 → ℝ) (h : ∀ i, 0 ≤ f i) :
    ∏ i, f i ≤ (∑ i, (f i)^22) / 22 := by
  have hh := Real.geom_mean_le_arith_mean_weighted univ (fun _ : Fin 22 => 1/22)
    (fun i => (f i)^22) (by intros; norm_num) (by norm_num)
    (by intro i _;exact pow_nonneg (h _) _)
  have he (i : Fin 22) : ((f i)^22) ^ ((1:ℝ)/22) = f i := by
    rw [←Real.rpow_natCast_mul (h i)]
    norm_num
  simp_rw [he] at hh
  rw [← Finset.mul_sum,one_div,inv_mul_eq_div] at hh
  exact hh

variable {d : ℕ}
theorem block_bound (p : Fin 22 × Fin d → Fin n) (hp : Function.Injective p) (z : Fin n → Z) :
    ∏ j, u (z j) ≤ (∑ b : Fin 22, (∏ k, u (z (p (b,k))))^22) / 22 := by
  apply le_trans _ (amgm22 (fun b => ∏ k, u (z (p (b,k)))) (by
    intro b;exact prod_nonneg (fun _ _ => unon _)))
  have h := prod_le_prod_of_subset_of_le_one₀ (f:=fun j => u (z j))
    (subset_univ (univ.image p)) (fun _ _ => unon _) (fun _ _ _ => ule _)
  rwa [prod_image hp.injOn,Fintype.prod_prod_type] at h

theorem block_sum (T : (Fin s → Z) → (Fin d → Z)) (h : Function.Injective T) :
    ∑ w, (∏ k, u (T w k))^22 ≤ (16 * c)^d := by
  let v (a : Fin d → Z) := ∏ k, u (a k)^22
  have hh := sum_le_sum_of_subset_of_nonneg (f:=v)
    (subset_univ (univ.image T)) (by
      intro x _ _
      exact prod_nonneg (by intro k _;exact pow_nonneg (unon _) _))
  rw [sum_image h.injOn] at hh
  unfold v at hh
  rw [← Fintype.prod_sum (κ:=fun _ : Fin d => Z) (fun _ z => u z ^ 22)] at hh
  simpa only [umoment,prod_const,card_univ,Fintype.card_fin,Finset.prod_pow] using hh



theorem atom_bound (D : Fin s → Fin n → Z) (p : Fin 22 × Fin d → Fin n)
    (hp : Function.Injective p) (ht : ∀ b, Function.Injective
      (fun w : Fin s → Z => fun k : Fin d => charcol D w (p (b,k)))) (y : Fin s → Z) :
    (fibre (output D) y:ℝ)*16^s/2^n ≤ (16 * c)^d := by
  apply (div_le_div_of_nonneg_right (fibre_fourier D y) (by positivity : (0:ℝ) ≤ 2^n)).trans
  rw [Finset.sum_div]
  have hv (w : Fin s → Z) :
      (∏ j, fac (charcol D w j)) / 2^n ≤
      (∑ b : Fin 22, (∏ k, u (charcol D w (p (b,k))))^22) / 22 := by
    apply le_trans _ (block_bound p hp _)
    simp [u,prod_div_distrib]
  apply (Finset.sum_le_sum (fun w _ => hv w)).trans
  rw [←Finset.sum_div,Finset.sum_comm]
  have h (b : Fin 22) := block_sum _ (ht b)
  apply le_trans (div_le_div_of_nonneg_right (sum_le_sum (s:=univ) (fun b _ => h b))
    (by norm_num : (0:ℝ) ≤ 22))
  simp

theorem c_le : (2:ℝ)^((51:ℝ)/20)*c ≤ 1 := by
  apply le_of_pow_le_pow_left₀ (n:=20) (by norm_num) zero_le_one
  rw [mul_pow,←Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  norm_num [c,show (51:ℝ)/20*20 = (51:ℕ) by norm_num, Real.rpow_natCast]



theorem fac_entropy (D : Fin s → Fin n → Z) (p : Fin 22 × Fin (s+15) → Fin n)
    (hp : Function.Injective p) (ht : ∀ b, Function.Injective
      (fun w : Fin s → Z => fun k : Fin (s+15) => charcol D w (p (b,k)))) :
    51 / 20 * ((s:ℝ)+15) - 60 ≤ entropy (output D) := by
  apply le_entropy_of_rpow_mul_fibre_le
  intro y
  have h := atom_bound D p hp ht y
  rw [div_le_iff₀ (by positivity),mul_pow,pow_add] at h
  have hh : (fibre (output D) y:ℝ) ≤ 16^15 * c^(s+15) * 2^n := by
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<16^s)
    apply h.trans
    exact le_of_eq (by ring)
  rw [sizeBits,Real.rpow_sub (by norm_num : (0:ℝ)<2)]
  have hc' : (2:ℝ)^((51:ℝ)/20*(s+15)) * c^(s+15) ≤ 1 := by
    have hpow := pow_le_one₀ (n:=s+15) (mul_nonneg (by positivity) hc.le) c_le
    rw [mul_pow,←Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)] at hpow
    push_cast at hpow
    exact hpow
  apply (mul_le_mul_of_nonneg_left hh (by positivity)).trans
  have he : (2:ℝ)^(60:ℝ) = 16^15 := by norm_num
  rw [he]
  calc
    _ = ((2:ℝ)^((51:ℝ)/20*(s+15)) * c^(s+15)) * 2^n := by field_simp
    _ ≤ _ := mul_le_of_le_one_left (by positivity) hc'



abbrev B := ZMod 2
def lift8 (a : B) : Z := if a = 0 then 0 else 8
theorem lift8_add : ∀ a b : B, lift8 (a+b) = lift8 a+lift8 b := by decide
theorem lift8_bit : ∀ (f : Bool) (a : B),
    lift8 ((bit f:B)*a) = (bit f:Z)*lift8 a := by decide
theorem lift8_inj : ∀ a : B, lift8 a = 0 → a = 0 := by decide
theorem lift8_sum {T : Type} (t : Finset T) (f : T → B) :
    lift8 (∑ i ∈ t, f i) = ∑ i ∈ t, lift8 (f i) := by
  classical
  induction t using Finset.induction with
  | empty => simp [lift8]
  | @insert a t ha ih => rw [sum_insert ha, sum_insert ha, lift8_add,ih]

theorem mod2_to_16 (D : Fin s → Fin d → Bool)
    (h : ∀ w : Fin s → B, (∀ j, (∑ i, (bit (D i j):B)*w i)=0) → w=0) :
    Function.Injective (fun w : Fin s → Z => fun j : Fin d => ∑ i, (bit (D i j):Z)*w i) := by
  have halve (w : Fin s → Z) (hz : ∀ j, (∑ i, (bit (D i j):Z)*w i)=0)
      (ht : ∀ i, (2:Z)*w i = 0) : w=0 := by
    have hex : ∀ a : Z, 2*a=0 → ∃ b : B, a = lift8 b := by decide
    choose z he using fun i => hex (w i) (ht i)
    have hh : z = 0 := by
      apply h
      intro j
      apply lift8_inj
      rw [lift8_sum]
      simp_rw [lift8_bit,←he]
      exact hz j
    funext i
    simp [he,hh,lift8]
  intro x y hxy
  have step (k : Z) (ht : ∀ i, (2*k)*(x i-y i)=0) : ∀ i, k*(x i-y i)=0 := by
    have e : (fun i => k*(x i-y i)) = (0 : Fin s → Z) := by
      apply halve
      · intro j
        simp_rw [mul_left_comm (bit (D _ j):Z) k,←mul_sum,mul_sub,Finset.sum_sub_distrib]
        have hj : ∑ i, (bit (D i j):Z)*x i = ∑ i, (bit (D i j):Z)*y i := congrFun hxy j
        rw [hj,sub_self,mul_zero]
      · intro i
        rw [← mul_assoc]
        exact ht i
    exact fun i => congrFun e i
  have h0 : (2:Z)*8 = 0 := by decide
  have h8 := step 8 (by simp [h0])
  have h4 := step 4 (by rw [show (2:Z)*4=8 by decide];exact h8)
  have h2 := step 2 (by rw [show (2:Z)*2=4 by decide];exact h4)
  funext i
  simpa [sub_eq_zero] using step 1 (by rw [mul_one];exact h2) i


-- Localized version of para1lel's pivot argument for one block.
theorem blockKernel (n s L d : ℕ) (hn : 0 < n) (hs : 0 < s) (hL : s ≤ L) (hLd : L + d ≤ n)
    (a : Fin s → ZMod 2) (ha : a ≠ 0) :
    (Finset.univ.filter (fun r : Bits n =>
      ∀ j : Fin n, L ≤ j.val → j.val < L+d → (∑ i : Fin s, a i * (bit (r (shiftIdx n hn i.val j)) : B)) = 0)).card ≤
      2 ^ (n - d) := by
  classical
  let support : Finset (Fin s) := univ.filter (fun i => a i ≠ 0)
  have hsupport : support.Nonempty := by
    by_contra he
    apply ha
    funext i
    by_contra hi
    exact he ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩
  let k := support.min' hsupport
  have hk0 : a k ≠ 0 := (mem_filter.mp (support.min'_mem hsupport)).2
  have hk (i : Fin s) (hi : a i ≠ 0) : k.val ≤ i.val :=
    support.min'_le i (mem_filter.mpr ⟨mem_univ i, hi⟩)
  have hks := k.isLt
  let kernel : Finset (Bits n) := univ.filter (fun r =>
    ∀ j : Fin n, L ≤ j.val → j.val < L+d → (∑ i : Fin s, a i * (bit (r (shiftIdx n hn i.val j)) : B)) = 0)
  -- For j from L through L+d-1, the equation at j determines the bit at j - k.
  -- Keep the prefix before this determined interval and the suffix after it.
  let free (u : Fin (n - d)) : Fin n :=
    ⟨if u.val < L - k.val then u.val else u.val + d, by
      have := u.isLt
      split <;> omega⟩
  let restrictFree (r : Bits n) (u : Fin (n - d)) : Bool := r (free u)
  have hinj : Set.InjOn restrictFree ↑kernel := by
    intro r hr r' hr' heq
    have hrs := (mem_filter.mp (show r ∈ kernel from hr)).2
    have hrs' := (mem_filter.mp (show r' ∈ kernel from hr')).2
    have hfree (u : Fin (n - d)) : r (free u) = r' (free u) := congrFun heq u
    have hbits : ∀ (t : ℕ) (ht : t < n), r ⟨t, ht⟩ = r' ⟨t, ht⟩ := by
      intro t
      induction t using Nat.strong_induction_on with
      | h t ih =>
        intro ht
        by_cases hprefix : t < L - k.val
        · let u : Fin (n - d) := ⟨t, by omega⟩
          have hu : free u = ⟨t, ht⟩ := Fin.ext (ite_eq_left hprefix)
          simpa only [hu] using hfree u
        by_cases hsuffix : L + d - k.val ≤ t
        · let u : Fin (n - d) := ⟨t - d, by omega⟩
          have hu : free u = ⟨t, ht⟩ := by
            have hup : ¬ u.val < L - k.val := by
              change ¬ t - d < L - k.val
              omega
            apply Fin.ext
            change (if u.val < L - k.val then u.val else u.val + d) = t
            rw [ite_eq_right hup]
            change t - d + d = t
            omega
          simpa only [hu] using hfree u
        let j : Fin n := ⟨t + k.val, by omega⟩
        have hij (i : Fin s) : i.val ≤ j.val := by
          have := i.isLt
          change i.val ≤ t + k.val
          omega
        let term (v : Bits n) (i : Fin s) := a i * (bit (v (shiftIdx n hn i.val j)):B)
        have hsum : (∑ i ∈ (univ : Finset (Fin s)).erase k, term r i) =
            ∑ i ∈ (univ : Finset (Fin s)).erase k, term r' i := by
          apply sum_congr rfl
          intro i hi
          by_cases hai : a i = 0
          · simp [term, hai]
          have hki : k.val < i.val :=
            lt_of_le_of_ne (hk i hai) (fun h => (mem_erase.mp hi).1 (Fin.ext h.symm))
          have hjt : j.val - i.val < t := by
            change t + k.val - i.val < t
            omega
          simpa only [term, circShiftIdx_eq_sub n hn i.val j (hij i)] using
            congrArg (fun z => a i * (bit z:B)) (ih (j.val - i.val) hjt (by omega))
        have heqTerms : (∑ i ∈ (univ : Finset (Fin s)).erase k, term r i) + term r k =
            (∑ i ∈ (univ : Finset (Fin s)).erase k, term r' i) + term r' k := by
          rw [sum_erase_add _ _ (mem_univ k), sum_erase_add _ _ (mem_univ k)]
          exact (hrs j (by dsimp [j];omega) (by dsimp [j];omega)).trans (hrs' j (by dsimp [j];omega) (by dsimp [j];omega)).symm
        rw [← hsum] at heqTerms
        have hlast := mul_left_cancel₀ hk0 (add_left_cancel heqTerms)
        have hshift : shiftIdx n hn k.val j = ⟨t, ht⟩ := by
          rw [circShiftIdx_eq_sub n hn k.val j (hij k)]
          apply Fin.ext
          change t + k.val - k.val = t
          omega
        apply injective_bit
        simpa only [term,hshift] using hlast
    funext i
    exact hbits i.val i.isLt
  have hcard := card_le_card_of_injOn (t := (univ : Finset (Fin (n - d) → Bool)))
    restrictFree (fun _ _ => mem_univ _) hinj
  change kernel.card ≤ _
  simpa [Fintype.card_fun] using hcard




def start (s : ℕ) (b : Fin 22) := s+b.val*(s+15)
abbrev fit (s n : ℕ) := s+22*(s+15) ≤ n
theorem start_end (b : Fin 22) (h : fit s n) : start s b+(s+15) ≤ n := by
  have := Nat.mul_le_mul_right (s+15) (show b.val+1 ≤ 22 from b.isLt)
  rw [Nat.add_mul,one_mul] at this
  unfold start
  unfold fit at h
  omega

def posBlock (h : fit s n) (a : Fin 22 × Fin (s+15)) : Fin n :=
  ⟨start s a.1 + a.2.val, by
    have := start_end a.1 h
    have := a.2.isLt
    omega⟩
theorem block_inj (h : fit s n) : Function.Injective (posBlock h) := by
  rintro ⟨b,k⟩ ⟨b',k'⟩ he
  have hval : s+b.val*(s+15)+k.val = s+b'.val*(s+15)+k'.val := congrArg Fin.val he
  have hb : b.val = b'.val := by
    rcases lt_trichotomy b.val b'.val with hlt|he|hgt
    · have := Nat.mul_le_mul_right (s+15) (show b.val+1 ≤ b'.val from hlt)
      rw [Nat.add_mul,one_mul] at this
      omega
    · exact he
    · have := Nat.mul_le_mul_right (s+15) (show b'.val+1 ≤ b.val from hgt)
      rw [Nat.add_mul,one_mul] at this
      omega
  rw [hb] at hval
  exact Prod.ext (Fin.ext hb) (Fin.ext (Nat.add_left_cancel hval))

theorem good_blocks (h : fit s n) (hn : 0<n) (hs : 0<s) :
    ∃ bad : Finset (Bits n), 1000*bad.card ≤ 2^n ∧ ∀ r ∉ bad, ∀ b : Fin 22, ∀ w : Fin s → B,
      (∀ k : Fin (s+15), ∑ i, (bit (r (shiftIdx n hn i.val
        (posBlock h (b,k)))):B)*w i=0) → w=0 := by
  classical
  let T := (univ : Finset (Fin s → B)).erase 0
  let F (b : Fin 22) (a : Fin s → B) := univ.filter (fun r : Bits n =>
    ∀ j : Fin n, start s b ≤ j.val → j.val < start s b+(s+15) →
      (∑ i : Fin s, a i * (bit (r (shiftIdx n hn i.val j)):B)) = 0)
  let bad := univ.biUnion (fun b : Fin 22 => T.biUnion (F b))
  refine ⟨bad,?_,?_⟩
  · have hT : T.card ≤ 2^s := by
      apply (card_le_univ _).trans
      simp [B,ZMod.card]
    have hbad : bad.card ≤ 22*(2^s * 2^(n-(s+15))) := by
      have hb (b : Fin 22) : (T.biUnion (F b)).card ≤ 2^s * 2^(n-(s+15)) := by
        refine (card_biUnion_le_card_mul T (F b) (2^(n-(s+15))) ?_).trans
          (Nat.mul_le_mul_right _ hT)
        intro a ha
        exact blockKernel n s _ _ hn hs (Nat.le_add_right _ _) (start_end b h) a (mem_erase.mp ha).1
      simpa using card_biUnion_le_card_mul univ _ _ (fun b _ => hb b)
    apply (Nat.mul_le_mul_left 1000 hbad).trans
    rw [←pow_add,←mul_assoc]
    have hpow : 1000*22 ≤ 2^15 := by norm_num
    apply (Nat.mul_le_mul_right _ hpow).trans
    rw [←pow_add,show 15+(s+(n-(s+15)))=n by unfold fit at h;omega]
  · intro r hr b w hw
    by_contra he
    apply hr
    refine mem_biUnion.mpr ⟨b,mem_univ _,mem_biUnion.mpr ⟨w,
      mem_erase.mpr ⟨he,mem_univ _⟩,mem_filter.mpr ⟨mem_univ _,?_⟩⟩⟩
    intro j hj hj'
    let k : Fin (s+15) := ⟨j.val-start s b,by omega⟩
    have he : posBlock h (b,k) = j := by
      apply Fin.ext
      change start s b+(j.val-start s b)=_
      omega
    have hh := hw k
    rw [he] at hh
    simpa only [mul_comm] using hh



theorem comm_entropy [Nonempty Ω] [Nonempty V] (f : Ω × V → Y) :
    (∑ w, entropy (fun v => f (w,v)))/Fintype.card Ω ≤ entropy f := by
  let e := Equiv.prodComm V Ω
  have he (x : V × Ω) : fibre (f ∘ e) ((f ∘ e) x) = fibre f (f (e x)) := by
    simp only [fibre, Function.comp_apply,Finset.card_filter]
    exact e.sum_comp (fun y => if f y = f (e x) then (1:ℕ) else 0)
  have hh : entropy (f ∘ e) = entropy f := by
    rw [entropy_eq_average_information,entropy_eq_average_information]
    simp_rw [he,Fintype.card_congr e]
    exact congrArg (fun r : ℝ => r/(Fintype.card (Ω×V):ℝ))
      (e.sum_comp (fun y => -(Real.log ((fibre f (f y):ℝ)/Fintype.card (Ω×V))/Real.log 2)))
  rw [←hh]
  exact conditioned (f ∘ e)

theorem nonneg_entropy [Nonempty Ω] (f : Ω → Y) : 0 ≤ entropy f := by
  apply le_entropy_of_rpow_mul_fibre_le
  intro a
  simp only [Real.rpow_zero,one_mul]
  exact_mod_cast Finset.card_le_univ _

theorem good_entropy {m : ℕ} (h : fit s n) (hn : 0<n) (hsm : s ≤ m) (r : Bits n)
    (hgood : ∀ b : Fin 22, ∀ w : Fin s → B, (∀ k : Fin (s+15),
      ∑ i, (bit (r (shiftIdx n hn i.val (posBlock h (b,k)))):B)*w i=0) → w=0) :
    51 / 20 * ((s:ℝ)+15) - 60 ≤ entropy (fun v => bitsOut n m hn (r,v)) := by
  let D (i : Fin s) (j : Fin n) := (bit (r (shiftIdx n hn i.val j)):Z)
  let π (y : Fin m → ℤ) (i : Fin s) := (y (Fin.castLE hsm i) : Z)
  have he : π ∘ (fun v => bitsOut n m hn (r,v)) = output D := by
    funext v i
    simp [π,D,output,bitsOut,circ]
  apply le_trans _ (entropy_comp_le _ π)
  rw [he]
  apply fac_entropy _ _ (block_inj h)
  intro b
  exact mod2_to_16 (fun i k => r (shiftIdx n hn i.val (posBlock h (b,k)))) (hgood b)



theorem medium (n : ℕ) (hn : 2 ≤ n) (hl : 99 < Real.log n) (hu : Real.log n ≤ 250) :
    (n:ℝ)/10 ≤ entropy (bitsOut n (rows n) (by omega)) := by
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
  apply le_trans _ (comm_entropy _)
  rw [le_div_iff₀ (by positivity : (0:ℝ)<Fintype.card (Bits n))]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ good)
    (fun _ _ _ => nonneg_entropy _))
  apply le_trans _ (sum_le_sum (s:=good) (f:=fun _ => R)
    (fun r hr' => good_entropy h hn0 hsm r (hgood r (mem_sdiff.mp hr').2)))
  rw [sum_const,nsmul_eq_mul]
  have hp := mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (Fintype.card (Bits n)))
  linarith only [hp,mul_le_mul_of_nonneg_right hc hr0]

theorem through250 (n : ℕ) (hn : 2 ≤ n) (hu : Real.log n ≤ 250) :
    (n:ℝ)/10 ≤ entropy (bitsOut n (rows n) (by omega)) := by
  by_cases hl : Real.log n ≤ 99
  · exact small n hn hl
  · exact medium n hn (not_le.mp hl) hu

theorem finish (h : ∀ (n : ℕ) (hn : 2 ≤ n), 250 < Real.log n →
    (2:ℝ)^((n:ℝ)/10) * pairs (bitsOut n (rows n) (by omega)) ≤ (2:ℝ)^(3*n)) :
    OMA.S_mo_176987.FullStatement := by
  refine ⟨2,fun n hn => ?_⟩
  rcases le_or_gt (Real.log n) 250 with hl|hl
  · exact through250 n hn hl
  · change (n:ℝ)/10 ≤ entropy (bitsOut n (rows n) (by omega))
    apply pairs_entropy
    rw [sizeBits,← pow_mul,← pow_add,show n+n*2=3*n by omega]
    exact h n hn hl


-- Choose the power of two and check the constants for log n > 250.
open Real
theorem log_little {L : ℝ} (h : 250 < L) : log (5*L) ≤ L/10 := by
  have hp : 0 < L := by linarith
  have hs := Real.log_le_sub_one_of_pos (show 0 < L/250 by positivity)
  rw [show 5*L=1250*(L/250) by ring,Real.log_mul (by norm_num) (by positivity)]
  have hh := Real.log_le_log (by norm_num : (0:ℝ)<1250) (by norm_num : (1250:ℝ) ≤ 2^11)
  rw [Real.log_pow] at hh
  norm_num only [Nat.cast_ofNat] at hh
  linarith [log_two_lt_d9]

theorem choose_m (n : ℕ) (hn : 2 ≤ n) (h : 250 < log n) :
    ∃ k : ℕ, 22*2^(k+1) ≤ rows n ∧ 600*2^(k+1) ≤ n ∧
      (n:ℝ) < 5*(2^(k+1):ℕ)*log n := by
  have hp : 0 < log n := by linarith
  have hr : 48 ≤ rows n := by
    have hw := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ)<n/10)
    rw [Real.log_div (by positivity) (by norm_num)] at hw
    apply Nat.le_floor
    rw [le_div_iff₀ hp]
    norm_num only [Nat.cast_ofNat]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10)]
  let b := rows n/24
  have hb : 2 ≤ b := by unfold b;omega
  have ha := Nat.pow_log_le_self 2 (show b≠0 by omega)
  have hc := Nat.lt_pow_succ_log_self (by decide : 1 < 2) b
  have he : Nat.log 2 b≠0 := by intro e;rw [e] at hc;norm_num at hc;omega
  refine ⟨Nat.log 2 b-1,?_⟩
  rw [Nat.sub_add_cancel (by omega)]
  let m := 2^Nat.log 2 b
  have hm : 24*m ≤ rows n := by
    rw [mul_comm];exact (Nat.le_div_iff_mul_le (by decide : 0<24)).mp ha
  have hu : rows n < 48*m := by
    rw [pow_succ] at hc
    unfold m b at *;omega
  have h1 := (show ((24*m:ℕ):ℝ) ≤ rows n by exact_mod_cast hm).trans
    (Nat.floor_le (by positivity : (0:ℝ) ≤ 10*n/log n))
  rw [le_div_iff₀ hp] at h1
  push_cast at h1
  have h2 := (Nat.floor_lt (by positivity : (0:ℝ) ≤ 10*n/log n)).mp hu
  rw [div_lt_iff₀ hp] at h2
  push_cast at h2
  refine ⟨by omega,?_,?_⟩
  · have h3 : 600*(m:ℝ) ≤ n := by nlinarith [Nat.cast_nonneg (α:=ℝ) m]
    exact_mod_cast h3
  change (n:ℝ) < 5*m*log n
  nlinarith [Nat.cast_nonneg (α:=ℝ) n]

theorem numerical (n m : ℕ) (hm : 0 < m) (hl : 250 < log n) (hn : 600*m ≤ n)
    (hu : (n:ℝ)<5*m*log n) :
    (2:ℝ)^((n:ℝ)/10)*((exp (-2)^m)^(n/(24*m))+(exp 18/√m)^m) ≤ 1 := by
  have hp : 0 < n := by omega
  have hh : 0 < log n := by linarith
  have h5 := log_le_log (by positivity : (0:ℝ)<n) hu.le
  rw [show 5*(m:ℝ)*log n=m*(5*log n) by ring,log_mul (by positivity) (by positivity)] at h5
  have hlm : (9/10)*log n ≤ log m := by linarith [log_little hl]
  have hn' : 600*(m:ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : (exp 18/√m)^m ≤ exp (-3/40*n) := by
    have he : exp 18/√m=exp (18-log m/2) := by
      rw [←log_sqrt (by positivity),Real.exp_sub,Real.exp_log (by positivity)]
    rw [he,←Real.exp_nat_mul,Real.exp_le_exp]
    linarith only [hu,mul_le_mul_of_nonneg_left hlm (Nat.cast_nonneg (α:=ℝ) m),
      mul_le_mul_of_nonneg_left hl.le (Nat.cast_nonneg (α:=ℝ) m),Nat.cast_nonneg (α:=ℝ) n]
  have h₂ : (exp (-2)^m)^(n/(24*m)) ≤ exp (-3/40*n) := by
    let r := n/(24*m)
    have hw : (n:ℝ) < 24*m*((r:ℝ)+1) := by
      exact_mod_cast Nat.lt_mul_div_succ n (by positivity : 0 < 24*m)
    rw [←Real.exp_nat_mul,←Real.exp_nat_mul,Real.exp_le_exp]
    change (r:ℝ)*((m:ℝ)* -2) ≤ _
    linarith only [hw,hn',Nat.cast_nonneg (α:=ℝ) n]
  apply (mul_le_mul_of_nonneg_left (add_le_add h₂ h₁) (by positivity :
    0 ≤ (2:ℝ)^((n:ℝ)/10))).trans
  rw [←two_mul,Real.rpow_def_of_pos (by norm_num),←Real.exp_log (by norm_num : (0:ℝ)<2)]
  rw [Real.log_exp,←Real.exp_add,←Real.exp_add,Real.exp_le_one_iff]
  have he : (600:ℝ) ≤ n := by exact_mod_cast (by omega : 600 ≤ n)
  linarith only [he,Real.log_two_lt_d9,mul_le_mul_of_nonneg_right Real.log_two_lt_d9.le
    (Nat.cast_nonneg (α:=ℝ) n)]

theorem large_n (n : ℕ) (hn : 2 ≤ n) (hl : 250 < log n) :
    (2:ℝ)^((n:ℝ)/10) * pairs (bitsOut n (rows n) (by omega)) ≤ (2:ℝ)^(3*n) := by
  obtain ⟨k,hk,hs,hu⟩ := choose_m n hn hl
  let m := 2^(k+1)
  let r := n/(24*m)
  have hm : 0 < m := by unfold m;positivity
  let : NeZero m := ⟨hm.ne'⟩
  have he : m=2^k+2^k := by rw [←mul_two,←pow_succ]
  have hfit : 24*m*r ≤ n := by rw [mul_comm];exact Nat.div_mul_le_self _ _
  let f := bitsOut n (rows n) (by omega)
  have hb := Osc.pair_bound hfit (by omega) (k+1) rfl he (sec f)
    (fun v x z hx => Osc.proj_eq (by omega) hk v x z hx)
  apply (mul_le_mul_of_nonneg_left hb (by positivity :
    (0:ℝ) ≤ 2^((n:ℝ)/10))).trans
  rw [mul_left_comm]
  exact mul_le_of_le_one_right (by positivity) (numerical n m hm hl hs hu)
end Circulant

theorem OMA.S_mo_176987.solution : OMA.S_mo_176987.FullStatement := by
  exact Circulant.finish Circulant.large_n

open OMA.S_mo_176987 in
theorem entropy_all_n (n : ℕ) (hn : 2 ≤ n) :
    (n : ℝ) / 10 ≤ entropy (fun p : (Fin n → Bool) × (Fin n → Bool) =>
      circ n ⌊(10 : ℝ) * n / Real.log n⌋₊ (by omega)
        (fun j => bit (p.1 j)) (fun j => bit (p.2 j))) := by
  obtain ⟨_,h⟩ := OMA.S_mo_176987.solution
  exact h n hn
