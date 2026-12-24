module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Combinatorics.PermutationAvoidance.Parity

-- Reorganized for Lean 4.35.0. See NOTICE for sources and credits.

@[expose] public section

namespace Avoidance
open OMA.S_oeis_a053617 Finset
variable {n : ℕ}
open scoped Classical
open scoped PowerSeries.WithPiTopology
open PowerSeries
noncomputable section
variable {z₀ : S} {ι κ : Type}
variable {t c₀ : S}

/- Arithmetic argument. Use integral Hankel determinants for the Euler
   derivatives. A sufficiently large determinant has to vanish, and the
   resulting differential system would force an excluded algebraic relation. -/

namespace Arithmetic
open Matrix
abbrev PS := PowerSeries ℚ
abbrev CS := PowerSeries ℂ

section Kronecker
variable {F : Type} [Field F] (u : ℕ → F)
def hank (n : ℕ) : Matrix (Fin n) (Fin n) F :=
  Matrix.of (fun i j => u (i.val+j.val))
def combo {n : ℕ} (v : Fin n → F) (k : ℕ) := ∑ i, u (k+i.val)*v i

theorem combo_zero {n m : ℕ} (v : Fin (n+1) → F) (x : Fin (m+1) → F)
    (hx : (hank u (m+1)).mulVec x=0) (k : ℕ) (hk : n+k ≤ m) :
    ∑ j, combo u v (k+j.val)*x j=0 := by
  have hh (i : Fin (n+1)) : ∑ j, u (k+j.val+i.val)*x j=0 := by
    have h := congrFun hx ⟨k+i.val,by omega⟩
    simp only [mulVec_apply,hank,dotProduct,Matrix.row,of_apply,Pi.zero_apply] at h
    simpa only [add_right_comm k i.val] using h
  unfold combo
  simp_rw [sum_mul]
  rw [Finset.sum_comm]
  exact sum_eq_zero fun i _ => by
    simp_rw [mul_right_comm (u _) (v i)]
    rw [←sum_mul,hh,zero_mul]

theorem hank_grow {n m : ℕ} (h : (hank u n).det ≠ 0) (hn : n ≤ m)
    (v : Fin (n+1) → F) (hz : ∀ j < m, combo u v j=0)
    (he : combo u v m ≠ 0) : (hank u (m+1)).det ≠ 0 := by
  rw [Ne,←Matrix.exists_mulVec_eq_zero_iff]
  rintro ⟨x,hx,hx'⟩
  have hi (k : ℕ) (hk : n+k ≤ m) (i : Fin (m+1)) (hki : k+i.val=m) : x i=0 := by
    induction k using Nat.strong_induction_on generalizing i with
    | h k ih =>
      have t := combo_zero u v x hx' k hk
      rw [sum_eq_single_of_mem i (mem_univ _),hki] at t
      · exact (mul_eq_zero.mp t).resolve_left he
      intro j _ hji
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hji) with hj|hj
      · rw [hz _ (by omega),zero_mul]
      · rw [ih (m-j.val) (by omega) (by omega) j (by omega),mul_zero]
  let e : Fin n → Fin (m+1) := Fin.castLE (by omega)
  have hp : (hank u n).mulVec (x ∘ e) = 0 := by
    funext i
    refine Eq.trans ?_ (congrFun hx' (e i))
    apply Fintype.sum_of_injective e (Fin.castLE_injective _)
    · intro j hj
      have hnj : n ≤ j.val := by
        by_contra! hh
        exact hj ⟨⟨j.val,hh⟩,rfl⟩
      rw [hi (m-j.val) (by omega) j (by omega),mul_zero]
    · exact fun _ => rfl
  have hm := Matrix.mulVec_injective_of_det_ne_zero h (hp.trans (mulVec_zero _).symm)
  apply hx
  funext i
  by_cases hh : i.val < n
  · exact congrFun hm ⟨i.val,hh⟩
  · exact hi (m-i.val) (by omega) i (by omega)

theorem hank_recur (N : ℕ) (h : ∀ n ≥ N, (hank u n).det=0) :
    ∃ (n : ℕ) (v : Fin (n+1) → F), v ≠ 0 ∧ ∀ k, combo u v k=0 := by
  let n := Nat.findGreatest (fun j => (hank u j).det ≠ 0) N
  have hn : (hank u n).det ≠ 0 :=
    Nat.findGreatest_spec (P:=fun j => (hank u j).det ≠ 0) (Nat.zero_le N) (show (hank u 0).det≠0 by rw [det_fin_zero];exact one_ne_zero)
  have hh (m : ℕ) (hm : n < m) : (hank u m).det=0 := by
    rcases le_or_gt N m with hl|hl
    · exact h _ hl
    exact not_not.mp (Nat.findGreatest_is_greatest hm hl.le)
  obtain ⟨v,hv,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr (hh (n+1) (by omega))
  refine ⟨n,v,hv,?_⟩
  by_contra! hq
  let k := Nat.find hq
  have hk : combo u v k≠0 := Nat.find_spec hq
  have hk' : ∀ j < k, combo u v j=0 := fun j hj => not_not.mp (Nat.find_min hq hj)
  have hk'' : n ≤ k := by
    by_contra! h'
    exact hk (congrFun he ⟨k,by omega⟩)
  exact hank_grow u hn hk'' v hk' hk (hh (k+1) (by omega))

def seqOf (f : PowerSeries F) (j : ℕ) := coeff j f

theorem hank_rational (f : PowerSeries F) (N : ℕ)
    (h : ∀ n ≥ N, (hank (seqOf f) n).det=0) :
    ∃ p : PowerSeries F, p≠0 ∧ poly p ∧ poly (p*f) := by
  obtain ⟨n,v,hv,he⟩ := hank_recur _ N h
  let p := ∑ i : Fin (n+1), PowerSeries.C (v i)*X^(n-i.val)
  have e (m : ℕ) : coeff m p= ∑ i : Fin (n+1), v i * if m=n-i.val then 1 else 0 := by
    simp only [p,map_sum,coeff_C_mul,coeff_X_pow]
  refine ⟨p,?_,⟨n+1,?_⟩,⟨n,?_⟩⟩
  · intro ep
    apply hv
    funext i
    have hi := e (n-i.val)
    rw [ep,map_zero,sum_eq_single_of_mem i (mem_univ _),ite_eq_left rfl,mul_one] at hi
    · exact hi.symm
    intro j _ hj
    rw [ite_eq_right (by omega),mul_zero]
  · intro m hm
    rw [e];exact sum_eq_zero fun i _ => by rw [ite_eq_right (by omega),mul_zero]
  · intro m hm
    simp only [p,sum_mul,map_sum,mul_assoc,coeff_C_mul,coeff_X_pow_mul']
    refine Eq.trans ?_ (he (m-n))
    apply sum_congr rfl
    intro i _
    rw [ite_eq_left (by omega),show m-(n-i.val)=m-n+i.val by omega,mul_comm]
    rfl
end Kronecker

section FilterMatrix
variable {F : Type} [Field F] (b u : ℕ → F)
def feed (n : ℕ) := ∑ j ∈ range (n+1), b (n-j)*u j
theorem feed_eq (a c : PowerSeries F) (n : ℕ) :
    feed (seqOf a) (seqOf c) n = seqOf (a*c) n := by
  rw [show a*c=c*a by ring,seqOf,coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
    coeff i c * coeff j a)]
  exact sum_congr rfl (fun j _ => mul_comm _ _)

theorem feed_zero : feed b u 0=b 0*u 0 := by simp [feed]
theorem feed_next (n : ℕ) :
    feed b u (n+1)=b (n+1)*u 0+feed b (fun j => u (j+1)) n := by
  simp only [feed,Finset.sum_range_succ' (n:=n+1),Nat.sub_zero,Nat.add_sub_add_right,add_comm _ (b (n+1)*u 0)]
theorem feed_add (v : ℕ → F) (n : ℕ) :
    feed b (fun i => u i + v i) n = feed b u n + feed b v n := by
  simp only [feed,mul_add,sum_add_distrib]
theorem feed_scale (t : F) (n : ℕ) :
    feed b (fun j => t*u j) n=t*feed b u n := by
  simp only [feed,mul_sum,mul_left_comm t]
def both (i j : ℕ) := feed b (fun k => feed b (fun l => u (l+k)) i) j
theorem both_start (j : ℕ) : both b u 0 j=b 0*feed b u j := by
  simp only [both,feed_zero,zero_add,feed_scale]
theorem both_next (i j : ℕ) : both b u (i+1) j =
    b (i+1)*feed b u j + (both b u i (j+1)-b (j+1)*feed b u i) := by
  unfold both
  rw [feed_next b _ j]
  simp only [Nat.add_zero,add_sub_cancel_left]
  simp only [feed_next b _ i,zero_add,feed_add,feed_scale]
  simp only [show ∀ l k : ℕ, l+1+k=l+(k+1) by intros;omega]
def low (n : ℕ) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j => if j.val ≤ i.val then b (i.val-j.val) else 0
theorem low_det (n : ℕ) : (low b n).det = b 0 ^ n := by
  have h : (low b n).IsLowerTriangular := by
    intro i j hij
    exact ite_eq_right (not_le.mpr (show i.val < j.val from hij))
  rw [det_of_isLowerTriangular _ h]
  simp [low]

theorem low_apply (n : ℕ) (i : Fin n) : ∑ j : Fin n, low b n i j*u j.val = feed b u i.val := by
  rw [show ∑ j : Fin n, low b n i j*u j.val =
    ∑ j ∈ range n, (if j ≤ i.val then b (i.val-j) else 0)*u j from
    Fin.sum_univ_eq_sum_range (fun j => (if j ≤ i.val then b (i.val-j) else 0)*u j) n]
  symm
  refine sum_subset_zero_on_sdiff (range_mono i.isLt) ?_ ?_
  · intro j hj
    rw [ite_eq_right (show ¬j ≤ i.val from fun h => (mem_sdiff.mp hj).2 (mem_range.mpr (by omega))),zero_mul]
  · intro j hj
    rw [ite_eq_left (show j ≤ i.val from Nat.le_of_lt_succ (mem_range.mp hj))]
theorem both_entry (n : ℕ) (i j : Fin n) :
    (low b n * hank u n * (low b n)ᵀ) i j=both b u i.val j.val := by
  rw [Matrix.mul_apply,both,←low_apply b _ n]
  apply sum_congr rfl
  intro k _
  rw [transpose_apply,mul_comm,Matrix.mul_apply,←low_apply b _ n]
  rfl
end FilterMatrix

def toQ : S →+* PS := PowerSeries.map (Int.castRingHom ℚ)

theorem seqQ (b : S) (i : ℕ) : seqOf (toQ b) i=(↑(coeff i b : ℤ):ℚ) := by
  rw [seqOf,toQ,coeff_map];rfl

theorem both_integral {a b : S} {f : PS} (he : toQ b * f=toQ a) (i j : ℕ) :
    ∃ z : ℤ, both (seqOf (toQ b)) (seqOf f) i j=(z:ℚ) := by
  induction i generalizing j with
  | zero =>
    refine ⟨coeff 0 b*coeff j a,?_⟩
    rw [both_start,feed_eq,he,seqQ,seqQ,Int.cast_mul]
  | succ i ih =>
    obtain ⟨z,hz⟩ := ih (j+1)
    refine ⟨coeff (i+1) b * coeff j a + (z - coeff (j+1) b * coeff i a),?_⟩
    rw [both_next,hz,feed_eq,feed_eq,he,seqQ,seqQ,seqQ,seqQ]
    push_cast
    rfl

theorem hank_large {a b : S} {f : PS} (he : toQ b*f=toQ a) (hb : coeff 0 b ≠ 0)
    (n : ℕ) (hn : (hank (seqOf f) n).det≠0) :
    1 ≤ (‖(↑(coeff 0 b : ℤ):ℚ)‖^2)^n*‖(hank (seqOf f) n).det‖ := by
  choose z hz using both_integral he
  let M : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => z i.val j.val
  have em : low (seqOf (toQ b)) n*hank (seqOf f) n*(low (seqOf (toQ b)) n)ᵀ =
      M.map (fun i => (i:ℚ)) := by
    ext i j
    rw [both_entry,hz];rfl
  have e := congrArg Matrix.det em
  rw [det_mul,det_mul,det_transpose,low_det,←Int.cast_det,seqQ] at e
  have h : (↑(coeff 0 b : ℤ):ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb
  have hh : (M.det:ℚ)≠0 := e ▸ mul_ne_zero (mul_ne_zero (pow_ne_zero n h) hn) (pow_ne_zero n h)
  have h' : 1 ≤ ‖(M.det:ℚ)‖ := by
    rw [←Rat.norm_cast_real,Real.norm_eq_abs,Rat.cast_intCast,←Int.cast_abs]
    exact_mod_cast Int.one_le_abs (Int.cast_ne_zero.mp hh)
  rw [←e,norm_mul,norm_mul,norm_pow] at h'
  rw [pow_right_comm,pow_two]
  convert h' using 1
  ring

theorem det_small {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (B : ℝ) (hB : 0 ≤ B)
    (hm : ∀ i j, ‖M i j‖ ≤ B) : ‖M.det‖ ≤ (n*B)^n := by
  rw [det_apply']
  apply (norm_sum_le _ _).trans
  have he (σ : Equiv.Perm (Fin n)) : ‖((↑(Equiv.Perm.sign σ) : ℤ):ℚ) * ∏ i, M (σ i) i‖ ≤ B^n := by
    have hs : ‖((↑(Equiv.Perm.sign σ) : ℤ):ℚ)‖=1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e|e <;> simp [e]
    rw [norm_mul,hs,one_mul,norm_prod]
    apply (prod_le_prod₀ (g:=fun _ => B) (fun _ _ => norm_nonneg _) (fun i _ => hm (σ i) i)).trans
    simp
  apply (sum_le_sum (fun i _ => he i)).trans
  simp only [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le_pow n) (by positivity)

def shield (a n : ℕ) (p : PS) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => if i.val < a then (if i=j then 1 else 0) else low (seqOf p) n i j

theorem shield_det {a n : ℕ} (ha : a ≤ n) (p : PS) :
    (shield a n p).det=(coeff 0 p)^(n-a) := by
  have h : (shield a n p).IsLowerTriangular := by
    intro i j hij
    have hh : i.val < j.val := hij
    simp [shield,low,not_le.mpr (show i < j from hh),show i ≠ j by omega]
  rw [det_of_isLowerTriangular _ h]
  simp only [shield,of_apply,low,le_refl,↓reduceIte,Nat.sub_self,seqOf]
  rw [Fin.prod_univ_eq_prod_range (fun i => if i < a then 1 else coeff 0 p),
    ←Nat.add_sub_of_le ha,prod_range_add]
  simp only [show ∀ i : ℕ, ¬a+i < a by omega,↓reduceIte,prod_const,card_range]
  rw [prod_eq_one (fun i hi => ite_eq_left (mem_range.mp hi)),one_mul,Nat.add_sub_cancel_left]

theorem shield_low {a n : ℕ} (p f : PS) (i j : Fin n) (hi : i.val < a) :
    (shield a n p*hank (seqOf f) n) i j=coeff (i.val+j.val) f := by
  simp [Matrix.mul_apply,shield,hi,hank,seqOf]

theorem shield_high {a n : ℕ} (p f : PS) (hp : cutAt (a+1) p)
    (i j : Fin n) (hi : a ≤ i.val) :
    (shield a n p*hank (seqOf f) n) i j=coeff (i.val+j.val) (p*f) := by
  have e : (shield a n p*hank (seqOf f) n) i j =
      feed (seqOf p) (fun k => seqOf f (k+j.val)) i.val := by
    rw [Matrix.mul_apply,←low_apply _ _ n]
    simp only [shield,of_apply,ite_eq_right (not_lt.mpr hi),hank]
  rw [e,show coeff (i.val+j.val) (p*f)=feed (seqOf p) (seqOf f) (i.val+j.val)
    from (feed_eq _ _ _).symm,feed,feed]
  rw [show i.val+j.val+1=j.val+(i.val+1) by omega,sum_range_add _ j.val]
  have h0 : (∑ k ∈ range j.val, seqOf p (j.val+(i.val+1)-1-k)*seqOf f k)=0 := by
    apply sum_eq_zero
    intro k hk
    simp only [mem_range] at hk
    rw [seqOf,hp _ (by omega),zero_mul]
  rw [show j.val+(i.val+1)-1=i.val+j.val by omega] at h0
  rw [h0,zero_add]
  apply sum_congr rfl
  intro k hk
  rw [show i.val+j.val-(j.val+k)=i.val-k by omega,add_comm k]

theorem shield_use {a n : ℕ} (ha : 2*a ≤ n) (p f : PS) (hp : cutAt (a+1) p)
    (B D E : ℝ) (hb : 0 ≤ B) (hd : 0 ≤ D) (he : 1 ≤ E)
    (hE : E^2 ≤ ‖coeff 0 p‖)
    (hl : ∀ i < 2*n, ‖coeff i f‖ ≤ B)
    (hh : ∀ i, a ≤ i → i < 2*n → ‖coeff i (p*f)‖ ≤ B)
    (hd' : 1 ≤ D^n * ‖(hank (seqOf f) n).det‖) : E^n ≤ (D*(n*B))^n := by
  have he0 : 0 ≤ E := by linarith
  have h : E^n ≤ ‖(shield a n p).det‖ := by
    rw [shield_det (by omega),norm_pow]
    calc E^n ≤ E^(2*(n-a)) := pow_le_pow_right₀ he (by omega)
      _ = (E^2)^(n-a) := pow_mul _ _ _
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hE _
  have h' : ‖(shield a n p*hank (seqOf f) n).det‖ ≤ (n*B)^n := by
    apply det_small _ _ hb
    intro i j
    rcases lt_or_ge i.val a with hi|hi
    · rw [shield_low _ _ _ _ hi];exact hl _ (by omega)
    · rw [shield_high _ _ hp _ _ hi];exact hh _ (by omega) (by omega)
  rw [det_mul,norm_mul] at h'
  rw [mul_pow]
  calc E^n ≤ E^n * (D^n * ‖(hank (seqOf f) n).det‖) := le_mul_of_one_le_right (by positivity) hd'
    _ = D^n*(E^n*‖(hank (seqOf f) n).det‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans h') (by positivity)

theorem pow2_sq (n : ℕ) (hn : 4 ≤ n) : (n:ℝ)^2 ≤ 2^n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ (2:ℝ),Nat.cast_succ]
    have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith

def fracInt (f : PS) := ∃ a b : S, coeff 0 b ≠ 0 ∧ toQ b*f=toQ a

theorem determinant_test {K : ℕ} (hK : 0 < K) {c : ℝ} (hc : 1 < c) (hc' : c^(12*K) ≤ 2)
    (f : PS) (ha : fracInt f) (B : ℝ) (hB : 0 ≤ B)
    (hl : ∀ i, ‖coeff i f‖ ≤ B*c^i)
    (r₀ : ℕ) (hyp : ∀ r ≥ r₀, ∃ p : PS, cutAt (K*r+1) p ∧
      ((4:ℝ)^r)^2 ≤ ‖coeff 0 p‖ ∧ ∀ i ≥ K*r, ‖coeff i (p*f)‖ ≤ B*c^(i+K*r)) :
    ∃ p : PS, p≠0 ∧ poly p ∧ poly (p*f) := by
  obtain ⟨u,v,hv,e⟩ := ha
  let D := ‖(↑(coeff 0 v : ℤ):ℚ)‖^2
  have hd : 0 ≤ D := by unfold D;positivity
  obtain ⟨L,hL⟩ := exists_nat_gt (D*4*K*B)
  apply hank_rational f ((4+r₀+L)*(2*K))
  intro n hn
  by_contra hh
  let r := n/(2*K)
  have hr : 4+r₀+L ≤ r := (Nat.le_div_iff_mul_le (by omega : 0 < 2*K)).mpr hn
  have hr' : 2*(K*r) ≤ n := by rw [←mul_assoc];exact Nat.mul_div_le _ _
  have hn' : n ≤ 4*K*r := by
    have h : n < 2*K*(r+1) := Nat.lt_mul_div_succ n (by omega)
    nlinarith
  have hn0 : n ≠ 0 := by nlinarith
  obtain ⟨p,hp,he,hh'⟩ := hyp r (by omega)
  have hD := hank_large e hv n hh
  have hh'' := shield_use hr' p f hp (B*c^(3*n)) D (4^r) (by positivity) hd
    (one_le_pow₀ (by norm_num)) he (fun i hi =>
      (hl i).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hc.le (by omega)) hB))
    (fun i hi hi' => (hh' i hi).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hc.le (by omega)) hB)) hD
  have hf : D*(n*(B*c^(3*n))) < 4^r := by
    have hc3 : c^(3*n) ≤ 2^r := by
      calc
        _ ≤ c^((12*K)*r) := pow_le_pow_right₀ hc.le (by nlinarith)
        _ ≤ _ := by rw [pow_mul];exact pow_le_pow_left₀ (by positivity) hc' _
    have hrB : D*4*K*B < (r:ℝ) := hL.trans_le (by exact_mod_cast show L ≤ r by omega)
    have hnr : (n:ℝ) ≤ 4*K*r := by exact_mod_cast hn'
    calc
      _ = (D*n*B)*c^(3*n) := by ring
      _ ≤ (D*4*K*B*r)*2^r := mul_le_mul (by
        convert mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnr hd) hB using 1
        ring) hc3 (by positivity) (by positivity)
      _ < ((r:ℝ)^2)*2^r := by
        rw [pow_two];gcongr; exact_mod_cast (show 0 < r by omega)
      _ ≤ (2:ℝ)^r*2^r := by gcongr;exact pow2_sq _ (by omega)
      _ = _ := by rw [←mul_pow];norm_num
  exact (not_lt_of_ge hh'') (pow_lt_pow_left₀ hf (by positivity) hn0)

section Powers
variable {F : Type} [CommRing F]
def eul (p : PowerSeries F) := X * derivative p
theorem eul_coeff (p : PowerSeries F) (n : ℕ) :
    coeff n (eul p) = (n:F)*coeff n p := by
  cases n with
  | zero => simp [eul]
  | succ n => rw [eul,coeff_succ_X_mul,coeff_derivative,Nat.cast_succ,mul_comm]
theorem eul_mul (a b : PowerSeries F) :
    eul (a*b)=a*eul b+b*eul a := by
  simp only [eul,Derivation.leibniz,smul_eq_mul]
  ring
theorem eul_power (a b : PowerSeries F) (n : ℕ) :
    eul (a^(n+1)*b) = a^n*(a*eul b)+
      PowerSeries.C (↑(n+1):F)*(eul a*(a^n*b)) := by
  rw [eul_mul]
  simp only [eul,derivative_pow,Nat.add_sub_cancel,Nat.cast_succ,map_add,map_natCast,map_one]
  rw [pow_succ]
  ring
theorem eul_poly {p : PowerSeries F} (h : poly p) : poly (eul p) := by
  obtain ⟨d,h⟩ := h
  exact ⟨d,fun i hi => by rw [eul_coeff,h _ hi,mul_zero]⟩
theorem pcut_mul {a b : PowerSeries F} {k l : ℕ} (ha : cutAt (k+1) a)
    (hb : cutAt (l+1) b) : cutAt (k+l+1) (a*b) := by
  intro m hm
  rw [coeff_mul]
  apply sum_eq_zero
  rintro ⟨i,j⟩ hij
  have he : i+j=m := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  rcases le_or_gt (k+1) i with hi|hi
  · rw [ha i hi,zero_mul]
  · rw [hb j (by omega),mul_zero]
theorem pcut_pow {p : PowerSeries F} {k : ℕ} (h : cutAt (k+1) p) (r : ℕ) :
    cutAt (k*r+1) (p^r) := by
  induction r with
  | zero =>
    intro j hj;rw [pow_zero,coeff_one,ite_eq_right (by omega)]
  | succ r ih =>
    rw [mul_add,mul_one,pow_succ]
    exact pcut_mul ih h
theorem poly_const (a : F) : poly (PowerSeries.C a) := by
  rw [←Polynomial.coe_C];exact poly_of_coe _
end Powers

def differential {ι : Type} [Fintype ι] (v : ι → PS) (Q : PS) (P : ι → ι → PS) :=
  Q ≠ 0 ∧ poly Q ∧ (∀ i j, poly (P i j)) ∧ ∀ i, Q*eul (v i)=∑ j, P i j*v j

def mass (d : ℕ) (p : PS) := ∑ j ∈ range d, ‖coeff j p‖
theorem mass_nn (d : ℕ) (p : PS) : 0 ≤ mass d p :=
  sum_nonneg (fun _ _ => norm_nonneg _)

theorem filter_bound {d m : ℕ} {b f : PS} (hb : cutAt d b)
    (hd : d ≤ m+1) {A D : ℝ} (ha : 0 ≤ A)
    (h : ∀ j < d, A * ‖coeff (m-j) f‖ ≤ D) :
    A*‖coeff m (b*f)‖ ≤ mass d b * D := by
  rw [coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i b * coeff j f)]
  rw [←sum_subset (range_mono hd) (fun i _ hi => by
    rw [hb _ (not_lt.mp (fun h => hi (mem_range.mpr h))),zero_mul])]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) ha).trans
  rw [mul_sum,mass,sum_mul]
  apply sum_le_sum
  intro i hi
  rw [norm_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h _ (mem_range.mp hi)) (norm_nonneg _)

section Differential
variable [Fintype ι] {v : ι → PS} {Q : PS} {P : ι → ι → PS}

theorem diff_power (hs : differential v Q P) (n : ℕ) (i : ι) :
    eul (Q^(n+1)*v i)= (∑ j, P i j*(Q^n*v j))+
      PowerSeries.C (↑(n+1):ℚ)*(eul Q*(Q^n*v i)) := by
  rw [eul_power,hs.2.2.2,mul_sum]
  congr 1
  apply sum_congr rfl
  intro j _
  ring

theorem diff_est (hs : differential v Q P) {d : ℕ} (hc : cutAt d (eul Q))
    (hp : ∀ i j, cutAt d (P i j)) (n m : ℕ) (hd : d ≤ m+1) {A D : ℝ}
    (ha : 0 ≤ A) (h : ∀ i, ∀ j < d, A * ‖coeff (m-j) (Q^n*v i)‖ ≤ D) (i : ι) :
    A*((m:ℝ)*‖coeff m (Q^(n+1)*v i)‖) ≤
    ((∑ j, mass d (P i j))+(n+1)*mass d (eul Q))*D := by
  have e := congrArg (coeff m) (diff_power hs n i)
  rw [eul_coeff,map_add,map_sum,coeff_C_mul] at e
  have hcast (k : ℕ) : ‖(k:ℚ)‖=(k:ℝ) := by rw [←Rat.norm_cast_real];simp
  rw [←hcast m,←norm_mul,e]
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) ha).trans
  rw [mul_add,add_mul,norm_mul,hcast (n+1),Nat.cast_add,Nat.cast_one]
  apply add_le_add
  · apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) ha).trans
    rw [mul_sum,sum_mul]
    exact sum_le_sum fun j _ => filter_bound (hp i j) hd ha (h j)
  · rw [mul_left_comm,mul_assoc]
    exact mul_le_mul_of_nonneg_left (filter_bound hc hd ha (h i)) (by positivity)

theorem high_coeff (hs : differential v Q P) {d L u : ℕ} (hc : cutAt d (eul Q))
    (hp : ∀ i j, cutAt d (P i j)) (hd : d ≤ L) (hl : 0 < L) {c B W : ℝ}
    (hb : 0 ≤ B) (hc' : 1 ≤ c) (hw : 0 ≤ W)
    (hL : ∀ i, W*((∑ j, mass d (P i j))+mass d (eul Q)) ≤ (L:ℝ))
    (h0 : ∀ i m, ‖coeff m (Q^u*v i)‖ ≤ B*c^m)
    (r m : ℕ) (hm : L*(u+r) ≤ m) (i : ι) :
    W^r*‖coeff m (Q^(u+r)*v i)‖ ≤ B*c^m := by
  induction r generalizing m i with
  | zero => rw [pow_zero,one_mul];exact h0 _ _
  | succ r ih =>
    have hm' : L*(u+r)+L ≤ m := by simpa only [←Nat.add_assoc,Nat.mul_succ] using hm
    have hm0 : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hc0 : 0 < c := by linarith
    have ht (l : ι) (j : ℕ) (hj : j < d) :
        W^r*‖coeff (m-j) (Q^(u+r)*v l)‖ ≤ B*c^m :=
      (ih _ (by omega) l).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hc' (by omega)) hb)
    have e := diff_est hs hc hp (u+r) m (by omega) (by positivity : 0 ≤ W^r) ht i
    let z := ∑ j, mass d (P i j)
    have hz : 0 ≤ z := sum_nonneg fun _ _ => mass_nn _ _
    have hmL : (L:ℝ)*((↑(u+r):ℝ)+1) ≤ m := by exact_mod_cast hm
    have he : W*(z+((↑(u+r):ℝ)+1)*mass d (eul Q)) ≤ m := by
      calc
        _ ≤ W*((z+mass d (eul Q))*((↑(u+r):ℝ)+1)) := mul_le_mul_of_nonneg_left (by
          nlinarith [mul_nonneg hz (Nat.cast_nonneg (α:=ℝ) (u+r))]) hw
        _ ≤ _ := by rw [←mul_assoc]; exact le_trans (mul_le_mul_of_nonneg_right (hL i) (by positivity)) hmL
    apply le_of_mul_le_mul_left _ hm0
    rw [pow_succ,←Nat.add_assoc]
    convert le_trans (mul_le_mul_of_nonneg_left e hw)
      (show W*(_*(B*c^m)) ≤ m*(B*c^m) by
        rw [←mul_assoc];exact mul_le_mul_of_nonneg_right he (by positivity)) using 1
    ring

theorem coeff_Shift (Q : PS) (m r : ℕ) (f : PS) :
    coeff m (Q.divXPowOrder^r*f) = coeff (m+Q.order.toNat*r) (Q^r*f) := by
  rw [←coeff_X_pow_mul _ (Q.order.toNat*r) m,←mul_assoc,pow_mul,
    ←mul_pow,X_pow_order_mul_divXPowOrder]

def radGood (f : PS) := ∃ p : PS, p≠0 ∧ poly p ∧ poly (p*f)

theorem differential_rat (hs : differential v Q P)
    (hg : ∀ c : ℝ, 1 < c → ∃ u : ℕ, ∃ B : ℝ, 0 ≤ B ∧
      ∀ i m, ‖coeff m (Q^u*v i)‖ ≤ B*c^m)
    (hi : ∀ i u, fracInt (Q^u*v i)) (i : ι) : radGood (v i) := by
  let a := coeff 0 (divXPowOrder Q)
  have ha : a ≠ 0 := by
    unfold a
    rw [coeff_zero_eq_constantCoeff_apply,constantCoeff_divXPowOrder]
    exact coeff_order hs.1
  let W := ‖(16:ℚ)/a‖
  have hw : 0 ≤ W := norm_nonneg _
  obtain ⟨d₁,h₁⟩ := eul_poly hs.2.1
  obtain ⟨d₂,h₂⟩ := hs.2.1
  choose dk hk using (show ∀ x : ι × ι, ∃ n, cutAt n (P x.1 x.2) from fun x => hs.2.2.1 _ _)
  obtain ⟨d₃,h₃⟩ := (Set.finite_range dk).bddAbove
  let d := d₁+d₂+d₃
  have hd : cutAt d (eul Q) := fun m hm => h₁ _ (by unfold d at *;omega)
  have hp : ∀ i j, cutAt d (P i j) := by
    intro l j m hm
    have he : dk (l,j) ≤ d₃ := h₃ ⟨(l,j),rfl⟩
    exact hk (l,j) _ (by unfold d at *;omega)
  obtain ⟨T,hT⟩ := (Set.finite_range fun i => W*((∑ j, mass d (P i j))+mass d (eul Q))).bddAbove
  obtain ⟨N,hN⟩ := exists_nat_gt T
  let L := d+Q.order.toNat+N+1
  have hL : 0 < L := by unfold L;omega
  have hL' : d ≤ L := by unfold L;omega
  have hg' (l : ι) : W*((∑ j, mass d (P l j))+mass d (eul Q)) ≤ L := by
    exact (le_trans (hT (show W*((∑ j, mass d (P l j))+mass d (eul Q)) ∈ _ from
      ⟨l,rfl⟩)) hN.le).trans (by exact_mod_cast (show N ≤ L by unfold L;omega))
  let K := 2*L
  have hK : 0 < K := by unfold K;omega
  obtain ⟨c,hc0,hc1,hc2⟩ := exists_pow_btwn (show 12*K ≠ 0 by omega)
    (show (1:ℝ)<2 by norm_num) (by norm_num)
  have hc : 1 < c := by
    by_contra! ht
    exact not_le.mpr hc1 (pow_le_one₀ hc0.le ht)
  obtain ⟨u,B,hB,hv⟩ := hg c hc
  have he : ∀ r ≥ u, ∃ p : PS, cutAt (K*r+1) p ∧
      ((4:ℝ)^r)^2 ≤ ‖coeff 0 p‖ ∧ ∀ m ≥ K*r, ‖coeff m (p*(Q^u*v i))‖ ≤ B*c^(m+K*r) := by
    intro r hr
    let p := PowerSeries.C ((16:ℚ)/a)^r * Q.divXPowOrder^r
    refine ⟨p,?_,?_,?_⟩
    · have hp' : cutAt (K+1) Q.divXPowOrder := by
        intro j hj
        rw [coeff_divXPowOrder,h₂ _ (by unfold K L d at *;omega)]
      intro j hj
      unfold p
      rw [←map_pow,coeff_C_mul,pcut_pow hp' _ _ hj,mul_zero]
    · rw [coeff_zero_eq_constantCoeff_apply]
      have e : constantCoeff p=(16:ℚ)^r := by
        unfold p
        rw [map_mul,map_pow,map_pow,constantCoeff_C,←mul_pow,←coeff_zero_eq_constantCoeff_apply,
          show coeff 0 Q.divXPowOrder=a from rfl,div_mul_cancel₀ _ ha]
      rw [e,norm_pow,pow_right_comm]
      norm_num [←Rat.norm_cast_real]
    · intro m hm
      have hm' : L*(u+r) ≤ m+Q.order.toNat*r := by unfold K at hm;nlinarith
      have ht := high_coeff hs hd hp hL' hL hB hc.le hw hg' hv r _ hm' i
      have he : Q^(u+r)*v i=Q^r*(Q^u*v i) := by rw [add_comm,pow_add,mul_assoc]
      rw [he,←coeff_Shift] at ht
      unfold p
      rw [←map_pow,mul_assoc,coeff_C_mul,norm_mul,norm_pow]
      exact le_trans ht (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hc.le
        (Nat.add_le_add_left (Nat.mul_le_mul_right r (by unfold K L;omega)) _)) hB)
  obtain ⟨p,hp,hpp,hpt⟩ := determinant_test hK hc hc2.le _ (hi i u) B hB (hv i) u he
  exact ⟨p*Q^u,mul_ne_zero hp (pow_ne_zero _ hs.1),hpp.mul (hs.2.1.pow u),
    by rw [mul_assoc];exact hpt⟩
end Differential

section Convergence
open Filter Topology FormalMultilinearSeries
variable {s t : ℝ} {f g : CS}

def term (f : CS) (z : ℂ) (n : ℕ) := z^n * coeff n f
def value (f : CS) (z : ℂ) := ∑' n, term f z n
def regular (s : ℝ) (f : CS) := ∀ z : ℂ, ‖z‖ < s → Summable (term f z)
theorem regular.mono (h : regular s f) (le : t ≤ s) : regular t f :=
  fun z hz => h z (hz.trans_le le)
theorem reg_poly (s : ℝ) (h : poly f) : regular s f := by
  obtain ⟨d,h⟩ := h
  intro z _
  apply summable_of_ne_finset_zero (s:=range d)
  intro i hi
  rw [term,h i (not_lt.mp (by simpa using hi)),mul_zero]
theorem regular.sub (a : regular s f) (b : regular s g) : regular s (f-g) := by
  intro z hz
  change Summable (fun n => term (f-g) z n)
  simpa only [term,map_sub,mul_sub] using (a z hz).sub (b z hz)
theorem regular.add (a : regular s f) (b : regular s g) : regular s (f+g) := by
  intro z hz
  change Summable (fun n => term (f+g) z n)
  simpa only [term,map_add,mul_add] using (a z hz).add (b z hz)
theorem term_mul (f g : CS) (z : ℂ) (n : ℕ) : term (f*g) z n =
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, term f z p.1 * term g z p.2 := by
  rw [term,coeff_mul,mul_sum]
  apply sum_congr rfl
  intro p hp
  have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [term,term,←he,pow_add]
  ring
theorem regular.mul (a : regular s f) (b : regular s g) : regular s (f*g) := by
  intro z hz
  change Summable (fun n => term (f*g) z n)
  simp_rw [term_mul]
  exact summable_sum_mul_antidiagonal_of_summable_norm' (a z hz).norm (a z hz)
    (b z hz).norm (b z hz)
theorem regular.val_mul (a : regular s f) (b : regular s g) {z : ℂ} (hz : ‖z‖ < s) :
    value (f*g) z = value f z * value g z := by
  simp only [value,term_mul]
  exact (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (a z hz).norm (b z hz).norm).symm
theorem regular.pow (a : regular s f) (n : ℕ) : regular s (f^n) := by
  induction n with
  | zero => rw [pow_zero];exact reg_poly _ poly_one
  | succ n ih => rw [pow_succ];exact ih.mul a
theorem reg_fsum {w : ι → CS} (l : Finset ι) (h : ∀ i ∈ l, regular s (w i)) :
    regular s (∑ i ∈ l, w i) := by
  induction l using Finset.induction_on with
  | empty => rw [sum_empty];exact reg_poly _ (by simpa using (poly_one (A:=ℂ)).sub poly_one)
  | insert i l hi ih =>
    rw [sum_insert hi]
    exact (h _ (mem_insert_self _ _)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem val_zero (f : CS) : value f 0=coeff 0 f := by
  rw [value,tsum_eq_single 0]
  · simp [term]
  intro b hb
  simp [term,zero_pow hb]

def ml (f : CS) := FormalMultilinearSeries.ofScalars ℂ (seqOf f)
theorem ml_val (f : CS) : (ml f).sum=value f := by
  funext z
  simp only [FormalMultilinearSeries.sum,ml,apply_eq_pow_smul_coeff,coeff_ofScalars,
    smul_eq_mul,seqOf,value,term]
theorem regular.analytic (h : regular s f) {z : ℂ} (hz : ‖z‖ < s) : AnalyticAt ℂ (value f) z := by
  obtain ⟨r,hr,hr'⟩ := exists_between hz
  have hr0 : 0 < r := lt_of_le_of_lt (norm_nonneg _) hr
  let u : NNReal := ⟨r,hr0.le⟩
  have ht := (h (r:ℂ) (by simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr0])).norm.tendsto_atTop_zero
  have he : ↑u ≤ (ml f).radius := by
    apply le_radius_of_tendsto _ (l:=0)
    simpa only [ml,norm_apply_eq_norm_coef,coeff_ofScalars,seqOf,u,term,norm_mul,norm_pow,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr0,mul_comm] using! ht
  rw [←ml_val]
  apply FormalMultilinearSeries.analyticOnNhd
  rw [Metric.mem_eball]
  exact lt_of_lt_of_le (by rw [edist_lt_coe,nndist_zero_right];exact hr) he

theorem val_poly (p : Polynomial ℂ) (z : ℂ) : value (p:CS) z = p.eval z := by
  rw [value,tsum_eq_sum (s:=range (p.natDegree+1)),Polynomial.eval_eq_sum_range]
  · simp only [term,Polynomial.coeff_coe,mul_comm]
  · intro i hi
    have h : p.natDegree < i := by simp [mem_range] at hi;omega
    rw [term,Polynomial.coeff_coe,Polynomial.coeff_eq_zero_of_natDegree_lt h,mul_zero]

theorem germ_series (h : regular s f) (hs : 0 < s) :
    HasFPowerSeriesAt (value f) (ml f) 0 := by
  rw [hasFPowerSeriesAt_iff']
  filter_upwards [Metric.ball_mem_nhds (0:ℂ) hs] with z hz
  simp only [sub_zero,ml,coeff_ofScalars,seqOf,smul_eq_mul]
  exact (h z (by simpa [Metric.mem_ball] using hz)).hasSum

theorem germ_unique (h : regular s f) (h' : regular s g) (hs : 0 < s)
    (e : ∀ᶠ z in 𝓝 (0:ℂ), value f z=value g z) : f=g := by
  have hi := (germ_series h hs).eq_formalMultilinearSeries_of_eventually
    (germ_series h' hs) e
  ext m
  simpa [ml,seqOf] using congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p.coeff m) hi

theorem mer_clear {F : ℂ → ℂ} {K : Set ℂ} (h : MeromorphicOn F K)
    (hk : IsCompact K) : ∃ p : Polynomial ℂ, p ≠ 0 ∧
      AnalyticOnNhd ℂ (fun z => p.eval z * F z) K := by
  have he (x : ℂ) : ∃ n : ℕ, x ∈ K → AnalyticAt ℂ (fun z => (z-x)^n * F z) x := by
    by_cases hx : x ∈ K
    · obtain ⟨n,hn⟩ := h x hx
      exact ⟨n,fun _ => hn⟩
    exact ⟨0,fun h' => False.elim (hx h')⟩
  choose n hn using he
  let U := fun x => {z | AnalyticAt ℂ (fun y => (y-x)^(n x) * F y) z}
  obtain ⟨l,_,hl⟩ := hk.elim_nhds_subcover U (fun x hx => (hn x hx).eventually_analyticAt)
  let factor (x : ℂ) := (Polynomial.X - Polynomial.C x)^(n x)
  refine ⟨∏ x ∈ l, factor x,prod_ne_zero_iff.mpr (fun x _ =>
    pow_ne_zero _ (Polynomial.X_sub_C_ne_zero x)),?_⟩
  intro z hz
  obtain ⟨x,hx,hx'⟩ := Set.mem_iUnion₂.mp (hl hz)
  let p := ∏ y ∈ l.erase x, factor y
  have hp : AnalyticAt ℂ (fun y => p.eval y) z := by
    have h : regular (‖z‖+1) (p:CS) := reg_poly _ (poly_of_coe _)
    simpa only [funext (val_poly p)] using h.analytic (show ‖z‖ < ‖z‖+1 by linarith)
  have hx'' : AnalyticAt ℂ (fun y => (y-x)^(n x) * F y) z := hx'
  convert! hp.mul hx'' using 1
  funext y
  rw [←prod_erase_mul _ _ hx,Polynomial.eval_mul]
  simp only [p,factor,Polynomial.eval_pow,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,
    Pi.mul_apply,mul_assoc]

theorem analytic_series {G : ℂ → ℂ} (ht : 0 < t)
    (h : AnalyticOnNhd ℂ G (Metric.closedBall 0 t)) :
    ∃ b : CS, regular t b ∧ ∀ z : ℂ, ‖z‖ < t → value b z=G z := by
  let r : NNReal := ⟨t,ht.le⟩
  have he := DifferentiableOn.hasFPowerSeriesOnBall (R:=r)
    h.differentiableOn (show 0 < r from ht)
  let p := cauchyPowerSeries G 0 r
  have hv (z : ℂ) (hz : ‖z‖ < t) :
      HasSum (term (PowerSeries.mk p.coeff) z) (G z) := by
    have hh := he.hasSum (y:=z) (by rw [Metric.mem_eball,edist_lt_coe,nndist_zero_right];exact hz)
    change HasSum (fun n => term _ _ n) _
    simpa only [p,term,coeff_mk,apply_eq_pow_smul_coeff,smul_eq_mul,zero_add] using! hh
  exact ⟨_,fun z hz => (hv z hz).summable,fun z hz => (hv z hz).tsum_eq⟩

theorem regular.factor (h : regular s f) (hf : coeff 0 f ≠ 0) (ht : 0 < t) (hts : t < s) :
    ∃ p : Polynomial ℂ, p ≠ 0 ∧ ∃ b : CS, regular t b ∧ (p:CS)=f*b := by
  have hm : MeromorphicOn (value f)⁻¹ (Metric.closedBall (0:ℂ) t) := by
    intro z hz
    simp only [Metric.mem_closedBall,dist_zero_right] at hz
    exact (h.analytic (hz.trans_lt hts)).meromorphicAt.inv
  obtain ⟨p,hp,ha⟩ := mer_clear hm (isCompact_closedBall _ _)
  obtain ⟨b,hb,hb'⟩ := analytic_series ht ha
  refine ⟨p,hp,b,hb,germ_unique (reg_poly _ (poly_of_coe _)) ((h.mono hts.le).mul hb) ht ?_⟩
  have hc := (h.analytic (z:=0) (by rw [norm_zero];linarith)).continuousAt
  filter_upwards [Metric.ball_mem_nhds (0:ℂ) ht,hc.eventually_ne (show value f 0≠0 by
    rwa [val_zero])] with z hz he
  simp only [Metric.mem_ball,dist_zero_right] at hz
  rw [val_poly,(h.mono hts.le).val_mul hb hz,hb' _ hz,Pi.inv_apply]
  field_simp

theorem regular.unshift (n : ℕ) (h : regular s (X^n*f)) : regular s f := by
  intro z hz
  by_cases he : z=0
  · subst z
    apply summable_of_ne_finset_zero (s:={0})
    intro b hb
    rw [term,zero_pow (by simpa using hb),zero_mul]
  have hs := ((summable_nat_add_iff n).mpr (h z hz)).mul_left (z^n)⁻¹
  apply hs.congr
  intro i
  simp only [term,coeff_X_pow_mul,pow_add]
  field_simp

theorem regular.norm_bound (h : regular s f) {r : ℝ} (hr : 0 < r) (hrs : r < s) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n, r^n*‖coeff n f‖ ≤ M := by
  have hh := (h (r:ℂ) (by simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr])).norm
  refine ⟨∑' n, ‖term f (r:ℂ) n‖,tsum_nonneg (fun _ => norm_nonneg _),fun n => ?_⟩
  simpa only [term,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr] using
    hh.le_tsum n (fun _ _ => norm_nonneg _)

theorem regular.euler (h : regular s f) : regular s (eul f) := by
  intro z hz
  obtain ⟨r,hr,hr'⟩ := exists_between hz
  have hr0 : 0 < r := lt_of_le_of_lt (norm_nonneg _) hr
  obtain ⟨M,_,hm⟩ := h.norm_bound hr0 hr'
  have hs := summable_pow_mul_geometric_of_norm_lt_one 1 (r:=‖z‖/r)
    (by rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),div_lt_one hr0];exact hr)
  apply Summable.of_norm_bounded (hs.mul_right M)
  intro i
  rw [term,norm_mul,norm_pow,eul_coeff,norm_mul,Complex.norm_natCast,pow_one]
  calc
    _ = (i:ℝ)*(‖z‖/r)^i*(r^i*‖coeff i f‖) := by rw [div_pow];field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (hm i) (by positivity)
theorem regular.deriv (h : regular s f) : regular s (derivative f) :=
  regular.unshift 1 (by rw [pow_one];exact h.euler)

theorem regular.polynomialize (h : regular s f) (hf : f≠0) (ht : 0 < t) (hts : t<s)
    (he : regular s (f*g)) : ∃ p : Polynomial ℂ, p≠0 ∧ regular t ((p:CS)*g) := by
  let b := divXPowOrder f
  have hb : regular s b := regular.unshift f.order.toNat (by
    unfold b;rw [X_pow_order_mul_divXPowOrder];exact h)
  have hg : regular s (b*g) := regular.unshift f.order.toNat (by
    unfold b;rw [←mul_assoc,X_pow_order_mul_divXPowOrder];exact he)
  obtain ⟨p,hp,x,hx,e⟩ := hb.factor (by
    unfold b;rw [coeff_zero_eq_constantCoeff_apply,Ne,constantCoeff_divXPowOrder_eq_zero_iff]
    exact hf) ht hts
  exact ⟨p,hp,by rw [e,mul_comm b,mul_assoc];exact hx.mul (hg.mono hts.le)⟩

def localQ (s : ℝ) (f : CS) := ∃ b : CS, b≠0 ∧ regular s b ∧ regular s (b*f)
def localF (f : CS) := ∀ s : ℝ, 0 < s → s < 1 → localQ s f
def castC : PS →+* CS := PowerSeries.map (Rat.castHom ℂ)
theorem castC_poly {a : PS} (h : poly a) : poly (castC a) := by
  obtain ⟨n,h⟩ := h
  exact ⟨n,fun i hi => by rw [castC,coeff_map,h _ hi,map_zero]⟩
theorem castC_eul (a : PS) : castC (eul a)=eul (castC a) := by
  ext i
  rw [eul_coeff,castC,coeff_map,coeff_map,eul_coeff,map_mul,map_natCast]
theorem castC_norm (a : PS) (n : ℕ) : ‖coeff n (castC a)‖=‖coeff n a‖ := by
  rw [castC,coeff_map,Rat.coe_castHom,Complex.norm_ratCast,←Rat.norm_cast_real,Real.norm_eq_abs]

variable [Fintype ι] {v : ι → PS} {Q : PS} {P : ι → ι → PS}

theorem common_poly (hm : ∀ i, localF (castC (v i))) (ht : 0 < t) (ht' : t < 1) :
    ∃ p : Polynomial ℂ, p≠0 ∧ ∀ i, regular t ((p:CS)*castC (v i)) := by
  obtain ⟨s,hs,hs'⟩ := exists_between ht'
  have he (i : ι) : ∃ p : Polynomial ℂ, p≠0 ∧ regular t ((p:CS)*castC (v i)) := by
    obtain ⟨b,hb,hk,hv⟩ := hm i s (ht.trans hs) hs'
    exact hk.polynomialize hb ht hs hv
  choose p hp h using he
  refine ⟨∏ i, p i,prod_ne_zero_iff.mpr (fun i _ => hp i),fun i => ?_⟩
  rw [←prod_erase_mul _ _ (mem_univ i),Polynomial.coe_mul,mul_assoc]
  exact (reg_poly _ (poly_of_coe _)).mul (h i)

theorem lower_poly (h : differential v Q P) (p : Polynomial ℂ)
    (u : ℕ) (he : ∀ i, regular t ((p:CS)*castC Q^u*castC (v i))) (i : ι) :
    regular t ((Polynomial.derivative p:CS)*castC Q^(u+1)*castC (v i)) := by
  let M := castC Q
  have hm := reg_poly t (castC_poly h.2.1)
  have hj := congrArg castC (h.2.2.2 i)
  simp only [map_mul,map_sum,castC_eul] at hj
  have hf : regular t (∑ j, castC (P i j)*((p:CS)*M^u*castC (v j))) :=
    reg_fsum _ (fun j _ => (reg_poly _ (castC_poly (h.2.2.1 i j))).mul (he j))
  have hg : regular t (PowerSeries.C (u:ℂ) * eul M * ((p:CS)*M^u*castC (v i))) :=
    ((reg_poly _ (poly_const _)).mul hm.euler).mul (he i)
  apply regular.unshift 1
  have hsum : ∑ j, castC (P i j)*((p:CS)*M^u*castC (v j)) =
      (p:CS)*M^u*(M*eul (castC (v i))) := by
    unfold M
    rw [hj,mul_sum]
    exact sum_congr rfl (fun j _ => by ring)
  rw [hsum] at hf
  have hd := ((hm.mul (he i).euler).sub hf).sub hg
  convert hd using 1
  rw [eul_mul,eul_mul,←derivative_coe]
  unfold M eul
  rw [derivative_pow,map_natCast]
  cases u with
  | zero => simp;ring
  | succ u => rw [Nat.add_sub_cancel];ring

theorem remove_poly (h : differential v Q P) (p : Polynomial ℂ) (hp : p ≠ 0)
    (u : ℕ) (he : ∀ i, regular t ((p:CS)*castC Q^u*castC (v i))) :
    ∃ k : ℕ, ∀ i, regular t (castC Q^k*castC (v i)) := by
  by_cases hd : Polynomial.derivative p=0
  · have hp' := Polynomial.eq_C_of_derivative_eq_zero hd
    have hn : p.coeff 0 ≠ 0 := by intro e;rw [e,map_zero] at hp';contradiction
    refine ⟨u,fun i => ?_⟩
    have hi := (reg_poly t (poly_const (p.coeff 0)⁻¹)).mul (he i)
    rw [←mul_assoc,←mul_assoc,congrArg (fun q : Polynomial ℂ => (q:CS)) hp',
      Polynomial.coe_C,←map_mul,inv_mul_cancel₀ hn,map_one,one_mul] at hi
    exact hi
  exact remove_poly h _ hd (u+1) (lower_poly h p u he)
termination_by p.natDegree
decreasing_by exact Polynomial.natDegree_derivative_lt (fun e => hd (Polynomial.derivative_eq_zero.mpr e))

theorem mer_rat (h : differential v Q P)
    (hm : ∀ i, localF (castC (v i))) (hi : ∀ i u, fracInt (Q^u*v i)) (i : ι) :
    radGood (v i) := by
  apply differential_rat h _ hi
  intro c hc
  have hc0 : 0 < c := by linarith
  obtain ⟨s,hs,hs'⟩ := exists_between (inv_lt_one_of_one_lt₀ hc)
  have hs0 := (inv_pos.mpr hc0).trans hs
  obtain ⟨p,hp,hv⟩ := common_poly hm hs0 hs'
  obtain ⟨u,hu⟩ := remove_poly h p hp 0 (t:=s) (by simpa using hv)
  choose B hb hb' using fun j => (hu j).norm_bound (inv_pos.mpr hc0) hs
  obtain ⟨M,hM⟩ := (Set.finite_range B).bddAbove
  refine ⟨u,max M 0,le_max_right _ _,fun j n => ?_⟩
  have hn := hb' j n
  rw [←map_pow,←map_mul,castC_norm,inv_pow,inv_mul_le_iff₀ (by positivity)] at hn
  rw [mul_comm (max M 0)]
  exact le_trans hn (mul_le_mul_of_nonneg_left ((hM ⟨j,rfl⟩).trans (le_max_left _ _))
    (by positivity))
end Convergence

theorem Q_inj : Function.Injective toQ :=
  PowerSeries.map_injective (Int.castRingHom ℚ) (fun _ _ h => Int.cast_injective (α:=ℚ) h)
theorem C_inj : Function.Injective castC :=
  PowerSeries.map_injective (Rat.castHom ℂ) (fun _ _ h => Rat.cast_injective h)
theorem Q_ne {b : S} (hb : b ≠ 0) : toQ b≠0 :=
  fun e => hb (Q_inj (e.trans (map_zero _).symm))
theorem Q_eul (a : S) : toQ (eul a)=eul (toQ a) := by
  ext i
  rw [eul_coeff,toQ,coeff_map,coeff_map,eul_coeff,map_mul,map_natCast]
theorem Q_X : toQ X=X := PowerSeries.map_X _
theorem Q_poly {a : S} (ha : poly a) : poly (toQ a) := by
  obtain ⟨d,h⟩ := ha
  exact ⟨d,fun j hj => by rw [toQ,coeff_map,h _ hj,map_zero]⟩
theorem poly_of_Q {a : S} (ha : poly (toQ a)) : poly a := by
  obtain ⟨d,h⟩ := ha
  refine ⟨d,fun j hj => ?_⟩
  have e := h _ hj
  rw [toQ,coeff_map,Int.coe_castRingHom,Int.cast_eq_zero] at e
  exact e

theorem fracOfPair {a b : S} {f : PS} (hb : b≠0) (he : toQ b*f=toQ a) :
    fracInt f := by
  let n := b.order.toNat
  have hp : X^n ∣ a := by
    have hh : X^n ∣ toQ a := by
      rw [←he,←X_pow_order_mul_divXPowOrder (f:=b),map_mul,map_pow,Q_X]
      exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    rw [X_pow_dvd_iff] at hh ⊢
    intro i hi
    have h := hh i hi
    rw [toQ,coeff_map,Int.coe_castRingHom,Int.cast_eq_zero] at h
    exact h
  obtain ⟨u,rfl⟩ := hp
  refine ⟨u,b.divXPowOrder,?_,?_⟩
  · rw [coeff_zero_eq_constantCoeff_apply,Ne,constantCoeff_divXPowOrder_eq_zero_iff];exact hb
  apply mul_left_cancel₀ (pow_ne_zero n (X_ne_zero (R:=ℚ)))
  rw [←Q_X,←map_pow,←mul_assoc,←map_mul,←map_mul,X_pow_order_mul_divXPowOrder]
  exact he

def slow (s : ℝ) (a : S) := regular s (castC (toQ a))
def nice (s : ℝ) (f : PS) :=
  ∃ a b : S, b≠0 ∧ slow s b ∧ slow s a ∧ toQ b*f=toQ a
def good (f : PS) := ∀ s : ℝ, 0 < s → s < 1 → nice s f

variable {s : ℝ} {a b : S} {f g : PS}
theorem slow.mul (ha : slow s a) (hb : slow s b) : slow s (a*b) := by
  unfold slow
  rw [map_mul,map_mul]
  exact regular.mul ha hb
theorem slow.sub (ha : slow s a) (hb : slow s b) : slow s (a-b) := by
  unfold slow
  rw [map_sub,map_sub]
  exact regular.sub ha hb
theorem slow.add (ha : slow s a) (hb : slow s b) : slow s (a+b) := by
  unfold slow
  rw [map_add,map_add]
  exact regular.add ha hb
theorem slow.euler (ha : slow s a) : slow s (eul a) := by
  unfold slow
  rw [Q_eul,castC_eul]
  exact regular.euler ha
theorem poly_slow (ha : poly a) : slow s a := reg_poly s (castC_poly (Q_poly ha))

theorem goodQ (h : ∀ t : ℝ, 0 < t → t < 1 → slow t a) : good (toQ a) := by
  intro t ht ht'
  exact ⟨a,1,one_ne_zero,poly_slow poly_one,h t ht ht',by rw [map_one,one_mul]⟩

theorem good.frac (h : good f) : fracInt f := by
  obtain ⟨a,b,hb,_,_,e⟩ := h (1/2) (by norm_num) (by norm_num)
  exact fracOfPair hb e
theorem good.local (h : good f) : localF (castC f) := by
  intro t ht ht'
  obtain ⟨a,b,hb,hb',ha,e⟩ := h t ht ht'
  refine ⟨castC (toQ b),fun he => Q_ne hb (C_inj (he.trans (map_zero _).symm)),hb',?_⟩
  rw [←map_mul,e];exact ha

theorem nice.add (h : nice s f) (k : nice s g) : nice s (f+g) := by
  obtain ⟨a,b,hb,hb',ha,e⟩ := h
  obtain ⟨x,y,hy,hy',hx,e'⟩ := k
  refine ⟨a*y+b*x,b*y,mul_ne_zero hb hy,hb'.mul hy',(ha.mul hy').add (hb'.mul hx),?_⟩
  simp only [map_mul,map_add];linear_combination toQ y*e+toQ b*e'

theorem nice.sub (h : nice s f) (k : nice s g) : nice s (f-g) := by
  obtain ⟨a,b,hb,hb',ha,e⟩ := h
  obtain ⟨x,y,hy,hy',hx,e'⟩ := k
  refine ⟨a*y-b*x,b*y,mul_ne_zero hb hy,hb'.mul hy',(ha.mul hy').sub (hb'.mul hx),?_⟩
  simp only [map_mul,map_sub];linear_combination toQ y*e-toQ b*e'
theorem nice.mul (h : nice s f) (k : nice s g) : nice s (f*g) := by
  obtain ⟨a,b,hb,hb',ha,e⟩ := h
  obtain ⟨x,y,hy,hy',hx,e'⟩ := k
  refine ⟨a*x,b*y,mul_ne_zero hb hy,hb'.mul hy',ha.mul hx,?_⟩
  rw [map_mul,map_mul,←e,←e'];ring
theorem nice.cancel (h : nice s f) (k : nice s (f*g)) (hf : f≠0) : nice s g := by
  obtain ⟨a,b,hb,hb',ha,e⟩ := h
  obtain ⟨x,y,hy,hy',hx,e'⟩ := k
  have hn : a ≠ 0 := fun h => mul_ne_zero (Q_ne hb) hf (by rw [e,h,map_zero])
  refine ⟨b*x,a*y,mul_ne_zero hn hy,ha.mul hy',hb'.mul hx,?_⟩
  rw [map_mul,map_mul,←e,←e'];ring
theorem nice.euler (h : nice s f) : nice s (eul f) := by
  obtain ⟨a,b,hb,hb',ha,e⟩ := h
  refine ⟨b*eul a-a*eul b,b*b,mul_ne_zero hb hb,hb'.mul hb',
    (hb'.mul ha.euler).sub (ha.mul hb'.euler),?_⟩
  simp only [map_sub,map_mul,Q_eul,←e,eul_mul];ring
theorem good.add (h : good f) (k : good g) : good (f+g) :=
  fun _t ht ht' => (h _ ht ht').add (k _ ht ht')
theorem good.sub (h : good f) (k : good g) : good (f-g) :=
  fun _t ht ht' => (h _ ht ht').sub (k _ ht ht')
theorem good.mul (h : good f) (k : good g) : good (f*g) :=
  fun _t ht ht' => (h _ ht ht').mul (k _ ht ht')
theorem good.cancel (h : good f) (k : good (f*g)) (hf : f≠0) : good g :=
  fun _t ht ht' => (h _ ht ht').cancel (k _ ht ht') hf
theorem good.euler (h : good f) : good (eul f) :=
  fun _t ht ht' => (h _ ht ht').euler
theorem good_one : good 1 := by rw [←map_one toQ];exact goodQ (fun _ _ _ => poly_slow poly_one)
theorem good_zero : good 0 := by simpa using good_one.sub good_one
theorem good.pow (h : good f) (n : ℕ) : good (f^n) := by
  induction n with
  | zero => rw [pow_zero];exact good_one
  | succ n ih => rw [pow_succ];exact ih.mul h
theorem goodSum {w : ι → PS} (l : Finset ι) (h : ∀ i ∈ l, good (w i)) :
    good (∑ i ∈ l, w i) := by
  induction l using Finset.induction_on with
  | empty => rw [sum_empty];exact good_zero
  | insert i l hi ih =>
    rw [sum_insert hi]
    exact (h _ (mem_insert_self _ _)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem clearQ (h : poly f) : ∃ b a : S, b ≠ 0 ∧ poly b ∧ poly a ∧ toQ b*f=toQ a := by
  obtain ⟨p,rfl⟩ := h.coe
  clear h
  induction p using Polynomial.induction_on with
  | C r =>
    refine ⟨PowerSeries.C (r.den:ℤ),PowerSeries.C r.num,?_,poly_const _,poly_const _,?_⟩
    · exact fun he => r.den_ne_zero (by
        have hh := congrArg constantCoeff he
        rw [constantCoeff_C, map_zero] at hh
        exact_mod_cast hh)
    rw [Polynomial.coe_C,toQ,PowerSeries.map_C,PowerSeries.map_C,
      Int.coe_castRingHom]
    dsimp only
    rw [Int.cast_natCast,
      ←map_mul,mul_comm (↑r.den:ℚ),Rat.mul_den_eq_num]
  | add p q hp hq =>
    obtain ⟨b,a,hb,hb',ha,e⟩ := hp
    obtain ⟨y,x,hy,hy',hx,e'⟩ := hq
    refine ⟨b*y,a*y+b*x,mul_ne_zero hb hy,hb'.mul hy',(ha.mul hy').add (hb'.mul hx),?_⟩
    simp only [map_add,map_mul,Polynomial.coe_add]
    linear_combination toQ y*e+toQ b*e'
  | monomial n r ih =>
    obtain ⟨b,a,hb,hb',ha,e⟩ := ih
    refine ⟨b,a*X,hb,hb',ha.mul poly_X,?_⟩
    rw [pow_succ,←mul_assoc,Polynomial.coe_mul,Polynomial.coe_X,←mul_assoc,e,map_mul,Q_X]
theorem good_poly (h : poly f) : good f := by
  obtain ⟨b,a,hb,hb',ha,e⟩ := clearQ h
  exact fun t ht ht' => ⟨a,b,hb,poly_slow hb',poly_slow ha,e⟩
theorem no_quad_Q {p q r : PS} (hp : poly p) (hq : poly q) (hr : poly r)
    (h : p+q*toQ Hser+r*toQ Hser^2=0) : p=0 ∧ q=0 ∧ r=0 := by
  obtain ⟨x,l,hx,hx',hl,e⟩ := clearQ hp
  obtain ⟨y,m,hy,hy',hm,e'⟩ := clearQ hq
  obtain ⟨z,n,hz,hz',hn,e''⟩ := clearQ hr
  have hh : l*y*z+(x*m*z)*Hser+(x*y*n)*Hser^2=0 := by
    apply Q_inj
    simp only [map_add,map_mul,map_pow,map_zero,←e,←e',←e'']
    linear_combination toQ x*toQ y*toQ z*h
  obtain ⟨hf,hg,hk⟩ := no_quadratic ((hl.mul hy').mul hz') ((hx'.mul hm).mul hz')
    ((hx'.mul hy').mul hn) hh
  have el := (mul_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right hz)).resolve_right hy
  have em := (mul_eq_zero.mp ((mul_eq_zero.mp hg).resolve_right hz)).resolve_left hx
  have en := (mul_eq_zero.mp hk).resolve_left (mul_ne_zero hx hy)
  rw [el,map_zero] at e;rw [em,map_zero] at e';rw [en,map_zero] at e''
  exact ⟨(mul_eq_zero.mp e).resolve_left (Q_ne hx),(mul_eq_zero.mp e').resolve_left (Q_ne hy),
    (mul_eq_zero.mp e'').resolve_left (Q_ne hz)⟩
theorem isRat [Fintype ι] {v : ι → PS} {Q : PS} {P : ι → ι → PS} (h : differential v Q P)
    (hv : ∀ i, good (v i)) (i : ι) : radGood (v i) :=
  mer_rat h (fun j => (hv j).local) (fun j n => (((good_poly h.2.1).pow n).mul (hv j)).frac) i

theorem nice.mono {t : ℝ} (h : nice s f) (ht : t ≤ s) : nice t f := by
  obtain ⟨u,v,hv,hv',hu,e⟩ := h
  exact ⟨u,v,hv,regular.mono hv' ht,regular.mono hu ht,e⟩
theorem nice.unique {x y z : PS} (h : ¬nice s z) (hx : nice s x) (hy : nice s y)
    (he : x+y*z=0) : x=0 ∧ y=0 := by
  by_cases h' : y=0
  · exact ⟨by simpa [h'] using he,h'⟩
  apply False.elim
  apply h
  apply hy.cancel _ h'
  rw [show y*z=x-x-x by linear_combination he]
  exact (hx.sub hx).sub hx

def along (d f : PS) :=
  ∃ c x y : PS, c ≠ 0 ∧ good c ∧ good x ∧ good y ∧ c*f=x+y*d
def locAlong (s : ℝ) (d f : PS) :=
  ∃ c x y : PS, c ≠ 0 ∧ nice s c ∧ nice s x ∧ nice s y ∧ c*f=x+y*d
def locSpan (s : ℝ) (d x : PS) := ∃ a b : PS, nice s a ∧ nice s b ∧ x=a+b*d

variable {d : PS}

theorem locAlong.form (hd : nice s (d^2)) {p : PS} (ne : p≠0)
    (h : locSpan s d p) (k : locSpan s d (p*f)) : locAlong s d f := by
  obtain ⟨u,v,hu,hv,rfl⟩ := h
  obtain ⟨x,y,hx,hy,he⟩ := k
  by_cases h' : u-v*d=0
  · have hv' : v≠0 := by intro e;apply ne;simp [sub_eq_zero.mp h',e]
    have hD := hv.cancel (g:=d) (by rw [←sub_eq_zero.mp h'];exact hu) hv'
    exact ⟨_,x+y*d,u-u,ne,hu.add (hv.mul hD),hx.add (hy.mul hD),hu.sub hu,by simpa using he⟩
  refine ⟨u*u-v*v*d^2,u*x-v*y*d^2,u*y-v*x,?_,(hu.mul hu).sub ((hv.mul hv).mul hd),
    (hu.mul hx).sub ((hv.mul hy).mul hd),(hu.mul hy).sub (hv.mul hx),?_⟩
  · rw [show u*u-v*v*d^2=(u-v*d)*(u+v*d) by ring]
    exact mul_ne_zero h' ne
  · linear_combination (u-v*d)*he

theorem to_along (h : ∀ t : ℝ, 0 < t → t < 1 → locAlong t d f) : along d f := by
  by_cases hd : good d
  · refine ⟨1,f,0,one_ne_zero,good_one,?_,good_zero,by ring⟩
    intro t ht ht'
    obtain ⟨c,x,y,hc,u,v,w,e⟩ := h t ht ht'
    exact u.cancel (by rw [e];exact v.add (w.mul (hd _ ht ht'))) hc
  unfold good at hd
  push Not at hd
  obtain ⟨t,ht,ht',hnt⟩ := hd
  obtain ⟨c,x,y,hc,u,v,w,e⟩ := h t ht ht'
  have un : IsUnit (divXPowOrder c) := by
    rw [PowerSeries.isUnit_iff_constantCoeff,isUnit_iff_ne_zero,Ne,
      constantCoeff_divXPowOrder_eq_zero_iff]
    exact hc
  obtain ⟨a,ea⟩ := un.dvd (a:=x)
  obtain ⟨b,eb⟩ := un.dvd (a:=y)
  let p : PS := X^c.order.toNat
  have hp : good p := good_poly (poly_X.pow _)
  have he : p*f=a+b*d := by
    apply mul_left_cancel₀ un.ne_zero
    rw [←X_pow_order_mul_divXPowOrder (f:=c),ea,eb] at e
    unfold p
    linear_combination e
  have hh (s : ℝ) (hs : 0 < s) (hs' : s < 1) : nice s a ∧ nice s b := by
    have np := hp t ht ht'
    have ku : nice t (divXPowOrder c) :=
      np.cancel (by unfold p;rw [X_pow_order_mul_divXPowOrder];exact u)
        (pow_ne_zero _ X_ne_zero)
    have ka := ku.cancel (g:=a) (by rw [←ea];exact v) un.ne_zero
    have kb := ku.cancel (g:=b) (by rw [←eb];exact w) un.ne_zero
    rcases le_or_gt s t with hl|hl
    · exact ⟨ka.mono hl,kb.mono hl⟩
    obtain ⟨g,x',y',hg,u',v',w',e'⟩ := h s hs hs'
    obtain ⟨la,lb⟩ := nice.unique hnt
      (((u'.mono hl.le).mul ka).sub (np.mul (v'.mono hl.le)))
      (((u'.mono hl.le).mul kb).sub (np.mul (w'.mono hl.le)))
      (by linear_combination p*e'-g*he)
    exact ⟨u'.cancel (by rw [sub_eq_zero.mp la];exact (hp _ hs hs').mul v') hg,
      u'.cancel (by rw [sub_eq_zero.mp lb];exact (hp _ hs hs').mul w') hg⟩
  exact ⟨p,a,b,pow_ne_zero _ X_ne_zero,hp,(fun _ u w => (hh _ u w).1),
    (fun _ u w => (hh _ u w).2),he⟩

theorem along.of_good (hf : good f) : along d f :=
  ⟨1,f,0,one_ne_zero,good_one,hf,good_zero,by ring⟩
theorem along.scale (h : along d f) (k : good g) : along d (g*f) := by
  obtain ⟨c,x,y,hc,u,v,w,e⟩ := h
  exact ⟨c,g*x,g*y,hc,u,k.mul v,k.mul w,by linear_combination g*e⟩
theorem along.add (h : along d f) (k : along d g) : along d (f+g) := by
  obtain ⟨c,x,y,hc,u,v,w,e⟩ := h
  obtain ⟨c',x',y',hc',u',v',w',e'⟩ := k
  exact ⟨c*c',c'*x+c*x',c'*y+c*y',mul_ne_zero hc hc',u.mul u',
    (u'.mul v).add (u.mul v'),(u'.mul w).add (u.mul w'),by linear_combination c'*e+c*e'⟩
theorem along.cancel (h : along d (g*f)) (hg : g≠0) (k : good g) : along d f := by
  obtain ⟨c,x,y,hc,u,v,w,e⟩ := h
  exact ⟨c*g,x,y,mul_ne_zero hc hg,u.mul k,v,w,by rw [mul_assoc];exact e⟩
theorem goodTwo : good (2:PS) := by rw [show (2:PS)=1+1 by norm_num];exact good_one.add good_one
theorem eul_sq (p : PS) : eul (p^2) = 2*p*eul p := by rw [pow_two,eul_mul];ring
theorem twoD (p : PS) : (2*p^2)*eul p = eul (p^2)*p := by rw [eul_sq];ring
theorem along.euler (hd : d ≠ 0) (hD : good (d^2)) (h : along d f) : along d (eul f) := by
  obtain ⟨c,x,y,hc,u,v,w,e⟩ := h
  have e' := congrArg eul e
  have addEuler (a b : PS) : eul (a+b) = eul a + eul b := by simp [eul,mul_add]
  rw [eul_mul,addEuler,eul_mul] at e'
  let R := 2*d^2
  have hr : good R := goodTwo.mul hD
  have hn : (2:PS)≠0 := by intro h;have := congrArg constantCoeff h;norm_num [map_ofNat] at this
  refine ⟨R*(c*c),R*(c*eul x-x*eul c),
    R*(c*eul y-y*eul c)+c*y*eul (d^2),mul_ne_zero (mul_ne_zero hn
      (pow_ne_zero 2 hd)) (mul_ne_zero hc hc),hr.mul (u.mul u),
      hr.mul ((u.mul v.euler).sub (v.mul u.euler)),
      (hr.mul ((u.mul w.euler).sub (w.mul u.euler))).add ((u.mul w).mul hD.euler),?_⟩
  unfold R
  linear_combination 2*d^2*c*e' - 2*d^2*eul c*e +c*y*twoD d

theorem along.unwind (h : along d f) :
    ∃ n : ℕ, ∃ x y : PS, good x ∧ good y ∧ X^n*f=x+y*d := by
  obtain ⟨c,x,y,hc,hc',hx,hy,e⟩ := h
  have un : IsUnit (divXPowOrder c) := by
    rw [PowerSeries.isUnit_iff_constantCoeff,isUnit_iff_ne_zero,Ne,
      constantCoeff_divXPowOrder_eq_zero_iff]
    exact hc
  obtain ⟨a,ea⟩ := un.dvd (a:=x)
  obtain ⟨b,eb⟩ := un.dvd (a:=y)
  have hu : good (divXPowOrder c) :=
    (good_poly (poly_X.pow c.order.toNat)).cancel
      (by rw [X_pow_order_mul_divXPowOrder];exact hc') (pow_ne_zero _ X_ne_zero)
  refine ⟨c.order.toNat,a,b,hu.cancel (by rw [←ea];exact hx) un.ne_zero,
    hu.cancel (by rw [←eb];exact hy) un.ne_zero,?_⟩
  apply mul_left_cancel₀ un.ne_zero
  rw [←X_pow_order_mul_divXPowOrder (f:=c),ea,eb] at e
  linear_combination e

theorem poly_zero {F : Type} [CommRing F] : poly (0:PowerSeries F) := by
  simpa using (poly_one (A:=F)).sub poly_one
theorem poly_two : poly (2:PS) := by
  rw [show (2:PS)=1+1 by norm_num];exact poly_one.add poly_one
theorem two_ne : (2:PS) ≠ 0 := by
  intro h;have := congrArg constantCoeff h;norm_num [map_ofNat] at this
theorem good.unique (hd : ¬good d) (hx : good f) (hy : good g)
    (he : f+g*d=0) : f=0 ∧ g=0 := by
  by_cases h' : g=0
  · exact ⟨by simpa [h'] using he,h'⟩
  apply False.elim
  apply hd
  apply hy.cancel _ h'
  rw [show g*d=f-f-f by linear_combination he]
  exact (hx.sub hx).sub hx

section Split
variable [Fintype ι] {v x y : ι → PS} {Q : PS} {P : ι → ι → PS}
theorem eul_add (a b : PS) : eul (a+b)=eul a+eul b := by simp [eul,mul_add]
theorem diagonalize (h : differential v Q P) (n : ℕ) :
    ∃ P', differential (fun i => X^n*v i) Q P' := by
  let B := PowerSeries.C (n:ℚ)
  refine ⟨fun i j => P i j+if i=j then Q*B else 0,h.1,h.2.1,?_,?_⟩
  · intro i j
    apply (h.2.2.1 i j).add
    split
    · exact h.2.1.mul (poly_const _)
    · exact poly_zero
  intro i
  have he : eul ((X:PS)^n) = B*X^n := by
    ext m
    rw [eul_coeff,coeff_X_pow]
    unfold B
    rw [coeff_C_mul,coeff_X_pow]
    split_ifs with h <;> simp [h]
  simp only [eul_mul,he,add_mul,ite_mul,zero_mul,sum_add_distrib,sum_ite_eq,mem_univ,
      ↓reduceIte]
  rw [show ∑ j, P i j*(X^n*v j)=X^n*∑ j, P i j*v j by
    rw [mul_sum];exact sum_congr rfl (fun j _ => by ring),←h.2.2.2 i]
  ring

theorem along.all (h : ∀ i, along d (v i)) :
    ∃ n : ℕ, ∃ x y : ι → PS, (∀ i, good (x i)) ∧ (∀ i, good (y i)) ∧
      ∀ i, X^n*v i=x i+y i*d := by
  choose k a b ha hb he using fun i => (h i).unwind
  obtain ⟨n,hn⟩ := (Set.finite_range k).bddAbove
  refine ⟨n,fun i => X^(n-k i)*a i,fun i => X^(n-k i)*b i,
    fun i => (good_poly (poly_X.pow _)).mul (ha i),
    fun i => (good_poly (poly_X.pow _)).mul (hb i),fun i => ?_⟩
  calc
    _ = X^(n-k i)*(X^(k i)*v i) := by rw [←mul_assoc,←pow_add,Nat.sub_add_cancel (hn ⟨i,rfl⟩)]
    _ = _ := by rw [he];ring

theorem split_eq (h : differential v Q P) (hd : ¬good d) (hD : poly (d^2))
    (hx : ∀ i, good (x i)) (hy : ∀ i, good (y i)) (he : ∀ i, v i=x i+y i*d) (i : ι) :
    Q*eul (x i)=∑ j, P i j*x j ∧
    (2*d^2*Q)*eul (y i)=∑ j, (2*d^2*P i j-(if i=j then Q*eul (d^2) else 0))*y j := by
  have hn : d ≠ 0 := by intro e;apply hd;rw [e];exact good_zero
  let p := 2*d^2
  have hp := goodTwo.mul (good_poly hD)
  let X₀ := Q*eul (x i)-∑ j, P i j*x j
  let Y₀ := p*Q*eul (y i)-(∑ j, p*P i j*y j-Q*eul (d^2)*y i)
  have hc : p*X₀+Y₀*d=0 := by
    have e := h.2.2.2 i
    simp only [he,eul_add,eul_mul,mul_add,sum_add_distrib] at e
    rw [show ∑ j, P i j*(y j*d)=(∑ j, P i j*y j)*d by
      rw [sum_mul];simp only [mul_assoc]] at e
    unfold X₀ Y₀
    rw [show ∑ j, p*P i j*y j=p*∑ j, P i j*y j by rw [mul_sum];simp only [mul_assoc]]
    unfold p
    linear_combination 2*d^2*e-Q*y i*twoD d
  have hq := good_poly h.2.1
  have gx : good X₀ := (hq.mul (hx i).euler).sub (goodSum _ fun j _ =>
    (good_poly (h.2.2.1 i j)).mul (hx j))
  have gy : good Y₀ := ((hp.mul hq).mul (hy i).euler).sub
    ((goodSum _ fun j _ => (hp.mul (good_poly (h.2.2.1 i j))).mul (hy j)).sub
    ((hq.mul (good_poly hD).euler).mul (hy i)))
  obtain ⟨ex,ey⟩ := good.unique hd (hp.mul gx) gy hc
  refine ⟨sub_eq_zero.mp ((mul_eq_zero.mp ex).resolve_left
    (mul_ne_zero two_ne (pow_ne_zero 2 hn))),?_⟩
  simp only [sub_mul,ite_mul,zero_mul,sum_sub_distrib,sum_ite_eq,mem_univ,↓reduceIte]
  exact sub_eq_zero.mp ey

theorem den_root {p q r : PS} (hp : poly p) (hq : poly q) (hr : poly r)
    (hn : p ≠ 0) (hD : poly (d^2)) (he : p*toQ Hser=q+r*d) : False := by
  have h : q^2-r^2*d^2+(0-2*p*q)*toQ Hser+p^2*toQ Hser^2=0 := by
    linear_combination (p*toQ Hser-q+r*d)*he
  have e := no_quad_Q ((hq.pow 2).sub ((hr.pow 2).mul hD))
    (poly_zero.sub ((poly_two.mul hp).mul hq)) (hp.pow 2) h
  exact pow_ne_zero 2 hn e.2.2

theorem no_span (h : differential v Q P) (hd : ¬good d) (hD : poly (d^2))
    (hx : ∀ i, good (x i)) (hy : ∀ i, good (y i)) (he : ∀ i, v i=x i+y i*d)
    (i : ι) (n : ℕ) (hi : v i=X^n*toQ Hser) : False := by
  have h₁ : differential x Q P :=
    ⟨h.1,h.2.1,h.2.2.1,fun j => (split_eq h hd hD hx hy he j).1⟩
  have hn : d ≠ 0 := by intro e;apply hd;rw [e];exact good_zero
  let P' (a b : ι) := 2*d^2*P a b-(if a=b then Q*eul (d^2) else 0)
  have h₂ : differential y (2*d^2*Q) P' := by
    refine ⟨mul_ne_zero (mul_ne_zero two_ne (pow_ne_zero 2 hn)) h.1,
      (poly_two.mul hD).mul h.2.1,?_,fun j => (split_eq h hd hD hx hy he j).2⟩
    intro a b
    unfold P'
    apply ((poly_two.mul hD).mul (h.2.2.1 a b)).sub
    split
    · exact h.2.1.mul (eul_poly hD)
    · exact poly_zero
  obtain ⟨p,hp,pp,px⟩ := isRat h₁ hx i
  obtain ⟨q,hq,pq,qy⟩ := isRat h₂ hy i
  exact den_root ((pp.mul pq).mul (poly_X.pow n)) (pq.mul px) (pp.mul qy)
    (mul_ne_zero (mul_ne_zero hp hq) (pow_ne_zero _ X_ne_zero)) hD
    (by linear_combination p*q*(he i-hi))

theorem no_mer_alg (h : differential v Q P) (hD : poly (d^2))
    (hh : ∀ j, along d (v j)) (i : ι) (hi : v i=toQ Hser) : False := by
  by_cases hd : good d
  · have hv (j : ι) : good (v j) := by
      obtain ⟨c,a,b,hc,u,x,y,e⟩ := hh j
      exact u.cancel (by rw [e];exact x.add (y.mul hd)) hc
    obtain ⟨p,hp,pp,pv⟩ := isRat h hv i
    rw [hi] at pv
    exact den_root pp pv poly_zero hp hD (by ring)
  obtain ⟨n,x,y,hx,hy,e⟩ := along.all hh
  obtain ⟨P',h'⟩ := diagonalize h n
  exact no_span h' hd hD hx hy e i n (by rw [hi])

end Split

def zsq := toQ (Z^2)
def plus : PS := 1+X^2
def minus : PS := 1-X^2
theorem zsq_eq : zsq*plus^2=X^2 := by
  have h : Z^2*(1+T^2)^2=T^2 := by rw [←mul_pow,←Tg]
  have e := congrArg toQ h
  rwa [map_mul,map_pow toQ (1+T^2),map_add,map_one,map_pow toQ (T:S),show T=(X:S) by rfl,Q_X] at e
theorem plus_poly : poly plus := poly_one.add (poly_X.pow 2)
theorem minus_poly : poly minus := poly_one.sub (poly_X.pow 2)
theorem plus_ne : plus ≠ 0 := by intro h;simpa [plus] using congrArg constantCoeff h
theorem minus_ne : minus ≠ 0 := by intro h;simpa [minus] using congrArg constantCoeff h

theorem z_has : HasSubst zsq := by
  apply PowerSeries.HasSubst.of_constantCoeff_zero
  change constantCoeff zsq = 0
  simpa [plus] using congrArg constantCoeff zsq_eq

def plug : PS →+* PS := (PowerSeries.substAlgHom z_has).toRingHom
theorem plug_eq (p : PS) : plug p=PowerSeries.subst zsq p :=
  congrFun (PowerSeries.coe_substAlgHom z_has) p
theorem plugX : plug X=zsq := PowerSeries.substAlgHom_X z_has
theorem plugC (a : ℚ) : plug (PowerSeries.C a)=PowerSeries.C a := by rw [plug_eq,PowerSeries.subst_C];rfl
theorem chain_rate : plus * eul zsq = 2*minus*zsq := by
  have he := congrArg eul zsq_eq
  have h : eul ((X:PS)^2) = 2*X^2 := by simp [eul,derivative_X];ring
  have h' : eul plus=2*X^2 := by rw [plus,eul_add,h];simp [eul]
  rw [eul_mul,eul_sq,h,h'] at he
  apply mul_left_cancel₀ plus_ne
  have h0 := zsq_eq
  unfold plus minus at *
  linear_combination he-2*h0
theorem chain_plug (a : PS) : plus*eul (plug a) = 2*minus*plug (eul a) := by
  have hh : derivative (plug a)=plug (derivative a)*derivative zsq :=
    by rw [plug_eq,plug_eq,derivative_subst z_has]
  unfold eul
  rw [hh,map_mul,plugX]
  have e := chain_rate
  unfold eul at e
  linear_combination plug (derivative a)*e

def values (k : ℕ) : PS := PowerSeries.mk (fun n =>
  (n:ℚ)^k * (OMA.S_oeis_a053617.a n : ℚ))
def moments (k : ℕ) := plug (values k)
theorem values_next (k : ℕ) : eul (values k)=values (k+1) := by
  ext n
  rw [eul_coeff,values,values,coeff_mk,coeff_mk,pow_succ];ring
theorem moments_next (k : ℕ) : plus*eul (moments k) = 2*minus*moments (k+1) := by
  rw [moments,chain_plug,values_next];rfl
theorem moments_along (hd : d≠0) (hD : poly (d^2)) (h : along d (moments 0)) (k : ℕ) :
    along d (moments k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    apply along.cancel (g:=2*minus) _ (mul_ne_zero two_ne minus_ne)
      (goodTwo.mul (good_poly minus_poly))
    rw [←moments_next]
    exact (ih.euler hd (good_poly hD)).scale (good_poly plus_poly)

theorem moments_zero : moments 0=toQ Hser := by
  ext m
  let c := OMA.S_oeis_a053617.a
  have hd (j : ℕ) (hj : m < j) : coeff m ((Z^2)^j)=0 := by
    exact X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd (zdiv.trans (dvd_pow_self _
      (by decide : (2:ℕ) ≠ 0))) j) _ hj
  have hcast (j : ℕ) : coeff m (zsq^j)=(↑(coeff m ((Z^2)^j):ℤ):ℚ) := by
    rw [zsq,←map_pow,toQ,coeff_map];rfl
  have h := (WithPiTopology.hasSum_iff_hasSum_coeff ℤ |>.mp (walk_sum zdiv)) m
  have he : coeff m Hser=∑ j ∈ range (m+1), (c j:ℤ)*coeff m ((Z^2)^j) := by
    rw [H_eq,←h.tsum_eq,tsum_eq_sum (s:=range (m+1))]
    · apply sum_congr rfl
      intro j _
      rw [←map_natCast (PowerSeries.C (R:=ℤ)),coeff_C_mul]
    · intro j hj
      simp only [mem_range] at hj
      rw [←map_natCast (PowerSeries.C (R:=ℤ)),coeff_C_mul,hd _ (by omega),mul_zero]
  let e := Finsupp.single () m
  have hu : e ()=m := Finsupp.single_eq_same
  rw [moments,plug_eq,toQ,coeff_map,he,map_sum,coeff_def hu,coeff_subst z_has,
    finsum_eq_sum_of_support_subset _ (s:=range (m+1))]
  · apply sum_congr rfl
    intro j _
    rw [←coeff_def hu,hcast,values,coeff_mk,pow_zero,one_mul,smul_eq_mul,
      map_mul,map_natCast]
    rfl
  · intro j hj
    by_contra hn
    change j ∉ range (m+1) at hn
    simp only [mem_range] at hn
    apply hj
    dsimp only
    rw [←coeff_def hu,hcast,hd _ (by omega)]
    simp

theorem plug_ne (h : f≠0) : plug f≠0 := by
  have hu : IsUnit f.divXPowOrder := by
    rw [PowerSeries.isUnit_iff_constantCoeff,isUnit_iff_ne_zero,Ne,
      constantCoeff_divXPowOrder_eq_zero_iff];exact h
  have hz : zsq≠0 := fun e => pow_ne_zero 2 X_ne_zero (zsq_eq.symm.trans
    (by rw [e,zero_mul]))
  rw [←X_pow_order_mul_divXPowOrder (f:=f),map_mul,map_pow,plugX]
  exact mul_ne_zero (pow_ne_zero _ hz) (hu.map plug).ne_zero

theorem poly_sum {v : ι → PS} (l : Finset ι) (hv : ∀ i ∈ l, poly (v i)) :
    poly (∑ i ∈ l, v i) := by
  induction l using Finset.induction_on with
  | empty => rw [sum_empty];exact poly_zero
  | insert i l hi ih =>
    rw [sum_insert hi]
    exact (hv i (mem_insert_self _ _)).add (ih (fun j hj => hv j (mem_insert_of_mem hj)))

theorem plug_poly (h : poly f) : ∃ b : PS, b≠0 ∧ poly b ∧ poly (b*plug f) := by
  obtain ⟨p,rfl⟩ := h.coe
  clear h
  induction p using Polynomial.induction_on with
  | C a => exact ⟨1,one_ne_zero,poly_one,by rw [one_mul,Polynomial.coe_C,plugC];exact poly_const _⟩
  | add p q hp hq =>
    obtain ⟨b,hb,hb',he⟩ := hp
    obtain ⟨c,hc,hc',he'⟩ := hq
    refine ⟨b*c,mul_ne_zero hb hc,hb'.mul hc',?_⟩
    rw [Polynomial.coe_add,map_add,mul_add,mul_right_comm b c,mul_assoc b c]
    exact (he.mul hc').add (hb'.mul he')
  | monomial i a ih =>
    obtain ⟨b,hb,hb',he⟩ := ih
    refine ⟨b*plus^2,mul_ne_zero hb (pow_ne_zero 2 plus_ne),hb'.mul (plus_poly.pow 2),?_⟩
    rw [pow_succ Polynomial.X i,←mul_assoc,Polynomial.coe_mul,Polynomial.coe_X,map_mul,plugX,
      mul_mul_mul_comm,mul_comm (plus^2),zsq_eq]
    exact he.mul (poly_X.pow 2)
theorem clear_all [Fintype ι] (w : ι → PS) (h : ∀ j, poly (w j)) :
    ∃ b : PS, b≠0 ∧ poly b ∧ ∀ j, poly (b*plug (w j)) := by
  choose p hp hn h' using fun j => plug_poly (h j)
  have e (l : Finset ι) : poly (∏ j ∈ l, p j) := by
    induction l using Finset.induction_on with
    | empty => rw [prod_empty];exact poly_one
    | insert i l hi ih => rw [prod_insert hi];exact (hn _).mul ih
  refine ⟨∏ j, p j,prod_ne_zero_iff.mpr (fun j _ => hp j),e _,fun j => ?_⟩
  rw [←prod_erase_mul _ _ (mem_univ j),mul_assoc]
  exact (e _).mul (h' j)

def seqP := fun n : ℕ => (OMA.S_oeis_a053617.a n:ℚ)
def linPol (r : ℕ) (p : ℕ → Polynomial ℚ) (k : ℕ) : PS :=
  ∑ i ∈ range (r+1), X^(r-i)*PowerSeries.C ((p i).coeff k)

theorem linPol_poly (r : ℕ) (p : ℕ → Polynomial ℚ) (k : ℕ) : poly (linPol r p k) :=
  poly_sum _ fun _i _ => (poly_X.pow _).mul (poly_const _)
theorem linPol_ne {r k i : ℕ} {p : ℕ → Polynomial ℚ} (hi : i ≤ r)
    (hd : (p i).coeff k ≠ 0) : linPol r p k ≠ 0 := by
  intro h
  have he := congrArg (coeff (r-i)) h
  rw [linPol,map_sum,map_zero,sum_eq_single_of_mem i (mem_range.mpr (by omega)),
    coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,coeff_zero_C] at he
  · exact hd he
  intro j hj hji
  simp only [mem_range] at hj
  rw [coeff_X_pow_mul',coeff_C]
  split_ifs <;> first | rfl | omega

theorem from_rec {r l : ℕ} {p : ℕ → Polynomial ℚ}
    (h : ∀ n, ∑ i ∈ range (r+1), (p i).eval (↑(n+i:ℕ))*seqP (n+i) = 0)
    (hl : ∀ i ∈ range (r+1), (p i).natDegree ≤ l) :
    poly (∑ k ∈ range (l+1),linPol r p k*values k) := by
  refine ⟨r,?_⟩
  intro m hm
  simp only [linPol,sum_mul,map_sum]
  rw [sum_comm]
  refine Eq.trans ?_ (h (m-r))
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hl i hi)),sum_mul]
  apply sum_congr rfl
  intro j _
  rw [mul_assoc,coeff_X_pow_mul',ite_eq_left (by omega),coeff_C_mul,values,coeff_mk,
    show m-(r-i)=m-r+i by omega,mul_assoc]
  rfl

theorem index_polys (h : IsPRecursive seqP) :
    ∃ (l : ℕ) (p : ℕ → PS), 1 ≤ l ∧ p l ≠ 0 ∧ (∀ k, poly (p k)) ∧
      poly (∑ k ∈ range (l+1),p k*values k) := by
  obtain ⟨r,b,hb,h⟩ := h
  let p := fun i : ℕ => (Polynomial.X*b i).comp (Polynomial.X-Polynomial.C (i:ℚ))
  obtain ⟨i,hi,hl⟩ := exists_max_image (range (r+1)) (fun i => (p i).natDegree)
    ⟨r,mem_range.mpr (by omega)⟩
  have hp : 1 ≤ (p i).natDegree := by
    apply le_trans _ (hl r (mem_range.mpr (by omega)))
    simp only [p,Polynomial.natDegree_comp,Polynomial.natDegree_X_sub_C,mul_one,
      Polynomial.natDegree_mul Polynomial.X_ne_zero hb,Polynomial.natDegree_X]
    omega
  refine ⟨_,linPol r p,hp,linPol_ne (Nat.le_of_lt_succ (mem_range.mp hi)) ?_,
    linPol_poly r p,from_rec ?_ hl⟩
  · rw [Polynomial.coeff_natDegree,Polynomial.leadingCoeff_ne_zero]
    intro he;rw [he,Polynomial.natDegree_zero] at hp;omega
  intro n
  refine Eq.trans ?_ (show (n:ℚ)*(∑ i ∈ range (r+1), (b i).eval (n:ℚ)*seqP (n+i))=0 from
    by rw [h,mul_zero])
  rw [mul_sum]
  exact sum_congr rfl (fun i _ => by simp [p,Polynomial.eval_comp,mul_assoc])

def system (l : ℕ) : Option (Fin l) → PS
  | none => 1
  | some k => moments k.val

theorem from_shift (h : IsPRecursive seqP) :
    ∃ (l : ℕ) (M : PS) (r : Option (Fin l) → PS), 1 ≤ l ∧ M≠0 ∧ poly M ∧
      (∀ i, poly (r i)) ∧ M*moments l=∑ i, r i * system l i := by
  obtain ⟨l,p,hl,hn,hp,hq⟩ := index_polys h
  let q := ∑ k ∈ range (l+1),p k*values k
  obtain ⟨b,hb,hb',hr⟩ := plug_poly hq
  obtain ⟨c,hc,hc',hs⟩ := clear_all (fun i : Fin (l+1) => p i.val) (fun i => hp _)
  have hpc (i : ℕ) (hi : i ≤ l) : poly (c*plug (p i)) := hs ⟨i,by omega⟩
  let r : Option (Fin l) → PS := fun i =>
    match i with
    | none => c*(b*plug q)
    | some k => 0-b*(c*plug (p k.val))
  refine ⟨l,b*(c*plug (p l)),r,hl,mul_ne_zero hb (mul_ne_zero hc (plug_ne hn)),
    hb'.mul (hpc _ le_rfl),?_,?_⟩
  · rintro (_|k)
    · exact hc'.mul hr
    · exact poly_zero.sub (hb'.mul (hpc _ k.isLt.le))
  rw [Fintype.sum_option]
  simp only [r,system,mul_one,zero_sub,neg_mul,Finset.sum_neg_distrib]
  rw [Fin.sum_univ_eq_sum_range (fun k => b*(c*plug (p k))*moments k)]
  have he : plug q=(∑ j ∈ range l, plug (p j)*moments j)+plug (p l)*moments l := by
    simp only [q,sum_range_succ,map_add,map_mul,map_sum,moments]
  rw [he,show (∑ j ∈ range l, b*(c*plug (p j))*moments j)=
      b*c*(∑ j ∈ range l, plug (p j)*moments j) by
    rw [mul_sum];exact sum_congr rfl fun j _ => by ring]
  ring

theorem prec_system (h : IsPRecursive seqP) :
    ∃ (l : ℕ) (Q : PS) (P : Option (Fin l) → Option (Fin l) → PS),
      1 ≤ l ∧ differential (system l) Q P := by
  obtain ⟨l,M,r,hl,hM,pm,pr,he⟩ := from_shift h
  have e (i : Option (Fin l)) :
      ∃ p : Option (Fin l) → PS, (∀ j, poly (p j)) ∧
      (M*plus)*eul (system l i)=∑ j, p j*system l j := by
    cases i with
    | none => exact ⟨fun _ => 0,fun _ => poly_zero,by simp [system,eul]⟩
    | some i =>
      rw [system,mul_assoc,moments_next,mul_left_comm M]
      by_cases hi : i.val+1 < l
      · let j := some (⟨i.val+1,hi⟩ : Fin l)
        refine ⟨fun k => if j=k then 2*minus*M else 0,?_,?_⟩
        · intro k;dsimp only;split
          · exact (poly_two.mul minus_poly).mul pm
          · exact poly_zero
        simp only [ite_mul,zero_mul,sum_ite_eq,mem_univ,↓reduceIte,mul_assoc]
        rfl
      · rw [show i.val+1=l by omega,he,mul_sum]
        exact ⟨fun j => 2*minus*r j,fun j => (poly_two.mul minus_poly).mul (pr _),
          sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm⟩
  choose P hp hp' using e
  exact ⟨l,M*plus,P,hl,mul_ne_zero hM plus_ne,pm.mul plus_poly,hp,hp'⟩

theorem via_square (hd : d≠0) (hD : poly (d^2))
    (hh : along d (toQ Hser)) : ¬ IsPRecursive seqP := by
  intro h
  obtain ⟨l,Q,P,hl,hv⟩ := prec_system h
  refine no_mer_alg hv hD ?_ (some ⟨0,hl⟩) moments_zero
  rintro (_|i)
  · exact along.of_good good_one
  · exact moments_along hd hD (by rwa [moments_zero]) i.val

end Arithmetic

end
end Avoidance
