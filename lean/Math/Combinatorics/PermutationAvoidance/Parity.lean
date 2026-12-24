module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Combinatorics.PermutationAvoidance.Transfer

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

/- The counting series in the uniformizing variable, and its parity obstruction. -/

def Hser : S := ∑' j, (OMA.S_oeis_a053617.a j : S)*(Z^2)^j
theorem H_eq : Hser=WF Z 0 0 := (walk_sum zdiv).tsum_eq

theorem H_origin :
    (1+T^2)*Hser = (1+T^2)^2 + T^4*V0 (0,0) := by
  rw [H_eq,V_origin]
  have e : Z^2*(1+T^2)^2=T^2 := by rw [←mul_pow,← Tg]
  change (1+T^2)*((1+T^2) + (Z^2*(1+T^2)*T^2)*V0 (0,0))=_
  linear_combination T^2*V0 (0,0)*e

theorem H_irrational (P : S₂) (hne : P ≠ 0) (hp : poly P) : ¬poly (P*red Hser) := by
  intro h
  have e := congrArg red H_origin
  simp only [map_add,map_pow,map_one,map_mul,redT] at e
  apply u2_norat P hne hp
  apply poly.unshift 4
  rw [show X^4*(P*u2 0)=(1+X^2)*(P*red Hser)-P*(1+X^2)^2 by
    unfold u2
    linear_combination -P*e]
  have k : poly (1+X^2:S₂) := poly_one.add (poly_X.pow 2)
  exact (k.mul h).sub (hp.mul (k.pow 2))

theorem parity_nonrational (p q : Polynomial (ZMod 2)) (hp : p≠0) :
    (p : S₂) * red (∑' j, (OMA.S_oeis_a053617.a j : S)*(Z^2)^j) ≠ (q : S₂) := by
  intro h
  have hn : (p:S₂) ≠ 0 := by
    intro he
    apply hp
    ext n
    simpa using congrArg (coeff n) he
  apply H_irrational p hn (poly_of_coe p)
  unfold Hser
  rw [h]
  exact poly_of_coe q

theorem tail_dvd (i n : ℕ) (h : X^n ∣ X^(4*i+8)*u2 i) (j : ℕ) (hj : i ≤ j) :
    X^n ∣ u2 (j+1) := by
  induction n generalizing j with
  | zero => simp
  | succ n ih =>
    have ih' := ih ((pow_dvd_pow _ (Nat.le_succ n)).trans h)
    have e : u2 (j+1)=X^8*u2 (j+1) + X^(4*j+12)*u2 (j+2) + X^(4*j+8)*u2 j := by
      linear_combination u2_main j
    have aux (a b : ℕ) (ha : 1 ≤ a) (hb : i ≤ b) : X^(n+1) ∣ X^a*u2 (b+1) := by
      rw [add_comm n,pow_add]
      exact mul_dvd_mul (pow_dvd_pow X ha) (ih' b hb)
    rw [e]
    refine dvd_add (dvd_add (aux _ j (by omega) hj) (aux _ (j+1) (by omega) (by omega))) ?_
    by_cases he : j=i
    · rwa [he]
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j≠0 by omega)
      exact aux _ k (by omega) (by omega)
theorem u2_ne (i : ℕ) : u2 i ≠ 0 := by
  intro h
  apply u2_not_both i
  refine ⟨h,?_⟩
  ext n
  rw [map_zero]
  exact X_pow_dvd_iff.mp (tail_dvd i (n+1) (by rw [h,mul_zero];exact dvd_zero _) i le_rfl) n (by omega)
theorem u2_multiple (i : ℕ) : X^(4*i+8)*u2 i ∣ u2 (i+1) := by
  let f := X^(4*i+8)*u2 i
  have hu : IsUnit f.divXPowOrder := by
    rw [PowerSeries.isUnit_iff_constantCoeff,isUnit_iff_ne_zero,
      Ne,constantCoeff_divXPowOrder_eq_zero_iff]
    exact mul_ne_zero (pow_ne_zero _ X_ne_zero) (u2_ne i)
  obtain ⟨x,hx⟩ := tail_dvd i f.order.toNat X_pow_order_dvd i le_rfl
  obtain ⟨y,hy⟩ := hu.dvd (a:=x)
  exact ⟨y,by rw [hx,hy,←mul_assoc,X_pow_order_mul_divXPowOrder]⟩

def rr (i : ℕ) : S₂ := X^(4*i+8)*(u2_multiple i).choose
theorem rr_dvd (i : ℕ) : X^(4*i+8) ∣ rr i := dvd_mul_right _ _
theorem rr_u2 (i : ℕ) : u2 (i+1)=rr i*u2 i := by
  unfold rr
  rw [show X^(4*i+8)*(u2_multiple i).choose*u2 i =
    X^(4*i+8)*u2 i*(u2_multiple i).choose by ring]
  exact (u2_multiple i).choose_spec
theorem rr_ne (i : ℕ) : rr i ≠ 0 := fun h => u2_ne (i+1) (by rw [rr_u2,h,zero_mul])
def shiftD : S₂ := 1-X^8
theorem rr_rec (i : ℕ) :
    rr i * (shiftD-X^(4*i+8)*X^4*rr (i+1))=X^(4*i+8) := by
  apply mul_right_cancel₀ (u2_ne i)
  have e := u2_main i
  rw [rr_u2 (i+1),rr_u2 i,show 4*i+12=4*i+8+4 by omega,pow_add] at e
  unfold shiftD
  linear_combination e

section Bounds
variable {a b c d : ℕ} {f g : S₂}
theorem cut_le (h : cutAt a f) (h' : a ≤ b) : cutAt b f :=
  fun _i hi => h _ (h'.trans hi)
theorem cut_add (h : cutAt a f) (k : cutAt a g) : cutAt a (f+g) := by
  intro i hi
  rw [map_add,h _ hi,k _ hi,add_zero]
theorem cut_sub (h : cutAt a f) (k : cutAt a g) : cutAt a (f-g) := by
  intro i hi
  rw [map_sub,h _ hi,k _ hi,sub_zero]
theorem cut_shift (h : cutAt a f) (b : ℕ) : cutAt (a+b) (X^b*f) := by
  intro i hi
  rw [coeff_X_pow_mul',ite_eq_left (by omega),h _ (by omega)]
theorem cut_D (h : cutAt a f) : cutAt (a+8) (shiftD*f) := by
  rw [shiftD,sub_mul,one_mul]
  exact cut_sub (cut_le h (by omega)) (cut_shift h 8)
theorem cut_kill (h : cutAt d f) (ha : X^d ∣ f) : f=0 := by
  ext i
  rw [map_zero]
  by_cases hi : i < d
  · exact X_pow_dvd_iff.mp ha i hi
  · exact h i (by omega)
end Bounds

theorem quad_shift {i : ℕ} {f g k : S₂} (h : f+g*rr i+k*(rr i)^2=0) :
    X^(2*(4*i+8)+4)*(g*rr (i+1)-X^4*f*(rr (i+1))^2) =
    shiftD*(shiftD*f)+X^(4*i+8)*(shiftD*g)+X^(2*(4*i+8))*k := by
  let t : S₂ := X^(4*i+8)
  let D := shiftD-t*X^4*rr (i+1)
  have hD : rr i*D=t := rr_rec i
  have h₁ : D^2*f+t*(D*g)+t^2*k=0 := by
    rw [←hD]
    linear_combination D^2*h
  rw [pow_add,pow_mul',show (X^(4*i+8):S₂)=t by rfl]
  unfold D at h₁
  have h₂ : (2:S₂)*(shiftD*t*X^4*rr (i+1)*f)=0 := by rw [tm2,zero_mul]
  linear_combination -h₁ - h₂

theorem quad_drop (d i : ℕ) (f g k : S₂)
    (hf : cutAt d f) (hg : cutAt d g) (hk : cutAt (d+4) k)
    (h : f+g*rr i+k*(rr i)^2=0) : f=0 ∧ g=0 ∧ k=0 := by
  by_cases hi : d ≤ i
  · have hr : X^d ∣ rr i := (pow_dvd_pow _ (by omega : d ≤ 4*i+8)).trans (rr_dvd i)
    have hf' : f=0 := by
      apply cut_kill hf
      rw [show f= -(g*rr i+k*rr i^2) by linear_combination h]
      exact dvd_neg.mpr (dvd_add (dvd_mul_of_dvd_right hr _) (dvd_mul_of_dvd_right
        (hr.trans (dvd_pow_self _ (by decide : (2:ℕ)≠0))) _))
    have e : g+k*rr i=0 := by
      apply mul_right_cancel₀ (rr_ne i)
      rw [hf'] at h
      linear_combination h
    have hg' : g=0 := by
      apply cut_kill hg
      rw [eq_neg_of_add_eq_zero_left e]
      exact dvd_neg.mpr (dvd_mul_of_dvd_right hr _)
    rw [hg',zero_add] at e
    exact ⟨hf',hg',(mul_eq_zero.mp e).resolve_right (rr_ne i)⟩
  · let a := g*rr (i+1)-X^4*f*rr (i+1)^2
    have ha : cutAt d a := by
      have hh : cutAt (d+(2*(4*i+8)+4)) (X^(2*(4*i+8)+4)*a) := by
        unfold a
        rw [quad_shift h]
        exact cut_add (cut_add (cut_le (cut_D (cut_D hf)) (by omega))
          (cut_le (cut_shift (cut_D hg) _) (by omega))) (cut_le (cut_shift hk _) (by omega))
      intro m hm
      rw [←coeff_X_pow_mul a (2*(4*i+8)+4) m]
      exact hh _ (by omega)
    obtain ⟨_,ng,nf⟩ := quad_drop d (i+1) a (-g) (X^4*f) ha (by
      intro m hm;rw [map_neg,hg _ hm,neg_zero]) (cut_shift hf 4) (by unfold a;ring)
    have hf' := (mul_eq_zero.mp nf).resolve_left (pow_ne_zero _ X_ne_zero)
    have hg' := neg_eq_zero.mp ng
    rw [hf',hg',zero_mul,zero_add,zero_add] at h
    exact ⟨hf',hg',(mul_eq_zero.mp h).resolve_right (pow_ne_zero _ (rr_ne i))⟩
termination_by d-i
decreasing_by omega

theorem quad_rr {f g k : S₂} (hf : poly f) (hg : poly g) (hk : poly k)
    (h : f+g*rr 0+k*rr 0^2=0) : f=0 ∧ g=0 ∧ k=0 := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  obtain ⟨c,hc⟩ := hk
  exact quad_drop (a+b+c) 0 f g k (cut_le ha (by omega)) (cut_le hb (by omega))
    (cut_le hc (by omega)) h

theorem H_red_frac :
    (red Hser-(1+X^2))*(1-X^8*rr 0) = X^6*(1-X^4) := by
  have e := congrArg red H_origin
  simp only [map_add,map_pow,map_mul,map_one,redT] at e
  have h := u2_origin
  rw [rr_u2 0] at h
  apply mul_left_cancel₀ (show (1+X^2:S₂)≠0 by intro e;simpa using congrArg constantCoeff e)
  change (1+X^2)*red Hser=(1+X^2)^2+X^4*u2 0 at e
  linear_combination (1-X^8*rr 0)*e+X^4*h

theorem quad_mod_two {f g k : S₂} (hf : poly f) (hg : poly g) (hk : poly k)
    (h : f + g*red Hser + k*(red Hser)^2=0) : f=0 ∧ g=0 ∧ k=0 := by
  let l : S₂ := 1+X^2
  let a : S₂ := X^6*(1-X^4)
  let b : S₂ := X^8
  let v := red Hser-l
  let F := f+g*l+k*l^2
  let G := g+2*k*l
  have hl : poly l := poly_one.add (poly_X.pow 2)
  have ha : poly a := (poly_X.pow 6).mul (poly_one.sub (poly_X.pow 4))
  have hb : poly b := poly_X.pow 8
  have hF : poly F := (hf.add (hg.mul hl)).add (hk.mul (hl.pow 2))
  have hG : poly G := by unfold G;rw [tm2,zero_mul,zero_mul,add_zero];exact hg
  have he : F + G*v+k*v^2=0 := by
    unfold F G v;linear_combination h
  have ha' : v*(1-b*rr 0)=a := H_red_frac
  have he' : (F+G*a+k*a^2) + (0-(F+F+G*a)*b)*rr 0 + F*b^2*rr 0^2=0 := by
    rw [←ha']
    linear_combination (1-b*rr 0)^2*he
  have hz : poly (0:S₂) := by simpa only [sub_self] using (poly_one (A:=ZMod 2)).sub poly_one
  obtain ⟨h₁,h₂,h₃⟩ := quad_rr ((hF.add (hG.mul ha)).add (hk.mul (ha.pow 2)))
    (hz.sub (((hF.add hF).add (hG.mul ha)).mul hb)) (hF.mul (hb.pow 2)) he'
  have a_ne : a ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero)
    (by intro t;simpa using congrArg constantCoeff t)
  have b_ne : b ≠ 0 := pow_ne_zero _ X_ne_zero
  have F0 := (mul_eq_zero.mp h₃).resolve_right (pow_ne_zero _ b_ne)
  rw [F0,zero_add,zero_add,zero_sub,neg_eq_zero] at h₂
  have G0 := (mul_eq_zero.mp ((mul_eq_zero.mp h₂).resolve_right b_ne)).resolve_right a_ne
  rw [F0,G0,zero_mul,zero_add,zero_add] at h₁
  have k0 := (mul_eq_zero.mp h₁).resolve_right (pow_ne_zero 2 a_ne)
  have g0 : g=0 := by simpa [G,k0] using G0
  exact ⟨by simpa [F,g0,k0] using F0,g0,k0⟩

theorem red_poly {f : S} (h : poly f) : poly (red f) := by
  obtain ⟨d,h⟩ := h
  refine ⟨d,fun m hm => ?_⟩
  rw [red,coeff_map,h _ hm,map_zero]

theorem poly_half {f : S} (h : poly f) (he : red f=0) :
    ∃ p : S, poly p ∧ f=2*p := by
  have h' (m : ℕ) : (2:ℤ) ∣ coeff m f := by
    have e := congrArg (coeff m) he
    rw [red,coeff_map,map_zero,Int.coe_castRingHom,ZMod.intCast_zmod_eq_zero_iff_dvd] at e
    exact e
  choose b hb using h'
  refine ⟨PowerSeries.mk b,?_,?_⟩
  · obtain ⟨d,h⟩ := h
    refine ⟨d,fun m hm => ?_⟩
    rw [coeff_mk];have := hb m; rw [h _ hm] at this;omega
  · ext m
    rw [two_mul,map_add,coeff_mk,hb, two_mul]

theorem quad_coeff (n : ℕ) (f g k : S) (hf : poly f) (hg : poly g) (hk : poly k)
    (h : f + g*Hser + k*Hser^2=0) : coeff n f=0 ∧ coeff n g=0 ∧ coeff n k=0 := by
  by_cases hn : coeff n f=0 ∧ coeff n g=0 ∧ coeff n k=0
  · exact hn
  have h' := congrArg red h
  simp only [map_add,map_mul,map_pow,map_zero] at h'
  obtain ⟨af,ag,ak⟩ := quad_mod_two (red_poly hf) (red_poly hg) (red_poly hk) h'
  obtain ⟨p,hp,rfl⟩ := poly_half hf af
  obtain ⟨q,hq,rfl⟩ := poly_half hg ag
  obtain ⟨r,hr,rfl⟩ := poly_half hk ak
  have h2 : (2:S)≠0 := by intro e;rw [show (2:S)=1+1 by norm_num] at e; simpa using congrArg constantCoeff e
  have t : p+q*Hser+r*Hser^2=0 := by
    apply mul_left_cancel₀ h2
    linear_combination h
  obtain ⟨ep,eq,er⟩ := quad_coeff n p q r hp hq hr t
  simp [two_mul,ep,eq,er]
termination_by (coeff n f).natAbs+(coeff n g).natAbs+(coeff n k).natAbs
decreasing_by
  subst_vars
  simp only [two_mul,map_add] at hn ⊢
  omega

theorem no_quadratic {f g k : S} (hf : poly f) (hg : poly g) (hk : poly k)
    (h : f + g*Hser + k*Hser^2=0) : f=0 ∧ g=0 ∧ k=0 := by
  have e := fun n => quad_coeff n f g k hf hg hk h
  exact ⟨by ext i; rw [map_zero];exact (e i).1,by ext i; rw [map_zero];exact (e i).2.1,
    by ext i; rw [map_zero];exact (e i).2.2⟩

end
end Avoidance
