module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Algebra.GroupRingTorsion.RankSix

@[expose] public section

open scoped TensorProduct

/-!
For the plane over the 2-adic integers, lift division by every power of one
coordinate. The coefficients and the last remainder are chosen simultaneously.
Ported to Lean 4.35 with the additional rank conditions carried through the grid.
-/
namespace PadicBalance
open OMA.S_mo_300445 TensorProduct

noncomputable def cutJet {S : Type} [CommRing S] [Algebra D2 S]
    (x : S) (n : ℕ) (c : ℕ → D2) : S :=
  ∑ i ∈ Finset.range n, c i • x^i

theorem jet_nat {S : Type} [CommRing S] [Algebra D2 S] (s : S) (n m : ℕ) :
    (s-1)^n ∣ s^m - cutJet (s-1) n (fun i => (m.choose i : D2)) := by
  let x := s-1
  let f : ℕ → S := fun i => (m.choose i : S) * x^i
  have h : s^m = ∑ i ∈ Finset.range (m+1), f i := by
    conv_lhs => rw [show s = x+1 by exact (sub_add_cancel s 1).symm, add_pow]
    apply Finset.sum_congr rfl
    intro i _
    rw [one_pow,mul_one,mul_comm]
  have u : cutJet x n (fun i => (m.choose i : D2)) = ∑ i ∈ Finset.range n, f i := by
    simp only [cutJet,Algebra.smul_def,map_natCast,f]
  change x^n ∣ s^m - cutJet x n _
  rw [u,h]
  rcases le_total n (m+1) with hl|hl
  · rw [← Finset.sum_range_add_sum_Ico f hl,add_sub_cancel_left]
    exact Finset.dvd_sum (fun i hi => dvd_mul_of_dvd_right
      (pow_dvd_pow x (Finset.mem_Ico.mp hi).1) _)
  · have hs : ∑ i ∈ Finset.range (m+1), f i = ∑ i ∈ Finset.range n, f i := by
      refine Finset.sum_subset (Finset.range_mono hl) ?_
      intro i _ hi
      have hg : m < i := Nat.le_of_not_gt (mt Finset.mem_range.mpr hi)
      simp [f,Nat.choose_eq_zero_of_lt hg]
    rw [hs,sub_self]
    exact dvd_zero _

noncomputable def atStage (U : ON2) : S2 →ₐ[D2] Stage D2 U where
  toFun z := z.val U
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

theorem jet_coord (U : ON2) (x : S2) (n : ℕ) (c : ℕ → D2) :
    coord U ((cutJet x n c).val U) =
      ∑ i ∈ Finset.range n, c i • coord U ((x^i).val U) := by
  change coord U (atStage U (cutJet x n c)) =
    ∑ i ∈ Finset.range n, c i • coord U (atStage U (x^i))
  simp only [cutJet,map_sum,map_smul]

abbrev JetSpace := (D2 × Bundle) × (ℕ → D2)

theorem jet_cont (U : ON2) (x : S2) (n : ℕ) :
    Continuous (fun w : JetSpace => coord U ((cutJet x n w.2).val U)) := by
  simp only [jet_coord]
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp continuous_snd).smul continuous_const


set_option maxHeartbeats 560000 in
theorem jet_closed {p : D2 → G2} (hc : Continuous p) (x : S2) (n : ℕ) :
    IsClosed {a | ∃ c : ℕ → D2, x^n ∣ ge (p a)-cutJet x n c} := by
  let P : Set JetSpace := {w | ∀ (U V : ON2) (h : U ≤ V),
    coord V (transition D2 h ((coord U).symm (w.1.2 U))) = w.1.2 V}
  let Q : Set JetSpace := {w | ∀ U : ON2,
    coord U ((x^n).val U * (coord U).symm (w.1.2 U)) =
      coord U ((ge (p w.1.1)).val U) - coord U ((cutJet x n w.2).val U)}
  have hp : IsClosed P := by
    unfold P
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun U => isClosed_iInter fun V => isClosed_iInter fun h =>
      isClosed_eq ((continuous_coord_map (transition D2 h).toLinearMap).comp continuous_fst)
        (((continuous_apply V).comp continuous_snd).comp continuous_fst)
  have hq : IsClosed Q := by
    unfold Q
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun U => isClosed_eq
      ((continuous_coord_map (LinearMap.mulLeft D2 ((x^n).val U))).comp continuous_fst)
      (((continuous_ge hc U).comp continuous_fst).sub (jet_cont U x n))
  have he : {a | ∃ c : ℕ → D2, x^n ∣ ge (p a)-cutJet x n c} =
      (fun w : JetSpace => w.1.1) '' (P ∩ Q) := by
    ext a
    constructor
    · rintro ⟨c,z,hz⟩
      refine ⟨((a,pack z),c),⟨?_,?_⟩,rfl⟩
      · intro U V h
        change coord V (transition D2 h ((coord U).symm (coord U (z.val U)))) =
          coord V (z.val V)
        rw [LinearEquiv.symm_apply_apply,z.property U V h]
      · intro U
        have e := congrArg (fun t : S2 => t.val U) hz
        change (ge (p a)).val U - (cutJet x n c).val U = (x^n).val U * z.val U at e
        change coord U ((x^n).val U * (coord U).symm (coord U (z.val U))) =
          coord U ((ge (p a)).val U) - coord U ((cutJet x n c).val U)
        rw [LinearEquiv.symm_apply_apply,← e,map_sub]
    · rintro ⟨⟨⟨a,u⟩,c⟩,⟨hp',hq'⟩,rfl⟩
      have hu : ∀ (U V : ON2) (h : U ≤ V), transition D2 h ((coord U).symm (u U)) =
          (coord V).symm (u V) := by
        intro U V h
        apply (coord V).injective
        rw [LinearEquiv.apply_symm_apply]
        exact hp' U V h
      refine ⟨c,(⟨(fun U => (coord U).symm (u U)),hu⟩ : S2),?_⟩
      apply Subtype.ext
      funext U
      change (ge (p a)).val U - (cutJet x n c).val U = (x^n).val U * (coord U).symm (u U)
      apply (coord U).injective
      rw [map_sub]
      exact (hq' U).symm
  rw [he]
  exact ((hp.inter hq).isCompact.image (continuous_fst.comp continuous_fst)).isClosed

def JetAxis {S : Type} [CommRing S] [Algebra D2 S] (f : D2 → S) : Prop :=
  ∀ (a : D2) (n : ℕ), ∃ (c : ℕ → D2) (u : S), f a-cutJet (f 1-1) n c = (f 1-1)^n*u

theorem has_jet {p : D2 → G2} (hc : Continuous p) (h : Powers (fun a => ge (p a))) :
    JetAxis (fun a => ge (p a)) := by
  intro a n
  have hr : DenseRange (Nat.cast : ℕ → D2) := PadicInt.denseRange_natCast
  refine hr.induction_on (p := fun t => ∃ c, (ge (p 1)-1)^n ∣ ge (p t) - cutJet (ge (p 1)-1) n c)
    a (jet_closed hc _ _) (fun m => ?_)
  have he : ge (p m) = ge (p 1)^m := power_nat h m
  rw [he]
  exact ⟨_,jet_nat _ _ _⟩

theorem jets_hor : JetAxis (fun a => ge (hor a)) :=
  has_jet (continuous_id.prodMk continuous_const) ge_hor
theorem jets_ver : JetAxis (fun a => ge (ver a)) :=
  has_jet (continuous_const.prodMk continuous_id) ge_ver

end PadicBalance

namespace PadicBalance
open OMA.S_mo_300445 TensorProduct

variable {S E : Type} [CommRing S] [Algebra D2 S] [CommRing E]

theorem jet_agreement (x : S) (n : ℕ) (c : ℕ → D2) (F : S ⊗[D2] S →+* E)
    (h : F (lf S x) = F (rt S x)) :
    F (lf S (cutJet x n c)) = F (rt S (cutJet x n c)) := by
  have hs : ∀ z : D2, lf S (algebraMap D2 S z) = rt S (algebraMap D2 S z) := by
    intro z
    exact ((Algebra.TensorProduct.includeLeft : S →ₐ[D2] S ⊗[D2] S).commutes z).trans
      ((Algebra.TensorProduct.includeRight : S →ₐ[D2] S ⊗[D2] S).commutes z).symm
  simp only [cutJet,Algebra.smul_def,map_sum,map_mul,map_pow,hs,h]

theorem eval_jet {f : D2 → S} (hf : Powers f) {a : D2} {u : S}
    {n : ℕ} {c : ℕ → D2}
    (hd : f a - cutJet (f 1-1) n c = (f 1-1)^n*u) (F : S ⊗[D2] S →+* E)
    (h : F (lf S (f 1)) = F (rt S (f 1))) :
    F (lf S (f 1-1))^n * F (bar f a u) = dip (F.comp (lf S)) (F.comp (rt S)) f a := by
  rw [dip_delta _ _ hf,bar,map_mul F,map_sub F]
  have hx : F (lf S (f 1-1)) = F (rt S (f 1-1)) := by
    simp only [map_sub,map_one,h]
  have hj := jet_agreement _ n c F hx
  have e : F (lf S (f 1-1))^n * (F (lf S u) - F (rt S u)) =
      F (lf S (f a)) - F (rt S (f a)) := by
    have hfa := sub_eq_iff_eq_add.mp hd
    rw [hfa]
    simp only [map_add,map_mul,map_pow,hx,hj]
    ring
  rw [← mul_assoc,e]
  rfl

theorem eval_jet_map {f : D2 → S} (hf : Powers f) {a : D2} {u : S}
    {n : ℕ} {c : ℕ → D2}
    (hd : f a - cutJet (f 1-1) (n+1) c = (f 1-1)^(n+1)*u)
    (ρ : S →+* Series2) (F : S ⊗[D2] S →+* E2)
    (hL : F.comp (lf S) = L2.comp ρ) (hR : F.comp (rt S) = R2.comp ρ)
    {v : Bool} (h : ρ (f 1) = 1 + vr v) :
    L2 (vr v)*(L2 (vr v)^n * F (bar f a u)) = dip L2 R2 (fun w => ρ (f w)) a := by
  have h₁ : ∀ s, F (lf S s) = L2 (ρ s) := DFunLike.congr_fun hL
  have h₂ : ∀ s, F (rt S s) = R2 (ρ s) := DFunLike.congr_fun hR
  have h₀ : F (lf S (f 1)) = F (rt S (f 1)) := by
    rw [h₁,h₂,h,map_add,map_add,map_one,map_one,agree]
  have he := eval_jet hf hd F h₀
  rw [hL,hR,h₁,map_sub,map_one,h,add_sub_cancel_left,pow_succ',mul_assoc] at he
  exact he

theorem grid_zero {x y B C D F : E}
    (ha : x*B-y*C = 0) (hb : x*D-y*F = 0)
    (hc : (1+x*B)^2 = 1) (hd : (1+x*D)^2 = 1) :
    let t := x*(B^2*F-D^2*C)
    2*t = 0 ∧ x*t = 0 ∧ y*t = 0 := by
  dsimp only
  refine ⟨balance_two ha hb hc hd,?_,?_⟩
  · linear_combination F*hc - C*hd - (2*F)*ha + (2*C)*hb
  · linear_combination D*hc - B*hd + x*D^2*ha - x*B^2*hb

noncomputable def grid_term (f g : D2 → S) (a b c d : D2) (i : ℕ) (u v w z : S) : S ⊗[D2] S :=
  lf S (f 1-1)^(i+1) * (bar f a u ^ 2 * bar g d z - bar f c w ^ 2 * bar g b v)

theorem grid_vanish (f g : D2 → S) (hf : Powers f) (hg : Powers g)
    (a b c d : D2) (i j : ℕ) (u v w z : S) {p q r s : ℕ → D2}
    (hu : f a-cutJet (f 1-1) (i+1) p = (f 1-1)^(i+1)*u)
    (hv : g b-cutJet (g 1-1) (j+1) q = (g 1-1)^(j+1)*v)
    (hw : f c-cutJet (f 1-1) (i+1) r = (f 1-1)^(i+1)*w)
    (hz : g d-cutJet (g 1-1) (j+1) s = (g 1-1)^(j+1)*z)
    (F : S ⊗[D2] S →+* E)
    (hb : Binds (F.comp (lf S)) (F.comp (rt S)) f g a b c d) :
    let t := F (grid_term f g a b c d i u v w z)
    2*t = 0 ∧ F (lf S (f 1-1))^(i+1)*t = 0 ∧ F (lf S (g 1-1))^(j+1)*t = 0 := by
  obtain ⟨h₁,h₂,ha,hc,hab,hcd⟩ := hb
  have hsq (i : D2) (hi : (F.comp (lf S)) (f (i+i)) = (F.comp (rt S)) (f (i+i))) :
      (1 + dip (F.comp (lf S)) (F.comp (rt S)) f i)^2 = 1 := by
    have he := (power_ratio (F.comp (lf S)) (F.comp (rt S)) hf).add i i
    rw [dip,add_sub_cancel,sq,← he,hi,← map_mul,power_inv hf,map_one]
  simp only [grid_term,map_mul F,map_sub F,map_pow F]
  apply grid_zero (y := F (lf S (g 1-1))^(j+1))
  · rw [eval_jet hf hu F h₁,eval_jet hg hv F h₂,dip_mixed _ _ hf hg,hab,sub_self,zero_mul]
  · rw [eval_jet hf hw F h₁,eval_jet hg hz F h₂,dip_mixed _ _ hf hg,hcd,sub_self,zero_mul]
  · rw [eval_jet hf hu F h₁]
    exact hsq _ ha
  · rw [eval_jet hf hw F h₁]
    exact hsq _ hc

end PadicBalance

namespace PadicBalance
open OMA.S_mo_300445 TensorProduct

variable {S E : Type} [CommRing S] [Algebra D2 S] [CommRing E]

theorem grid_factor (x y B C D F : E) (i j : ℕ) :
    x^i*y^j * (x^(i+1) * (B^2*F-D^2*C)) =
    x * ((x^i*B)^2 * (y^j*F)-(x^i*D)^2 * (y^j*C)) := by ring

set_option maxHeartbeats 620000 in
theorem grid_survives {f g : D2 → S} (hf : IntegralAxis f) (hg : IntegralAxis g)
    (jf : JetAxis f) (jg : JetAxis g) (ρ : S →+* Series2)
    (he : ρ (f 1) = 1 + vr false) (hk : ρ (g 1) = 1 + vr true) :
    ∃ (a b c d : D2) (I : Ideal E2) (P : S ⊗[D2] S →+* (E2 ⧸ I)),
      Avoid 0 c ∧ Avoid 0 d ∧ Avoid c a ∧ Avoid d b ∧
      Binds (P.comp (lf S)) (P.comp (rt S)) f g a b c d ∧
      ∀ i j : ℕ, ∃ z : S ⊗[D2] S,
        P (lf S (f 1-1))^i * P (lf S (g 1-1))^j * P z ≠ 0 ∧
        (∀ (U : Type) [CommRing U] (F : S ⊗[D2] S →+* U),
          Binds (F.comp (lf S)) (F.comp (rt S)) f g a b c d →
          2*F z = 0 ∧ F (lf S (f 1-1))^(i+1)*F z = 0 ∧
            F (lf S (g 1-1))^(j+1)*F z = 0) := by
  have hf' := reduce_axis hf ρ he
  have hg' := reduce_axis hg ρ hk
  obtain ⟨a,b,c,d,pc,pd,pa,pb,hn⟩ := exists_parameters hf' hg'
  obtain ⟨P,hL,hR⟩ := tensor_map_exists (L2.comp ρ) (R2.comp ρ)
    (agree_base _ _ (cp_map L2))
  let I := core (dip L2 R2 (fun i => ρ (f i))) (dip L2 R2 (fun i => ρ (g i))) a b c d
  let Q := Ideal.Quotient.mk I
  refine ⟨a,b,c,d,I,Q.comp P,pc,pd,pa,pb,?_,?_⟩
  · rw [RingHom.comp_assoc,RingHom.comp_assoc,hL,hR]
    have h := core_binds hf' hg' a b c d
    simp only [Binds,RingHom.comp_apply,map_mul] at h ⊢
    exact h
  intro i j
  obtain ⟨p,u,hu⟩ := jf a (i+1)
  obtain ⟨q,v,hv⟩ := jg b (j+1)
  obtain ⟨r,w,hw⟩ := jf c (i+1)
  obtain ⟨s,z,hz⟩ := jg d (j+1)
  refine ⟨grid_term f g a b c d i u v w z,?_,?_⟩
  · simp only [RingHom.comp_apply,← map_pow Q,← map_mul Q]
    apply mt Ideal.Quotient.eq_zero_iff_mem.mp
    have ex : P (lf S (f 1-1)) = L2 (vr false) := by
      change P.comp (lf S) _ = _
      rw [hL,RingHom.comp_apply,map_sub ρ,map_one,he,add_sub_cancel_left]
    have ey : P (lf S (g 1-1)) = L2 (vr true) := by
      change P.comp (lf S) _ = _
      rw [hL,RingHom.comp_apply,map_sub ρ,map_one,hk,add_sub_cancel_left]
    simp only [grid_term,map_mul P,map_sub P,map_pow P,ex,ey]
    rw [grid_factor]
    exact hn _ _ _ _ (eval_jet_map hf.law hu ρ P hL hR he)
      (eval_jet_map hg.law hv ρ P hL hR hk) (eval_jet_map hf.law hw ρ P hL hR he)
      (eval_jet_map hg.law hz ρ P hL hR hk)
  · intro U _ F h
    exact grid_vanish f g hf.law hg.law a b c d i j u v w z hu hv hw hz F h

theorem grid_shift {x z : E} {i j : ℕ} (h : x^(i+1)*z=0) (hij : i < j) :
    x^j*z=0 := by
  obtain ⟨v,hv⟩ := pow_dvd_pow x (show i+1 ≤ j from hij)
  rw [hv,mul_comm _ v,mul_assoc,h,mul_zero]

theorem grid_independent (x y : E) (z : (ℕ × ℕ) → E)
    (h : ∀ i j, x^i*y^j*z (i,j) ≠ 0)
    (hx : ∀ i j, x^(i+1)*z (i,j) = 0)
    (hy : ∀ i j, y^(j+1)*z (i,j) = 0)
    (s : Finset (ℕ × ℕ)) (hs : s.Nonempty) :
    ∑ t ∈ s, z t ≠ 0 := by
  obtain ⟨⟨i,j⟩,hm,hmax⟩ := s.exists_max_image (fun t => t.1 + t.2) hs
  intro he
  have eq := congrArg (fun u : E => x^i*y^j*u) he
  rw [mul_zero,Finset.mul_sum,Finset.sum_eq_single_of_mem (i,j) hm] at eq
  · exact h i j eq
  rintro ⟨a,b⟩ hab hn
  have hle : a+b ≤ i+j := hmax _ hab
  by_cases ha : a < i
  · rw [mul_comm (x^i),mul_assoc,grid_shift (hx a b) ha,mul_zero]
  have hb : b < j := by
    by_contra hbj
    exact hn (Prod.ext (show a=i by omega) (show b=j by omega))
  rw [mul_assoc,grid_shift (hy a b) hb,mul_zero]

end PadicBalance

namespace PadicBalance
open OMA.S_mo_300445 TensorProduct

theorem remove_even {S E : Type} [CommRing S] [CommRing E]
    (P : S →+* E) (h : (2 : E) = 0) (w : S)
    (s : Finset (ℕ × ℕ)) (z : ℕ × ℕ → S)
    (he : P ((∑ t ∈ s, z t) - (2 : ℕ) • w) = 0) : ∑ t ∈ s, P (z t) = 0 := by
  rw [map_sub,map_sum,two_smul,map_add,← two_mul,h,zero_mul,sub_zero] at he
  exact he

/- Countably many independent elements of order two. Even after reducing the
balanced quotient modulo two no nonempty finite subsum vanishes. -/
set_option maxHeartbeats 720000 in
set_option synthInstance.maxSize 512 in
theorem rank_six_grid :
    ∃ (Γ : Subgroup G2) (_ : Group.FG Γ), Dense (Γ : Set G2) ∧
      Nonempty (Zsix ≃* Γ) ∧
      ∃ z : ℕ × ℕ → ST,
        (∀ t, (2 : ℕ) • z t ∈ balancedRelations D2 Γ) ∧
        ∀ s : Finset (ℕ × ℕ), s.Nonempty → ∀ w : ST,
          (∑ t ∈ s, z t) - (2 : ℕ) • w ∉ balancedRelations D2 Γ := by
  obtain ⟨a,b,c,d,I,P,pc,pd,pa,pb,hb,hs⟩ :=
    grid_survives int_hor int_ver jets_hor jets_ver rho rho_hor rho_ver
  choose u hu using hs
  let z : ℕ × ℕ → ST := fun t => u t.1 t.2
  let x := P (lf S2 (ge (hor 1)-1))
  let y := P (lf S2 (ge (ver 1)-1))
  refine ⟨gamma a b c d,gamma_fg a b c d,gamma_dense a b c d,
    gamma_rank pc pd pa pb,z,?_,?_⟩
  · rintro ⟨i,j⟩
    apply inside_le
    apply two_inside _ _ (inside_binds a b c d)
    intro U _ F h
    exact ((hu i j).2 U F h).1
  intro s hs w hw
  have he := vanish_bal (T := E2 ⧸ I) (a := a) (b := b) (c := c) (d := d) P hb hw
  have hz : (2 : E2 ⧸ I) = 0 := by
    simpa only [map_ofNat,map_zero] using congrArg (Ideal.Quotient.mk I) (cp_map L2)
  have hn := remove_even (S := ST) (E := E2 ⧸ I) P hz w s z he
  exact grid_independent (E := E2 ⧸ I) x y (fun t => P (z t))
    (fun i j => (hu i j).1)
    (fun i j => ((hu i j).2 (E2 ⧸ I) P hb).2.1)
    (fun i j => ((hu i j).2 (E2 ⧸ I) P hb).2.2)
    s hs hn

/-- The independent-family statement of the release, with the rank datum forgotten. -/
theorem infinite_binary_torsion :
    ∃ (Γ : Subgroup G2) (_ : Group.FG Γ), Dense (Γ : Set G2) ∧
      ∃ z : ℕ × ℕ → ST,
        (∀ t, (2 : ℕ) • z t ∈ balancedRelations D2 Γ) ∧
        ∀ s : Finset (ℕ × ℕ), s.Nonempty → ∀ w : ST,
          (∑ t ∈ s, z t) - (2 : ℕ) • w ∉ balancedRelations D2 Γ := by
  obtain ⟨Γ,hfg,hd,_,hz⟩ := rank_six_grid
  exact ⟨Γ,hfg,hd,hz⟩

end PadicBalance
