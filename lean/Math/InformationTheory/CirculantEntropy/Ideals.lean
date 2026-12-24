module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.InformationTheory.CirculantEntropy.Packing

-- Adapted and reorganized for Lean 4.35.0. See NOTICE for attribution.

@[expose] public section

noncomputable section
namespace CountIdeals
open Pack SmallMass Real Finset Ideal UniqueFactorizationMonoid
open scoped Classical BigOperators
variable {O : Type} [CommRing O] [IsDedekindDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] [CharZero O]
def cost (I : Ideal O) : ℝ := (absNorm I:ℝ)⁻¹^3
omit [Module.Free ℤ O] [Module.Finite ℤ O] in
theorem cost_nn (I : Ideal O) : 0 ≤ cost I := by unfold cost;positivity
theorem norm_pos {I : Ideal O} (h : I≠0) : 0 < absNorm I :=
  Nat.pos_iff_ne_zero.mpr (fun he => h (Ideal.absNorm_eq_zero_iff.mp he))
theorem big {I : Ideal O} (h : Prime I) : 1 < absNorm I := by
  have hn := norm_pos h.ne_zero
  have he : absNorm I≠1 := fun he => h.not_isUnit (Ideal.isUnit_iff.mpr (Ideal.absNorm_eq_one_iff.mp he))
  omega
theorem cost_small {I : Ideal O} (h : Prime I) : cost I ≤ 1/2 := by
  have hn : (2:ℝ) ≤ absNorm I := by exact_mod_cast big h
  have hp : (0:ℝ) < absNorm I := by linarith
  rw [cost,inv_pow,←one_div]
  exact one_div_le_one_div_of_le (by norm_num) (hn.trans (le_self_pow₀ (by linarith) (by decide)))
omit [Module.Free ℤ O] [Module.Finite ℤ O] in
theorem cost_mul (I J : Ideal O) : cost (I*J)=cost I*cost J := by
  simp [cost,mul_pow,mul_comm]

theorem prime_card {s : Finset (Ideal O)} (hs : ∀ I ∈ s,Prime I)
    {n : ℕ} (hn : 1 < n) (he : ∀ I ∈ s,absNorm I=n) :
    s.card ≤ Module.finrank ℤ O := by
  have hd := prod_primes_dvd (Ideal.span {(n:O)}) hs (by
    intro I hi
    rw [Ideal.dvd_iff_le,Ideal.span_singleton_le_iff_mem]
    exact (he I hi) ▸ Ideal.absNorm_mem I)
  have hm := map_dvd absNorm hd
  rw [map_prod,prod_congr rfl he,prod_const,Ideal.absNorm_span_natCast] at hm
  exact (Nat.pow_le_pow_iff_right hn).mp (Nat.le_of_dvd (by positivity) hm)

theorem prime_cost (s : Finset (Ideal O)) (hs : ∀ I ∈ s,Prime I) :
    ∑ I ∈ s,cost I ≤ (Module.finrank ℤ O:ℝ) := by
  let g (I : Ideal O) := absNorm I - 2
  let b := s.sup g+1
  have hb : ∀ I ∈ s,g I ∈ range b := fun I hi => mem_range.mpr (Nat.lt_succ_of_le (le_sup hi))
  let f (n : ℕ) := -((n:ℝ)+1)⁻¹
  rw [←sum_fiberwise_of_maps_to hb]
  calc
    _ ≤ ∑ i ∈ range b,(Module.finrank ℤ O:ℝ)*(f (i+1)-f i) := by
      apply sum_le_sum
      intro i _
      let t := s.filter (fun I => g I=i)
      have he (I : Ideal O) (hi : I ∈ t) : absNorm I=i+2 := by
        obtain ⟨hi,hg⟩ := mem_filter.mp hi
        have := big (hs I hi)
        unfold g at hg
        omega
      have ht := prime_card (s:=t) (fun I hi => hs I (mem_filter.mp hi).1) (by omega) he
      have hi : ((i:ℝ)+2)⁻¹^3 ≤ f (i+1)-f i := by
        simp only [f,Nat.cast_add,Nat.cast_one,show (i:ℝ)+1+1=i+2 by ring]
        field_simp
        nlinarith [Nat.cast_nonneg (α:=ℝ) i]
      have hk (I) (hI : I ∈ t) : cost I=((i:ℝ)+2)⁻¹^3 := by simp [cost,he I hI]
      rw [sum_congr rfl hk,sum_const,nsmul_eq_mul]
      exact mul_le_mul (by exact_mod_cast ht) hi (by positivity) (by positivity)
    _ ≤ _ := by
      rw [←mul_sum,sum_range_sub]
      apply mul_le_of_le_one_right (by positivity)
      simp [f]
      positivity

theorem factor_bound (s P : Finset (Ideal O))
    (hn : ∀ I ∈ s,I≠0) (hd : ∀ I ∈ s,∀ J, J ∣ I → J ∈ s)
    (hp : ∀ I ∈ P,Prime I)
    (hall : ∀ I ∈ s, ∀ p,Prime p → p ∣ I → p ∈ P) :
    ∑ I ∈ s,cost I ≤ exp (2*∑ p ∈ P,cost p) := by
  induction P using Finset.induction_on generalizing s with
  | empty =>
    have he : s ⊆ {1} := by
      intro I hi
      by_cases h : IsUnit I
      · exact mem_singleton.mpr ((Ideal.isUnit_iff.mp h).trans Ideal.one_eq_top.symm)
      obtain ⟨p,hp,hpi⟩ := WfDvdMonoid.exists_irreducible_factor h (hn I hi)
      exact (notMem_empty p (hall I hi p (UniqueFactorizationMonoid.irreducible_iff_prime.mp hp) hpi)).elim
    apply (sum_le_sum_of_subset_of_nonneg he (fun i _ _ => cost_nn i)).trans
    simp [cost]
  | @insert p P hpo ih =>
    have ph := hp p (mem_insert_self _ _)
    let s' := s.filter (fun I => ¬p ∣ I)
    have hh : ∑ I ∈ s',cost I ≤ exp (2*∑ q ∈ P,cost q) := by
      refine ih s' (fun I hi => hn I (mem_filter.mp hi).1) ?_
        (fun q hq => hp q (mem_insert_of_mem hq)) ?_
      · intro I hi J hj
        obtain ⟨hi,he⟩ := mem_filter.mp hi
        exact mem_filter.mpr ⟨hd I hi J hj, fun h => he (h.trans hj)⟩
      intro I hi q hq hqi
      obtain ⟨hi,he⟩ := mem_filter.mp hi
      exact (mem_insert.mp (hall I hi q hq hqi)).resolve_left fun h => he (h ▸ hqi)
    have hs : s.filter (fun I => p ∣ I) ⊆ s.image (p*·) := by
      intro I hi
      obtain ⟨hi,J,hj⟩ := mem_filter.mp hi
      exact mem_image.mpr ⟨J,hd _ hi _ (by rw [hj];exact dvd_mul_left _ _),hj.symm⟩
    have h₁ := sum_le_sum_of_subset_of_nonneg (f:=cost) hs (fun i _ _ => cost_nn i)
    rw [sum_image (fun _ _ _ _ h => mul_left_cancel₀ ph.ne_zero h)] at h₁
    simp_rw [cost_mul,←mul_sum] at h₁
    let C := exp (2*∑ q ∈ P,cost q)
    have he : (1-cost p)*(∑ i ∈ s,cost i) ≤ C := by
      have hv := sum_filter_add_sum_filter_not s (fun I => p ∣ I) cost
      change _+∑ i ∈ s',cost i=_ at hv
      unfold C;linarith
    rw [sum_insert hpo,mul_add,exp_add]
    have h₀ := cost_small ph
    apply le_trans _ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2*cost p)) (exp_pos _).le)
    apply (mul_le_mul_iff_right₀ (by linarith : 0 < 1-cost p)).mp
    apply he.trans
    rw [←mul_assoc]
    exact le_mul_of_one_le_left (exp_pos _).le (by nlinarith [cost_nn p])

theorem bound (t : Finset (Ideal O)) (hn : ∀ I ∈ t,I≠0) :
    ∑ I ∈ t,cost I ≤ exp (2*(Module.finrank ℤ O:ℝ)) := by
  let b := t.sup (fun I => absNorm I)
  let s := (Ideal.finite_setOfPred_absNorm_le (S:=O) b).toFinset.erase 0
  have he (I : Ideal O) : I ∈ s ↔ I≠0 ∧ absNorm I ≤ b := by simp [s]
  have hs : t ⊆ s := fun I hi => (he I).mpr ⟨hn I hi,le_sup (f:=fun I => absNorm I) hi⟩
  have hd (I : Ideal O) (h : I ∈ s) (J) (hj : J ∣ I) : J ∈ s := by
    obtain ⟨hi,hh⟩ := (he I).mp h
    exact (he J).mpr ⟨ne_zero_of_dvd_ne_zero hi hj,(Nat.le_of_dvd (norm_pos hi) (map_dvd absNorm hj)).trans hh⟩
  let P := s.filter Prime
  have hp (p : Ideal O) (h : p ∈ P) := (mem_filter.mp h).2
  apply (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => cost_nn i)).trans
  apply (factor_bound s P (fun i hi => ((he _).mp hi).1) hd hp
    (fun I hi p hh hdv => mem_filter.mpr ⟨hd I hi p hdv,hh⟩)).trans
  exact Real.exp_le_exp.mpr (by linarith [prime_cost P hp])

theorem finite_q {I : Ideal O} (hi : I≠0) : Finite (O ⧸ I) :=
  Nat.finite_of_card_ne_zero (norm_pos hi).ne'

def rep (I : Ideal O) : O ⧸ I → O := Function.surjInv Ideal.Quotient.mk_surjective
omit [IsDedekindDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] [CharZero O] in
@[simp] theorem rep_mk (I : Ideal O) (x : O ⧸ I) : Ideal.Quotient.mk I (rep I x)=x :=
  Function.surjInv_eq _ _
omit [IsDedekindDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] [CharZero O] in
theorem rep_sep {I : Ideal O} {x y : O ⧸ I} (h : rep I x-rep I y ∈ I) : x=y := by
  simpa using Ideal.Quotient.eq.mpr h

theorem denom_count {ι : Type} (s : Finset ι) {I : Ideal O} (hi : I ≠ 0)
    {d : O} (hd : d ∈ I) (hdn : d≠0)
    (f : ι → O) (hm : ∀ i ∈ s,∀ a ∈ I,d ∣ f i*a)
    (hp : ∀ i ∈ s,∀ j ∈ s,d ∣ f i-f j → i=j) : s.card ≤ absNorm I := by
  let D := Ideal.span {d}
  have hn : D≠0 := by simpa [D,Ideal.zero_eq_bot] using hdn
  obtain ⟨J,hj⟩ := Ideal.dvd_iff_le.mpr (show D ≤ I from (Ideal.span_singleton_le_iff_mem I).mpr hd)
  have hjn : J≠0 := fun h => hn (by rw [hj,h,mul_zero])
  have hle : D ≤ J := by rw [hj];exact Ideal.mul_le_right
  have hf (i) (h : i ∈ s) : f i ∈ J := by
    rw [←Ideal.span_singleton_le_iff_mem,←Ideal.dvd_iff_le,←mul_dvd_mul_iff_left hi,←hj,
      Ideal.dvd_iff_le,mul_comm,Ideal.span_singleton_mul_le_iff]
    exact fun a ha => Ideal.mem_span_singleton.mpr (hm i h a ha)
  let g (z : s × (O ⧸ J)) := Ideal.Quotient.mk D (f z.1.val+rep J z.2)
  have hg : Function.Injective g := by
    rintro ⟨⟨i,hi⟩,x⟩ ⟨⟨j,hj⟩,y⟩ h
    have hh : f i+rep J x-(f j+rep J y) ∈ D := Ideal.Quotient.eq.mp h
    rw [add_sub_add_comm] at hh
    have he : x=y := rep_sep ((J.add_mem_iff_right (J.sub_mem (hf i hi) (hf j hj))).mp (hle hh))
    subst y
    rw [sub_self,add_zero] at hh
    have he := hp i hi j hj (Ideal.mem_span_singleton.mp hh)
    subst j;rfl
  let := finite_q hn
  let := finite_q hjn
  have h := Nat.card_le_card_of_injective _ hg
  rw [Nat.card_prod,Nat.card_eq_fintype_card,Fintype.card_coe] at h
  change s.card*absNorm J ≤ absNorm D at h
  rw [hj,map_mul] at h
  exact Nat.le_of_mul_le_mul_right h (norm_pos hjn)

-- Arithmetic of the power basis, invariant subspaces, and the exceptional set.
end CountIdeals
end
