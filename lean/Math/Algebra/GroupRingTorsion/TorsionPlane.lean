module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Algebra.GroupRingTorsion.TorsionSpec

@[expose] public section

open scoped TensorProduct

-- Problem: Torsion in a tensor product over a group ring
-- Upstream statement at lefttosolve2/open-math-agents, statements/mo-300445.lean
-- Credit: @yxchen-leo
-- Model: gpt-6.3-astra
-- Adapted imports and target name in the standalone project. Here we also port
-- to Lean 4.35 and exclude countably many integral dependencies in find_picks.

/-!
The answer is negative. Take G to be the additive group of two copies of the
2-adic integers. In addition to the coordinate vectors take (2a,0), (2c,0),
(a,-b), (c,-d). The choices are made by excluding countably many parameters
at a time. No assertion about flatness of the completed group algebra over
the full discrete group ring is used.

Let the ratios of the two copies of the four pure characters, minus one,
be xB, yC, xD, yF. In the balanced quotient xB = yC and xD = yF, and
1+xB and 1+xD square to one. The witness is x(B^2 F - D^2 C). The proof
that twice this element vanishes is a polynomial identity. For nonvanishing
reduce coefficients modulo two, retaining only finite sums of tensors.
Any equality to zero would force the coefficient of x^N y^N in (xy)^N
to vanish. See balance_nonzero, exists_parameters, core_survives and witness.
-/

-- 1. Cancellation after inverting one element
namespace PadicBalance
variable {E : Type} [CommRing E]

def aug (I : Ideal E) (a : E) : Ideal E := Ideal.span {a} ⊔ I

theorem aug_mem (I : Ideal E) (a : E) : a ∈ aug I a :=
  (show Ideal.span {a} ≤ aug I a from le_sup_left) (Ideal.subset_span (by simp))

theorem aug_le {I J : Ideal E} {a : E} : aug I a ≤ J ↔ a ∈ J ∧ I ≤ J := by
  rw [aug, sup_le_iff, Ideal.span_singleton_le_iff_mem]

theorem le_aug (I : Ideal E) (a : E) : I ≤ aug I a := le_sup_right

theorem aug_swap (I : Ideal E) (a b : E) : aug (aug I a) b = aug (aug I b) a := by
  unfold aug
  rw [sup_left_comm]

theorem aug_split {I : Ideal E} {a z : E} (h : z ∈ aug I a) :
    ∃ u : E, z - u * a ∈ I := by
  obtain ⟨s, hs, t, ht, he⟩ := Submodule.mem_sup.mp h
  obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton'.mp hs
  exact ⟨u, by rw [← he, add_sub_cancel_left]; exact ht⟩

theorem aug_join {I : Ideal E} {a z : E} (u : E) (h : z - u * a ∈ I) :
    z ∈ aug I a := by
  simpa only [sub_add_cancel] using
    (aug I a).add_mem (le_aug I a h) ((aug I a).mul_mem_left u (aug_mem I a))

def Canc (t : E) (I : Ideal E) (d : E) : Prop :=
  ∀ z : E, d * z ∈ I → ∃ n : ℕ, t ^ n * z ∈ I

theorem canc_swap {t a b : E} {I : Ideal E} (ha : Canc t I a)
    (hb : Canc t (aug I a) b) : Canc t (aug I b) a := by
  intro z hz
  obtain ⟨u, hu⟩ := aug_split hz
  have hz' : b * u ∈ aug I a := by
    refine aug_join z ?_
    convert I.neg_mem hu using 1
    ring
  obtain ⟨n, hn⟩ := hb u hz'
  obtain ⟨v, hv⟩ := aug_split hn
  have hd : a * (t^n*z - v*b) ∈ I := by
    convert I.add_mem (I.mul_mem_left (t^n) hu) (I.mul_mem_left b hv) using 1
    ring
  obtain ⟨m, hm⟩ := ha _ hd
  refine ⟨m+n, aug_join (t^m*v) ?_⟩
  convert hm using 1
  rw [pow_add]
  ring

theorem aug_eq {d e : E} {I : Ideal E} (h : d - e ∈ I) : aug I d = aug I e := by
  apply le_antisymm
  · exact aug_le.mpr ⟨aug_join 1 (by simpa using h), le_aug _ _⟩
  · exact aug_le.mpr ⟨aug_join 1 (by simpa using I.neg_mem h), le_aug _ _⟩

theorem canc_eq {t d e : E} {I : Ideal E} (h : d - e ∈ I) (hd : Canc t I d) :
    Canc t I e := by
  intro z hz
  apply hd
  simpa only [sub_mul, sub_add_cancel] using I.add_mem (I.mul_mem_right z h) hz

theorem aug_mul_unit (I : Ideal E) (d : E) {u : E} (h : IsUnit u) :
    aug I (d*u) = aug I d := by
  rw [aug, aug, Ideal.span_singleton_mul_right_unit h]

theorem canc_mul_unit {t d u : E} {I : Ideal E} (h : IsUnit u) (hd : Canc t I d) :
    Canc t I (d*u) := by
  intro z hz
  obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp h
  apply hd
  have eq : v * (d * u * z) = d * z := by
    calc
      _ = (u*v) * (d*z) := by ring
      _ = _ := by rw [hv, one_mul]
  exact eq ▸ I.mul_mem_left v hz

theorem longer {z t : E} {a b : ℕ} {I : Ideal E} (h : t ^ a * z ∈ I) (hab : a ≤ b) :
    t ^ b * z ∈ I := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [Nat.add_comm, pow_add, mul_assoc]
  exact I.mul_mem_left _ h

theorem cut2 {a b z : E} (hz : z ∈ aug (aug ⊥ a) b) :
    ∃ u v : E, z = u*b + v*a := by
  obtain ⟨u, hu⟩ := aug_split hz
  obtain ⟨v, hv⟩ := aug_split hu
  have hh : z - u*b - v*a = 0 := hv
  exact ⟨u,v,by linear_combination hh⟩

theorem cut3 {a b c z : E} (hz : z ∈ aug (aug (aug ⊥ a) b) c) :
    ∃ u v w : E, z = u*c + v*b + w*a := by
  obtain ⟨u, hu⟩ := aug_split hz
  obtain ⟨v,w,hw⟩ := cut2 hu
  exact ⟨u,v,w,by linear_combination hw⟩

end PadicBalance

-- 2. Two eliminations and a coefficient obstruction
namespace PadicBalance
variable {E A : Type} [CommRing E] [CommRing A]

def trio (H a b : E) : Ideal E := aug (aug (aug ⊥ H) a) b

theorem basic_trio (H a b : E) :
    H ∈ trio H a b ∧ a ∈ trio H a b ∧ b ∈ trio H a b :=
  ⟨le_aug _ _ <| le_aug _ _ <| aug_mem _ _, le_aug _ _ <| aug_mem _ _, aug_mem _ _⟩

theorem step1 {x y B C D F v : E} (I : Ideal E)
    (h : x * (B^2*F-D^2*C) - v*(x*B)^2 ∈ I)
    (hH : (x*D)^2 ∈ I) (ha : x*B-y*C ∈ I) (hb : x*D-y*F ∈ I) :
    (x*B)^2*(x*v-F) ∈ I ∧ (x*B)^2*(y*v-D) ∈ I := by
  constructor
  · convert I.sub_mem (I.mul_mem_left (-x) h) (I.mul_mem_left C hH) using 1
    ring
  · have h₁ := I.sub_mem (I.mul_mem_left (-y) h) (I.mul_mem_left B hH)
    have h₂ := I.sub_mem (I.mul_mem_left (x*D^2) ha) (I.mul_mem_left (x*B^2) hb)
    convert I.add_mem h₁ h₂ using 1
    ring

theorem extract {x y B C D F : E}
    (hr : Canc (x*y) (trio ((x*D)^2) (x*B-y*C) (x*D-y*F)) ((x*B)^2))
    (ht : x * (B^2*F-D^2*C) ∈
      aug (trio ((x*D)^2) (x*B-y*C) (x*D-y*F)) ((x*B)^2)) :
    ∃ (v : E) (N : ℕ) (U V Q W Z P : E),
    (x*y)^N * (x*v-F) = U*(x*D-y*F) + V*(x*B-y*C) + Q*(x*D)^2 ∧
    (x*y)^N * (y*v-D) = W*(x*D-y*F) + Z*(x*B-y*C) + P*(x*D)^2 := by
  obtain ⟨v,hv⟩ := aug_split ht
  obtain ⟨hH,ha,hb⟩ := basic_trio ((x*D)^2) (x*B-y*C) (x*D-y*F)
  obtain ⟨h₁,h₂⟩ := step1 _ hv hH ha hb
  obtain ⟨n,hn⟩ := hr _ h₁
  obtain ⟨m,hm⟩ := hr _ h₂
  obtain ⟨U,V,Q,hq⟩ := cut3 (longer hn (Nat.le_add_right n m))
  obtain ⟨W,Z,P,hp⟩ := cut3 (longer hm (Nat.le_add_left m n))
  exact ⟨v,n+m,U,V,Q,W,Z,P,hq,hp⟩

theorem residue_axis (μ : E →+* A) {d e a b U V Q L H J : E} {N : ℕ}
    (h : (d*e)^N * L = U*b + V*a + Q*H)
    (hH : e^N ∣ H - J*b) (hJ : μ J = 0) (ha : μ a = 0)
    (hr : Canc d (aug (aug ⊥ (e^N)) a) b) :
    ∃ n : ℕ, μ e ^ N ∣ μ d ^ n * μ U := by
  let I := aug (aug (⊥ : Ideal E) (e^N)) a
  have he : e^N ∈ I := le_aug _ _ (aug_mem _ _)
  have h₁ : (d*e)^N * L ∈ I := by
    rw [mul_pow]
    exact I.mul_mem_right L (I.mul_mem_left _ he)
  have h₂ := I.add_mem (I.mul_mem_left V (aug_mem _ a)) (I.mul_mem_left Q (I.mem_of_dvd hH he))
  let z := U + Q*J
  have hh : b*z ∈ I := by
    convert I.sub_mem h₁ h₂ using 1
    rw [h]
    dsimp only [z]
    ring
  obtain ⟨n,hn⟩ := hr z hh
  obtain ⟨v,w,hw⟩ := cut2 hn
  have hk := congrArg μ hw
  simp only [z,map_add,map_mul,map_pow,ha,hJ,mul_zero,add_zero,zero_add] at hk
  exact ⟨n,μ w, by rw [hk,mul_comm]⟩
theorem residue_off (μ : E →+* A) {x y v D F a H U V Q W Z P : E} {N : ℕ}
    (ha : μ a = 0) (hH : μ H = 0)
    (hr : Canc (x*y) (aug (aug ⊥ H) a) (x*D-y*F))
    (h₁ : (x*y)^N * (x*v-F) = U*(x*D-y*F) + V*a + Q*H)
    (h₂ : (x*y)^N * (y*v-D) = W*(x*D-y*F) + Z*a + P*H) :
    ∃ k : ℕ, (μ x * μ y)^k * μ y * μ U -
      (μ x * μ y)^k * μ x * μ W = (μ x * μ y)^k * (μ x * μ y)^N := by
  let I := aug (aug (⊥ : Ideal E) H) a
  have hz : (x*D-y*F) * (y*U - x*W - (x*y)^N) ∈ I := by
    have hj := I.add_mem (I.mul_mem_left (x*Z-y*V) (aug_mem _ a))
      (I.mul_mem_left (x*P-y*Q) (le_aug _ _ (aug_mem _ _)))
    convert hj using 1
    linear_combination x*h₂ - y*h₁
  obtain ⟨k,hk⟩ := hr _ hz
  obtain ⟨s,t,ht⟩ := cut2 hk
  have he := congrArg μ ht
  simp only [map_mul,map_pow,map_sub,map_add,ha,hH,mul_zero,add_zero] at he
  exact ⟨k,by linear_combination he⟩

def Gap (x y : A) : Prop :=
  ∀ (N : ℕ) (u v : A), (x*y)^N ≠ y^(N+1)*u - x^(N+1)*v

theorem residue_gap {x y U W : A} {N : ℕ} (g : Gap x y)
    (hx : ∃ n : ℕ, y^N ∣ x^n * U)
    (hy : ∃ m : ℕ, x^N ∣ y^m * W)
    (hk : ∃ k : ℕ, (x*y)^k * y * U - (x*y)^k * x * W = (x*y)^k * (x*y)^N) :
    False := by
  obtain ⟨n,u,hu⟩ := hx
  obtain ⟨m,w,hw⟩ := hy
  obtain ⟨k,h⟩ := hk
  apply g (N+n+m+k) (x^(m+k)*u) (y^(n+k)*w)
  simp only [mul_pow,pow_add,pow_one] at h ⊢
  linear_combination -(x^n*y^n*x^m*y^m)*h +
    (x^m*x^k*y^n*y^m*y^k*y)*hu - (x^n*x^m*x^k*x*y^n*y^k)*hw

theorem balance_nonzero (μ : E →+* A) (x y B C D F : E)
    (g : Gap (μ x) (μ y))
    (ha : μ (x*B-y*C) = 0) (hd : μ (x*D) = 0)
    (hdn : ∀ n : ℕ, x^n ∣ x*D) (hfn : ∀ n : ℕ, y^n ∣ y*F)
    (h₁ : Canc (x*y) (trio ((x*D)^2) (x*B-y*C) (x*D-y*F)) ((x*B)^2))
    (h₂ : Canc (x*y) (aug (aug ⊥ ((x*D)^2)) (x*B-y*C)) (x*D-y*F))
    (h₃ : ∀ n : ℕ, Canc x (aug (aug ⊥ (y^n)) (x*B-y*C)) (x*D-y*F))
    (h₄ : ∀ n : ℕ, Canc y (aug (aug ⊥ (x^n)) (x*B-y*C)) (x*D-y*F)) :
    x * (B^2*F-D^2*C) ∉ aug (trio ((x*D)^2) (x*B-y*C) (x*D-y*F)) ((x*B)^2) := by
  intro ht
  obtain ⟨v,N,U,V,Q,W,Z,P,hx,hy⟩ := extract h₁ ht
  have hu : y^N ∣ (x*D)^2 - x*D*(x*D-y*F) := by
    rw [show (x*D)^2 - x*D*(x*D-y*F) = x*D*(y*F) by ring]
    exact dvd_mul_of_dvd_right (hfn N) _
  have hw : x^N ∣ (x*D)^2 - 0*(x*D-y*F) := by
    rw [zero_mul,sub_zero,sq]
    exact dvd_mul_of_dvd_left (hdn N) _
  have ht' := residue_off μ ha (by rw [map_pow,hd,zero_pow (by decide)]) h₂ hx hy
  rw [mul_comm x y] at hy
  exact residue_gap g (residue_axis μ hx hu hd ha (h₃ N))
    (residue_axis μ hy hw (map_zero _) ha (h₄ N)) ht'

theorem balance_two {x y B C D F : E}
    (ha : x*B-y*C = 0) (hb : x*D-y*F = 0)
    (hc : (1+x*B)^2 = 1) (hd : (1+x*D)^2 = 1) :
    2*(x*(B^2*F-D^2*C)) = 0 := by
  have hx : x*(x*(B^2*F-D^2*C)) = 0 := by
    linear_combination F*hc - C*hd - (2*F)*ha + (2*C)*hb
  have hk : (2+x*B)*(x*(B^2*F-D^2*C)) = 0 := by
    linear_combination (F*(B-D))*hc + ((2+x*B)*D*F)*ha - ((2+x*B)*D*C)*hb
  linear_combination hk - B*hx

end PadicBalance

-- 3. Finiteness of separated eigenvalues and transport of linear relations
namespace PadicBalance
variable {A E ι : Type} [CommRing A] [CommRing E]

theorem finite_span {V : Type} [AddCommGroup V] [Module A V] [IsNoetherian A V] (v : ι → V) :
    ∃ s : Finset ι, ∀ i, v i ∈ Submodule.span A (v '' (s : Set ι)) := by
  classical
  obtain ⟨S,hS,h⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := A)
    (Set.range v)).mp ((isNoetherian_def.mp inferInstance) _)
  have h' : ∀ t : S, ∃ i, v i = t.val := fun t => hS t.property
  choose g hg using h'
  refine ⟨Finset.univ.image g,fun i => ?_⟩
  have hv : v i ∈ Submodule.span A (Set.range v) := Submodule.subset_span (Set.mem_range_self i)
  rw [h] at hv
  refine Submodule.span_mono ?_ hv
  intro t ht
  exact ⟨g ⟨t,ht⟩, Finset.mem_image.mpr ⟨⟨t,ht⟩,Finset.mem_univ _,rfl⟩, hg _⟩

theorem finite_eigen {V : Type} [AddCommGroup V] [Module A V] [IsNoetherian A V]
    (ℓ : A →+* E) (t : E) (v : ι → V) (f g : ι → E) (φ : ι → V → E)
    (sa : ∀ i a b, φ i (a+b) = φ i a + φ i b)
    (sm : ∀ i (c : A) a, φ i (c • a) = ℓ c * φ i a)
    (sep : ∀ i j, i ≠ j → ∃ n : ℕ, f i - f j ∣ t^n)
    (eig : ∀ i j, (g i - f j) * φ i (v j) = 0)
    (nz : ∀ i (n : ℕ), t^n * φ i (v i) ≠ 0) :
    Finite ι := by
  classical
  obtain ⟨s,hs⟩ := finite_span (A := A) v
  refine Set.finite_univ_iff.mp (s.finite_toSet.subset (fun i _ => ?_))
  by_contra hi
  change i ∉ s at hi
  let p := ∏ j ∈ s, (g i - f j)
  have hkill : p * φ i (v i) = 0 := by
    suffices ∀ z ∈ Submodule.span A (v '' (s : Set ι)), p * φ i z = 0 from this (v i) (hs i)
    intro z hz
    induction hz using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨j,hj,rfl⟩ := ha
      have hd : g i - f j ∣ p := Finset.dvd_prod_of_mem _ hj
      obtain ⟨r,hr⟩ := hd
      rw [hr,mul_comm (g i - f j),mul_assoc,eig,mul_zero]
    | zero =>
      have := sm i 0 (0 : V)
      simp only [zero_smul,map_zero,zero_mul] at this
      rw [this,mul_zero]
    | add a b _ _ ia ib => rw [sa,mul_add,ia,ib,zero_add]
    | smul c a _ ia =>
      rw [sm,mul_left_comm,ia,mul_zero]
  have q : ∀ d : Finset ι, i ∉ d →
      (∏ j ∈ d, (g i - f j)) * φ i (v i) = 0 →
        ∃ n : ℕ, t^n * φ i (v i) = 0 := by
    intro d
    suffices h : ∀ s' : Finset ι, i ∉ s' → ∀ n : ℕ,
        (∏ j ∈ s', (g i - f j)) * (t^n * φ i (v i)) = 0 →
          ∃ m : ℕ, t^m * φ i (v i) = 0 by
      exact fun hd hk => h d hd 0 (by simpa using hk)
    intro s'
    induction s' using Finset.induction_on with
    | empty => exact fun _ n hn => ⟨n,by simpa using hn⟩
    | @insert a u hu ih =>
      intro hnot n hh
      rw [Finset.mem_insert,not_or] at hnot
      rw [Finset.prod_insert hu] at hh
      obtain ⟨m,c,hc⟩ := sep i a hnot.1
      apply ih hnot.2 (m+n)
      rw [pow_add,hc]
      linear_combination c*hh - (c*(∏ j ∈ u, (g i - f j))*t^n)*(eig i i)
  obtain ⟨n,hn⟩ := q s hi hkill
  exact nz i n hn

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [Fintype ι]

def sigOf (K : Type) [Field K] [Module K V] (u : ι → V) : Set (ι → K) :=
  LinearMap.ker (Fintype.linearCombination K u)

theorem relay {u v : ι → V} (h : sigOf K u = sigOf K v) :
    ∃ T : V →ₗ[K] V, ∀ i, T (u i) = v i := by
  classical
  let U := Fintype.linearCombination K u
  let W := Fintype.linearCombination K v
  have he : LinearMap.ker U ≤ LinearMap.ker W := by
    intro z hz
    change z ∈ sigOf K v
    rwa [← h]
  let L := (LinearMap.ker U).liftQ W he
  obtain ⟨T,hT⟩ := (L.comp U.quotKerEquivRange.symm.toLinearMap).exists_extend
  have hv : ∀ z, T (U z) = W z := by
    intro z
    let y : LinearMap.range U := ⟨U z, LinearMap.mem_range_self _ _⟩
    have hy := LinearMap.congr_fun hT y
    change T (U z) = L (U.quotKerEquivRange.symm ⟨U z,_⟩) at hy
    rw [LinearMap.quotKerEquivRange_symm_apply_image] at hy
    exact hy
  refine ⟨T,fun i => ?_⟩
  simpa [U,W,Fintype.linearCombination_apply,Pi.single_apply,ite_smul] using
    hv (Pi.single i 1)
end PadicBalance

-- 4. Finite tensor expressions for balance relations
namespace PadicBalance
open TensorProduct

abbrev k2 := ZMod 2
abbrev TT (A : Type) [CommRing A] [Algebra k2 A] := TensorProduct k2 A A

variable {A : Type} [CommRing A] [Algebra k2 A]

noncomputable def leftT (A : Type) [CommRing A] [Algebra k2 A] : A →+* TT A :=
  (Algebra.TensorProduct.includeLeft : A →ₐ[k2] A ⊗[k2] A).toRingHom

noncomputable def rightT (A : Type) [CommRing A] [Algebra k2 A] : A →+* TT A :=
  (Algebra.TensorProduct.includeRight : A →ₐ[k2] A ⊗[k2] A).toRingHom

noncomputable def deltaT (a b : A) : TT A := leftT A a - rightT A b

theorem delta_mul (a b c d : A) :
    deltaT a b * (c ⊗ₜ[k2] d) = (a*c) ⊗ₜ[k2] d - c ⊗ₜ[k2] (b*d) := by
  change (a ⊗ₜ[k2] (1:A) - (1:A) ⊗ₜ[k2] b) * _ = _
  rw [sub_mul,Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul,one_mul,one_mul]

def SmallRel (J : Ideal (TT A)) : Prop :=
  ∃ s : Set (A × A), s.Countable ∧
    (∀ p ∈ s, deltaT p.1 p.2 ∈ J) ∧
    ∀ z ∈ J, ∃ (n : ℕ) (p : Fin n → s) (a b : Fin n → A),
      z = ∑ i, deltaT (p i).val.1 (p i).val.2 * (a i ⊗ₜ[k2] b i)

theorem small_bot : SmallRel (⊥ : Ideal (TT A)) := by
  refine ⟨∅,Set.countable_empty,by simp,fun z hz => ?_⟩
  exact ⟨0,Fin.elim0,0,0,by simpa using hz⟩

theorem small_aug {J : Ideal (TT A)} (hs : SmallRel J) (u v : A) :
    SmallRel (aug J (deltaT u v)) := by
  obtain ⟨s,hc,hs,hz⟩ := hs
  let t := insert (u,v) s
  refine ⟨t,hc.insert _,?_,?_⟩
  · rintro p (hp|hp)
    · rw [hp]
      exact aug_mem _ _
    · exact le_aug _ _ (hs p hp)
  intro z h
  obtain ⟨w,hw⟩ := aug_split h
  obtain ⟨n,p,a,b,hp⟩ := hz _ hw
  obtain ⟨m,c,d,he⟩ := TensorProduct.exists_sum_tmul_eq w
  let f : Fin n → t := fun i => ⟨(p i).val,Set.mem_insert_of_mem _ (p i).property⟩
  let g : Fin m → t := fun _ => ⟨(u,v),Set.mem_insert _ _⟩
  refine ⟨n+m,Fin.addCases f g,Fin.addCases a c,Fin.addCases b d,?_⟩
  simp only [Fin.sum_univ_add,Fin.addCases_left,Fin.addCases_right,f,g]
  rw [← hp,← Finset.mul_sum,← he,mul_comm (deltaT u v),sub_add_cancel]

variable {ι : Type}

def rightData {n m : ℕ} {s : Set (A × A)} (p : Fin m → s) (f : A)
    (b : Fin n → A) (d : Fin m → A) : (Fin n ⊕ Fin n) ⊕ (Fin m ⊕ Fin m) → A :=
  Sum.elim (Sum.elim b (fun i => f * b i)) (Sum.elim d (fun i => (p i).val.2 * d i))

theorem relay_delta {n m : ℕ} {s : Set (A × A)} (p : Fin m → s)
    (f g : A) (a b b' : Fin n → A) (c d d' : Fin m → A)
    (he : sigOf k2 (rightData p f b d) = sigOf k2 (rightData p g b' d'))
    (h : deltaT f f * (∑ i, a i ⊗ₜ[k2] b i) =
      ∑ j, deltaT (p j).val.1 (p j).val.2 * (c j ⊗ₜ[k2] d j)) :
    deltaT f g * (∑ i, a i ⊗ₜ[k2] b' i) =
      ∑ j, deltaT (p j).val.1 (p j).val.2 * (c j ⊗ₜ[k2] d' j) := by
  obtain ⟨L, hL⟩ := relay he
  have e₁ : ∀ i, L (b i) = b' i := fun i => hL (.inl (.inl i))
  have e₂ : ∀ i, L (f * b i) = g * b' i := fun i => hL (.inl (.inr i))
  have e₃ : ∀ j, L (d j) = d' j := fun j => hL (.inr (.inl j))
  have e₄ : ∀ j, L ((p j).val.2 * d j) = (p j).val.2 * d' j :=
    fun j => hL (.inr (.inr j))
  have h' := congrArg (TensorProduct.map (LinearMap.id : A →ₗ[k2] A) L) h
  simp only [Finset.mul_sum,delta_mul,map_sum,map_sub,TensorProduct.map_tmul,
    LinearMap.id_apply,e₁,e₂,e₃,e₄] at h' ⊢
  exact h'

end PadicBalance

-- 5. Countably many exceptions over the two-element field
namespace PadicBalance
open TensorProduct

variable {A ι : Type} [CommRing A] [Algebra k2 A]

abbrev Kind (n m : ℕ) := Set (((Fin n ⊕ Fin n) ⊕ (Fin m ⊕ Fin m)) → k2)

def Block (t : TT A) (J : Ideal (TT A)) (f : ι → A)
    {s : Set (A × A)} {n m : ℕ} (p : Fin m → s) (σ : Kind n m) : Set ι :=
  {i | ∃ (a b : Fin n → A) (c d : Fin m → A),
     sigOf k2 (rightData p (f i) b d) = σ ∧
     deltaT (f i) (f i) * (∑ j, a j ⊗ₜ[k2] b j) =
       ∑ j, deltaT (p j).val.1 (p j).val.2 * (c j ⊗ₜ[k2] d j) ∧
     ∀ r : ℕ, t^r * (∑ j, a j ⊗ₜ[k2] b j) ∉ J}

def Apart (t : TT A) (f : ι → A) : Prop :=
  ∀ i j, i ≠ j → ∃ n : ℕ, leftT A (f i) - leftT A (f j) ∣ t^n

theorem block_finite [IsNoetherianRing A] {t : TT A} {J : Ideal (TT A)}
    {s : Set (A × A)} (hs : ∀ p ∈ s, deltaT p.1 p.2 ∈ J)
    {f : ι → A} (hf : Apart t f) {n m : ℕ}
    (p : Fin m → s) (σ : Kind n m) : (Block t J f p σ).Finite := by
  classical
  let I := Block t J f p σ
  have h : ∀ i : I, ∃ (a b : Fin n → A) (c d : Fin m → A),
      sigOf k2 (rightData p (f i.val) b d) = σ ∧
      deltaT (f i.val) (f i.val) * (∑ j, a j ⊗ₜ[k2] b j) =
        ∑ j, deltaT (p j).val.1 (p j).val.2 * (c j ⊗ₜ[k2] d j) ∧
      ∀ r : ℕ, t^r * (∑ j, a j ⊗ₜ[k2] b j) ∉ J := fun i => i.property
  choose a b c d H using h
  let q := Ideal.Quotient.mk J
  let φ : I → (Fin n → A) → TT A ⧸ J :=
    fun i z => q (∑ j, z j ⊗ₜ[k2] b i j)
  refine Set.finite_coe_iff.mp (finite_eigen (q.comp (leftT A)) (q t) a
    (fun i => q (leftT A (f i.val))) (fun i => q (rightT A (f i.val))) φ ?_ ?_ ?_ ?_ ?_)
  · intro i z w
    simp only [φ,Pi.add_apply,add_tmul,Finset.sum_add_distrib,map_add]
  · intro i r z
    change q _ = q (r ⊗ₜ[k2] (1 : A)) * q _
    rw [← map_mul,Finset.mul_sum]
    simp only [Pi.smul_apply,smul_eq_mul,Algebra.TensorProduct.tmul_mul_tmul,one_mul]
  · intro i j hij
    obtain ⟨r,h⟩ := hf i.val j.val (fun e => hij (Subtype.ext e))
    refine ⟨r,?_⟩
    rw [← map_sub,← map_pow]
    exact map_dvd q h
  · intro i j
    have e := relay_delta p (f j.val) (f i.val) (a j) (b j) (b i) (c j) (d j) (d i)
      ((H j).1.trans (H i).1.symm) (H j).2.1
    have hm : deltaT (f j.val) (f i.val) * (∑ u, a j u ⊗ₜ[k2] b i u) ∈ J := by
      rw [e]
      exact J.sum_mem (fun u _ => J.mul_mem_right _ (hs _ (p u).property))
    rw [← map_sub, show rightT A (f i.val) - leftT A (f j.val) =
      -deltaT (f j.val) (f i.val) by rw [deltaT,neg_sub]]
    dsimp only [φ]
    rw [← map_mul,neg_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (J.neg_mem hm)
  · intro i r
    dsimp only [φ]
    rw [← map_pow,← map_mul]
    exact fun e => (H i).2.2 r (Ideal.Quotient.eq_zero_iff_mem.mp e)

theorem exceptional_countable [IsNoetherianRing A] {t : TT A} {J : Ideal (TT A)}
    (hj : SmallRel J) {f : ι → A} (hf : Apart t f) :
    {i | ¬ Canc t J (deltaT (f i) (f i))}.Countable := by
  classical
  obtain ⟨s,hc,hs,hz⟩ := hj
  have := hc.to_subtype
  have count : (⋃ (n : ℕ) (m : ℕ) (p : Fin m → s) (σ : Kind n m),
      Block t J f p σ).Countable :=
    Set.countable_iUnion fun _ => Set.countable_iUnion fun _ =>
      Set.countable_iUnion fun p => Set.countable_iUnion fun σ =>
        (block_finite hs hf p σ).countable
  refine count.mono ?_
  intro i hi
  change ¬ Canc t J (deltaT (f i) (f i)) at hi
  unfold Canc at hi
  push Not at hi
  obtain ⟨z,h,r⟩ := hi
  obtain ⟨n,a,b,rfl⟩ := TensorProduct.exists_sum_tmul_eq z
  obtain ⟨m,p,c,d,e⟩ := hz _ h
  exact Set.mem_iUnion.mpr ⟨n,Set.mem_iUnion.mpr ⟨m,Set.mem_iUnion.mpr ⟨p,
    Set.mem_iUnion.mpr ⟨sigOf k2 (rightData p (f i) b d),a,b,c,d,rfl,e,r⟩⟩⟩⟩
end PadicBalance

-- 6. Passing to quotients and imposing countably many conditions
namespace PadicBalance

variable {A E ι : Type} [CommRing A] [Algebra k2 A] [CommRing E]

def Usual (p : ι → Prop) : Prop := {i | ¬ p i}.Countable

theorem both {p q : ι → Prop} (hp : Usual p) (hq : Usual q) :
    Usual (fun i => p i ∧ q i) := by
  unfold Usual at *
  refine (hp.union hq).mono fun i h => ?_
  exact not_and_or.mp h

theorem every {p : ℕ → ι → Prop} (hp : ∀ n, Usual (p n)) :
    Usual (fun i => ∀ n, p n i) := by
  refine (Set.countable_iUnion (t := fun n => {i | ¬ p n i}) hp).mono ?_
  intro i hi
  exact Set.mem_iUnion.mpr (not_forall.mp hi)

theorem present [Uncountable ι] {p : ι → Prop} (h : Usual p) : ∃ i, p i := by
  by_contra he
  exact Set.not_countable_univ (Set.Countable.mono (fun i _ hi => he ⟨i,hi⟩) h)

def Ready (q : TT A →+* E) (I : Ideal E) : Prop := SmallRel (I.comap q)

def Entry (q : TT A →+* E) (d : E) : Prop :=
  ∃ (a b : A) (u : E), IsUnit u ∧ d = q (deltaT a b) * u

def Vary (q : TT A →+* E) (t : TT A) (d : ι → E) : Prop :=
  ∃ f : ι → A, Apart t f ∧ ∀ i, ∃ u : E, IsUnit u ∧ d i = q (deltaT (f i) (f i)) * u

theorem vary_entry {q : TT A →+* E} {t : TT A} {d : ι → E} (h : Vary q t d) (i : ι) :
    Entry q (d i) := by
  obtain ⟨f,_,h⟩ := h
  exact ⟨f i,f i,h i⟩

theorem entry_left (q : TT A →+* E) (x : A) : Entry q (q (leftT A x)) :=
  ⟨x,0,1,isUnit_one,by simp [deltaT]⟩

theorem comap_aug {B : Type} [CommRing B] {q : B →+* E} (hq : Function.Surjective q)
    (I : Ideal E) (b : B) : (aug I (q b)).comap q = aug (I.comap q) b := by
  ext z
  rw [Ideal.mem_comap]
  constructor
  · intro h
    obtain ⟨w,hw⟩ := aug_split h
    obtain ⟨v,rfl⟩ := hq w
    exact aug_join v (by rw [Ideal.mem_comap,map_sub,map_mul]; exact hw)
  · intro h
    obtain ⟨w,hw⟩ := aug_split h
    rw [Ideal.mem_comap,map_sub,map_mul] at hw
    exact aug_join (q w) hw

theorem ready_aug {q : TT A →+* E} (hq : Function.Surjective q)
    {I : Ideal E} {d : E} (hi : Ready q I) (he : Entry q d) : Ready q (aug I d) := by
  obtain ⟨a,b,u,hu,rfl⟩ := he
  unfold Ready
  rw [aug_mul_unit _ _ hu,comap_aug hq]
  exact small_aug hi _ _

theorem canc_image {B : Type} [CommRing B] {q : B →+* E} (hq : Function.Surjective q)
    {I : Ideal E} {t d : B} (h : Canc t (I.comap q) d) :
    Canc (q t) I (q d) := by
  intro z hz
  obtain ⟨w,rfl⟩ := hq z
  obtain ⟨n,hn⟩ := h w (by rw [Ideal.mem_comap,map_mul]; exact hz)
  rw [Ideal.mem_comap,map_mul,map_pow] at hn
  exact ⟨n,hn⟩

theorem vary_canc [IsNoetherianRing A] {q : TT A →+* E} (hq : Function.Surjective q)
    {I : Ideal E} {t : TT A} {d : ι → E} (hi : Ready q I) (hd : Vary q t d) :
    Usual (fun i => Canc (q t) I (d i)) := by
  obtain ⟨f,hf,he⟩ := hd
  refine (exceptional_countable hi hf).mono ?_
  intro i hni h
  obtain ⟨u,hu,e⟩ := he i
  apply hni
  rw [e]
  exact canc_mul_unit hu (canc_image hq h)

theorem axis_canc [IsNoetherianRing A] {q : TT A →+* E} (hq : Function.Surjective q)
    (h0 : Ready q ⊥) (w : A) {t : TT A} {d : ι → E} (hd : Vary q t d) :
    Usual (fun i => ∀ n : ℕ, Canc (q t) (aug ⊥ ((q (leftT A w))^n)) (d i)) := by
  apply every
  intro n
  apply vary_canc hq _ hd
  apply ready_aug hq h0
  rw [← map_pow,← map_pow]
  exact entry_left _ _

theorem axes_canc [IsNoetherianRing A] {q : TT A →+* E} (hq : Function.Surjective q)
    (h0 : Ready q ⊥) (w : A) {t : TT A} {d : ι → E} (hd : Vary q t d) (i : ι) :
    Usual (fun j => ∀ n : ℕ,
      Canc (q t) (aug (aug ⊥ ((q (leftT A w))^n)) (d i)) (d j)) := by
  apply every
  intro n
  apply vary_canc hq _ hd
  apply ready_aug hq _ (vary_entry hd i)
  apply ready_aug hq h0
  rw [← map_pow,← map_pow]
  exact entry_left _ _

end PadicBalance

-- 7. Choosing the four parameters in the order c, d, a, b
namespace PadicBalance

variable {A E ι : Type} [CommRing A] [CommRing E]

theorem axis_transport {t w r s d e : E} (n : ℕ)
    (hr : w^n ∣ r-d) (hs : w^n ∣ s-e)
    (h : Canc t (aug (aug ⊥ (w^n)) r) s) :
    Canc t (aug (aug ⊥ (w^n)) d) e := by
  have h₁ : r-d ∈ aug ⊥ (w^n) :=
    (aug (⊥ : Ideal E) (w^n)).mem_of_dvd hr (aug_mem _ _)
  have h₂ : s-e ∈ aug ⊥ (w^n) :=
    (aug (⊥ : Ideal E) (w^n)).mem_of_dvd hs (aug_mem _ _)
  rw [← aug_eq h₁]
  exact canc_eq (le_aug _ _ h₂) h

structure Picks (x y : E) (r l : ι → E) (a b c d : ι) : Prop where
  hor : ∀ n : ℕ, Canc x (aug (aug ⊥ (y^n)) (r a)) (r c)
  ver : ∀ n : ℕ, Canc y (aug (aug ⊥ (x^n)) (-l b)) (-l d)
  one : Canc (x*y) (trio ((r c)^2) (r a-l b) (r c-l d)) ((r a)^2)
  two : Canc (x*y) (aug (aug ⊥ ((r c)^2)) (r a-l b)) (r c-l d)

theorem find_picks [Algebra k2 A] [IsNoetherianRing A] [Uncountable ι]
    (q : TT A →+* E) (hq : Function.Surjective q) (h0 : Ready q ⊥)
    (X Y : A) (r l : ι → E)
    (hr : Vary q (leftT A X) r)
    (hl : Vary q (leftT A Y) (fun b => -l b))
    (hh : Vary q (leftT A X*leftT A Y) (fun a => (r a)^2))
    (hs : ∀ a, Vary q (leftT A X*leftT A Y) (fun b => r a-l b))
    (P : ι → Prop) (Q : ι → ι → Prop) (hp : Usual P) (hq' : ∀ x, Usual (Q x)) :
    ∃ a b c d, P c ∧ P d ∧ Q c a ∧ Q d b ∧ Picks (q (leftT A X)) (q (leftT A Y)) r l a b c d := by
  obtain ⟨c,pc,hc⟩ := present (both hp (axis_canc hq h0 Y hr))
  have hH := ready_aug hq h0 (vary_entry hh c)
  obtain ⟨d,pd,hd,hd'⟩ := present (both hp
    (both (axis_canc hq h0 X hl) (vary_canc hq hH (hs c))))
  have hH' := ready_aug hq hH (vary_entry (hs c) d)
  obtain ⟨a,pa,ha,ha'⟩ := present (both (hq' c)
    (both (axes_canc hq h0 Y hr c) (vary_canc hq hH' hh)))
  have hH'' := ready_aug hq hH' (vary_entry hh a)
  obtain ⟨b,pb,hb,hb',hb''⟩ := present (both (hq' d) (both (axes_canc hq h0 X hl d)
    (both (vary_canc hq hH' (hs a)) (vary_canc hq hH'' (hs a)))))
  refine ⟨a,b,c,d,pc,pd,pa,pb,fun n => canc_swap (hc n) (ha n),fun n => canc_swap (hd n) (hb n),?_,?_⟩
  · unfold trio
    rw [aug_swap _ (r a-l b) (r c-l d), ← map_mul]
    exact canc_swap ha' hb''
  · rw [← map_mul]
    exact canc_swap hd' hb'

theorem use_picks (μ : E →+* A) {x y : E} {r l : ι → E} {a b c d : ι}
    (hp : Picks x y r l a b c d)
    (g : Gap (μ x) (μ y))
    (hr : ∀ i, μ (r i) = 0) (hl : ∀ i, μ (l i) = 0)
    (hxr : ∀ i (n : ℕ), x^n ∣ r i) (hyl : ∀ i (n : ℕ), y^n ∣ l i)
    (B C D F : E) (e₁ : x*B = r a) (e₂ : y*C = l b) (e₃ : x*D = r c) (e₄ : y*F = l d) :
    x * (B^2*F-D^2*C) ∉ aug (trio ((r c)^2) (r a-l b) (r c-l d)) ((r a)^2) := by
  have h₃ : ∀ n : ℕ, Canc x (aug (aug ⊥ (y^n)) (r a-l b)) (r c-l d) := by
    intro n
    apply axis_transport n _ _ (hp.hor n)
    · simpa using hyl b n
    · simpa using hyl d n
  have h₄ : ∀ n : ℕ, Canc y (aug (aug ⊥ (x^n)) (r a-l b)) (r c-l d) := by
    intro n
    apply axis_transport n _ _ (hp.ver n)
    · simpa [sub_eq_add_neg,add_comm] using dvd_neg.mpr (hxr a n)
    · simpa [sub_eq_add_neg,add_comm] using dvd_neg.mpr (hxr c n)
  have ht := balance_nonzero μ x y B C D F g
  rw [e₁,e₂,e₃,e₄] at ht
  exact ht (by rw [map_sub,hr,hl,sub_zero]) (hr c) (hxr c) (hyl d) hp.one hp.two h₃ h₄

end PadicBalance

-- 8. The coefficient test and separation of 2-adic powers
namespace PadicBalance

abbrev D2 := ℤ_[2]

/-- No integer relation on 1, c, a with nonzero last coefficient. -/
def Avoid (c a : D2) : Prop :=
  ∀ i j k : ℤ, (i : D2) + j * c + k * a = 0 → k = 0

theorem usual_avoid (c : D2) : Usual (Avoid c) := by
  let bad := fun i j k : ℤ => {a : D2 | (i : D2) + j * c + k * a = 0 ∧ k ≠ 0}
  have small (i j k : ℤ) : (bad i j k).Subsingleton :=
    fun _ hx _ hy => mul_left_cancel₀ (Int.cast_ne_zero.mpr hx.2)
      (add_left_cancel (hx.1.trans hy.1.symm))
  have count : (⋃ i, ⋃ j, ⋃ k, bad i j k).Countable :=
    Set.countable_iUnion fun i => Set.countable_iUnion fun j =>
      Set.countable_iUnion fun k => (small i j k).countable
  exact count.mono fun a h => by_contra fun hbad =>
    h fun i j k hk => by_contra fun hn =>
      hbad (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j,
        Set.mem_iUnion.mpr ⟨k, show a ∈ bad i j k from ⟨hk, hn⟩⟩⟩⟩)

theorem no_relation {c a : D2} (hc : Avoid 0 c) (ha : Avoid c a)
    {i j k : ℤ} (h : (i : D2) + j * c + k * a = 0) : i = 0 ∧ j = 0 ∧ k = 0 := by
  have hk := ha i j k h
  have hj : j = 0 := hc i 0 j (by simpa [hk] using h)
  simpa [hk, hj] using h

abbrev Series2 := MvPowerSeries Bool k2
noncomputable def vr (b : Bool) : Series2 := MvPowerSeries.X b

theorem series_gap : Gap (vr false) (vr true) := by
  intro n u v h
  let m : Bool →₀ ℕ := Finsupp.single false n + Finsupp.single true n
  have h₁ : MvPowerSeries.coeff m (vr true ^ (n+1)*u) = 0 := by
    apply (MvPowerSeries.X_pow_dvd_iff.mp (dvd_mul_right (vr true ^ (n+1)) u)) m
    simp [m]
  have h₂ : MvPowerSeries.coeff m (vr false ^ (n+1)*v) = 0 := by
    apply (MvPowerSeries.X_pow_dvd_iff.mp (dvd_mul_right (vr false ^ (n+1)) v)) m
    simp [m]
  have e := congrArg (MvPowerSeries.coeff m) h
  rw [map_sub,h₁,h₂,sub_zero,mul_pow] at e
  unfold vr at e
  rw [MvPowerSeries.X_pow_eq,MvPowerSeries.X_pow_eq,
    MvPowerSeries.monomial_mul_monomial,one_mul,MvPowerSeries.coeff_monomial_same] at e
  exact one_ne_zero e

theorem many_pads : Uncountable D2 := by
  refine ⟨fun h => ?_⟩
  have : Countable D2 := h
  obtain ⟨a,b,hb⟩ := nonempty_interior_of_iUnion_of_closed
    (f := fun a : D2 => ({a} : Set D2)) (fun _ => isClosed_singleton) (by ext; simp)
  have e : b = a := Set.mem_singleton_iff.mp (interior_subset hb)
  subst b
  have ho : IsOpen ({a} : Set D2) := by
    have he : interior ({a} : Set D2) = {a} :=
      Set.Subset.antisymm interior_subset (Set.singleton_subset_iff.mpr hb)
    exact he ▸ (isOpen_interior : IsOpen (interior ({a} : Set D2)))
  have ho' := ho.preimage (continuous_const.add continuous_id : Continuous (fun x : D2 => a + x))
  have hd : DiscreteTopology D2 := discreteTopology_of_isOpen_singleton_zero
    (by convert ho' using 1; ext; simp)
  have : Finite D2 := finite_of_compact_of_discrete
  have : Infinite D2 := Infinite.of_injective (Nat.cast : ℕ → D2) Nat.cast_injective
  exact not_finite D2

variable {A : Type} [CommRing A] {f : D2 → A}

structure Powers (f : D2 → A) : Prop where
  zero : f 0 = 1
  add : ∀ a b, f (a+b) = f a * f b

theorem power_unit (h : Powers f) (a : D2) : IsUnit (f a) :=
  isUnit_iff_exists_inv.mpr ⟨f (-a),by rw [← h.add,add_neg_cancel,h.zero]⟩

theorem power_mul (h : Powers f) (a : D2) (n : ℕ) : f (a*n) = f a ^ n := by
  induction n with
  | zero => simp [h.zero]
  | succ n ih => rw [Nat.cast_succ,mul_add,mul_one,h.add,ih,pow_succ]

theorem power_nat (h : Powers f) (n : ℕ) : f n = f 1 ^ n := by
  simpa using power_mul h 1 n

theorem power_comap {E : Type} [CommRing E] (h : Powers f) (q : A →+* E) :
    Powers (fun a => q (f a)) :=
  ⟨by rw [h.zero,map_one],fun a b => by rw [h.add,map_mul]⟩

theorem power_diff (h : Powers f) (a b : D2) :
    f a - f b = (f (a-b) - 1) * f b := by
  rw [sub_mul,one_mul,← h.add,sub_add_cancel]

theorem odd_div (u : D2ˣ) : (2 : D2) ∣ (u : D2)-1 := by
  have hu := PadicInt.zmodRepr_units_ne_zero u
  have ht := PadicInt.zmodRepr_lt_p (u : D2)
  have h : (u : D2).zmodRepr = 1 := by omega
  have ha := PadicInt.sub_zmodRepr_mem (u : D2)
  rw [PadicInt.maximalIdeal_eq_span_p,Ideal.mem_span_singleton,h,Nat.cast_one] at ha
  exact ha

theorem cp_series : CharP Series2 2 :=
  charP_of_injective_algebraMap (algebraMap k2 Series2).injective 2

theorem step_dvd (v : Bool) (f : D2 → Series2) (h : Powers f)
    (he : f 1 = 1 + vr v) (hd : ∀ a, vr v ∣ f a - 1) (u : D2ˣ) :
    f u - 1 ∣ vr v := by
  have := cp_series
  obtain ⟨b,hb⟩ := odd_div u
  obtain ⟨w,hw⟩ := hd b
  have hw' : f b = 1 + vr v * w := by linear_combination hw
  have e : (u : D2) = 1 + b*↑(2 : ℕ) := by
    rw [Nat.cast_ofNat]
    linear_combination hb
  have eq : f u - 1 = vr v * (1 + (1+vr v) * vr v * w^2) := by
    rw [e,h.add,he,power_mul h,hw',add_pow_char (p := 2),one_pow]
    ring
  rw [eq]
  have hi : IsUnit (1 + (1+vr v)*vr v*w^2) :=
    MvPowerSeries.isUnit_iff_constantCoeff.mpr (by simp [vr])
  exact (hi.mul_right_dvd).mpr dvd_rfl

theorem series_sep (v : Bool) (f : D2 → Series2) (h : Powers f)
    (he : f 1 = 1 + vr v) (hd : ∀ a, vr v ∣ f a - 1) :
    ∀ a b : D2, a ≠ b → ∃ n : ℕ, f a - f b ∣ vr v ^ n := by
  have := cp_series
  intro a b hab
  have hz := sub_ne_zero.mpr hab
  let u := PadicInt.unitCoeff hz
  let m := (a-b).valuation
  have e : a-b = (u : D2) * ↑(2^m : ℕ) := by
    rw [Nat.cast_pow]
    exact PadicInt.unitCoeff_spec hz
  refine ⟨2^m,?_⟩
  rw [power_diff h,e,power_mul h,← one_pow (2^m),← sub_pow_char_pow]
  exact (power_unit h b).mul_right_dvd.mpr (pow_dvd_pow_of_dvd (step_dvd v f h he hd u) _)

end PadicBalance

-- 9. Ratios of the left and right characters
namespace PadicBalance
variable {A E : Type} [CommRing A] [CommRing E]

noncomputable def dip (L R : A →+* E) (f : D2 → A) (a : D2) : E := L (f a) * R (f (-a)) - 1

theorem power_inv {f : D2 → A} (hf : Powers f) (a : D2) : f a * f (-a) = 1 := by
  rw [← hf.add,add_neg_cancel,hf.zero]

theorem power_ratio (L R : A →+* E) {f : D2 → A} (hf : Powers f) :
    Powers (fun a => L (f a) * R (f (-a))) := by
  constructor
  · rw [neg_zero,hf.zero,map_one,map_one,mul_one]
  · intro a b
    rw [neg_add,hf.add,hf.add,map_mul,map_mul]
    ring

theorem dip_delta (L R : A →+* E) {f : D2 → A} (hf : Powers f) (a : D2) :
    dip L R f a = (L (f a) - R (f a)) * R (f (-a)) := by
  rw [dip,sub_mul,← map_mul,power_inv hf,map_one]

theorem dip_mixed (L R : A →+* E) {f g : D2 → A} (hf : Powers f) (hg : Powers g)
    (a b : D2) :
    dip L R f a - dip L R g b =
      (L (f a * g (-b)) - R (f a * g (-b))) * (R (f (-a)) * L (g b)) := by
  rw [dip,dip,map_mul,map_mul]
  have e₁ : L (g b) * L (g (-b)) = 1 := by rw [← map_mul,power_inv hg,map_one]
  have e₂ : R (f a) * R (f (-a)) = 1 := by rw [← map_mul,power_inv hf,map_one]
  linear_combination -(L (f a)*R (f (-a)))*e₁ + (L (g b)*R (g (-b)))*e₂

theorem dip_double (L R : A →+* E) {f : D2 → A} (hf : Powers f)
    (hz : (2:E) = 0) (a : D2) :
    dip L R f a ^ 2 = dip L R f (a+a) := by
  have e := (power_ratio L R hf).add a a
  unfold dip
  rw [e]
  linear_combination (1-L (f a)*R (f (-a)))*hz

theorem power_flat {f : D2 → E} (h : Powers f) (hz : (2:E) = 0)
    (he : f 1 = 1) {x : E} (hd : ∀ a, x ∣ f a - 1) :
    ∀ a (n : ℕ), x^n ∣ f a - 1 := by
  intro a n
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp (PadicInt.appr_spec n a)
  have hf : f (a.appr n) = 1 := by rw [power_nat h,he,one_pow]
  have hpow : ∀ m : ℕ, (f b-1)^(2^m) = f b^(2^m)-1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ,pow_mul,pow_mul,ih]
      linear_combination (1-f b^(2^m))*hz
  have ha : a - ↑(a.appr n) = b * ↑(2^n : ℕ) := by
    rw [Nat.cast_pow,mul_comm]
    exact hb
  have e := power_diff h a (a.appr n)
  rw [ha,hf,mul_one,power_mul h,← hpow] at e
  rw [e]
  exact dvd_trans (pow_dvd_pow x (Nat.lt_two_pow_self (n := n)).le)
    (pow_dvd_pow_of_dvd (hd b) _)

theorem dip_flat (L R : A →+* E) {f : D2 → A} (hf : Powers f)
    (hz : (2:E) = 0) (he : L (f 1) = R (f 1)) {x : E}
    (hd : ∀ a, x ∣ dip L R f a) : ∀ a (n : ℕ), x^n ∣ dip L R f a := by
  have h₁ : L (f 1) * R (f (-1)) = 1 := by rw [he,← map_mul,power_inv hf,map_one]
  exact power_flat (power_ratio L R hf) hz h₁ hd

noncomputable def qL (q : TT Series2 →+* E) := q.comp (leftT Series2)
noncomputable def qR (q : TT Series2 →+* E) := q.comp (rightT Series2)

theorem map_delta (q : TT Series2 →+* E) (x : Series2) :
    q (deltaT x x) = qL q x - qR q x := map_sub q _ _

structure Axis (v : Bool) (f : D2 → Series2) : Prop where
  law : Powers f
  gen : f 1 = 1 + vr v
  dvd : ∀ a, vr v ∣ f a - 1

theorem axis_apart {v : Bool} {f : D2 → Series2} (h : Axis v f) :
    Apart (leftT Series2 (vr v)) f := by
  intro i j hij
  obtain ⟨n, hn⟩ := series_sep v f h.law h.gen h.dvd i j hij
  refine ⟨n,?_⟩
  rw [← map_sub,← map_pow]
  exact map_dvd _ hn

theorem axis_vary (q : TT Series2 →+* E) {v : Bool} {f : D2 → Series2} (h : Axis v f) :
    Vary q (leftT Series2 (vr v)) (dip (qL q) (qR q) f) := by
  refine ⟨f,axis_apart h,fun i => ⟨qR q (f (-i)),(power_unit h.law _).map _,?_⟩⟩
  rw [map_delta,dip_delta _ _ h.law]

theorem neg_vary (q : TT Series2 →+* E) {t : TT Series2} {d : D2 → E}
    (h : Vary q t d) : Vary q t (fun b => -d b) := by
  obtain ⟨f,hf,hd⟩ := h
  refine ⟨f,hf,fun i => ?_⟩
  obtain ⟨u,hu,h⟩ := hd i
  exact ⟨-u,hu.neg,by dsimp only; rw [h,mul_neg]⟩

theorem cp_map (L : Series2 →+* E) : (2:E) = 0 := by
  have := cp_series
  have e := congrArg L (CharP.cast_eq_zero Series2 2)
  rw [map_natCast,map_zero] at e
  exact e

theorem square_vary (q : TT Series2 →+* E) {f : D2 → Series2} (h : Axis false f) :
    Vary q (leftT Series2 (vr false)*leftT Series2 (vr true))
      (fun a => dip (qL q) (qR q) f a ^ 2) := by
  refine ⟨fun a => f (a+a),?_,?_⟩
  · intro i j hij
    have hn : i+i ≠ j+j := by
      intro he
      apply hij
      apply mul_left_cancel₀ (two_ne_zero (α := D2))
      rw [two_mul,two_mul,he]
    obtain ⟨n,hv⟩ := axis_apart h _ _ hn
    exact ⟨n,by rw [mul_pow]; exact dvd_mul_of_dvd_left hv _⟩
  intro i
  refine ⟨qR q (f (-(i+i))),(power_unit h.law _).map _,?_⟩
  dsimp only
  rw [dip_double _ _ h.law (cp_map (qL q)),dip_delta _ _ h.law,map_delta]

theorem mixed_vary (q : TT Series2 →+* E) {f g : D2 → Series2}
    (h : Axis false f) (k : Axis true g) (a : D2) :
    Vary q (leftT Series2 (vr false)*leftT Series2 (vr true))
      (fun b => dip (qL q) (qR q) f a - dip (qL q) (qR q) g b) := by
  refine ⟨fun b => f a * g (-b),?_,?_⟩
  · intro i j hij
    obtain ⟨n,hv⟩ := axis_apart k (-i) (-j) (neg_injective.ne hij)
    refine ⟨n,?_⟩
    rw [map_mul,map_mul,← mul_sub,mul_pow,((power_unit h.law a).map _).mul_left_dvd]
    exact dvd_mul_of_dvd_right hv _
  intro b
  refine ⟨qR q (f (-a))*qL q (g b),((power_unit h.law _).map _).mul
    ((power_unit k.law _).map _),?_⟩
  dsimp only
  rw [dip_mixed _ _ h.law k.law,map_delta]

end PadicBalance

-- 10. Nonvanishing for the algebraic tensor of two power series rings
namespace PadicBalance

noncomputable def J0 : Ideal (TT Series2) :=
  aug (aug ⊥ (deltaT (vr false) (vr false))) (deltaT (vr true) (vr true))

abbrev E2 := TT Series2 ⧸ J0
noncomputable def π2 : TT Series2 →+* E2 := Ideal.Quotient.mk J0
noncomputable def L2 : Series2 →+* E2 := qL π2
noncomputable def R2 : Series2 →+* E2 := qR π2

theorem qready : Ready π2 ⊥ := by
  have h : (⊥ : Ideal E2).comap π2 = J0 := by
    ext z
    rw [Ideal.mem_comap]
    exact Ideal.Quotient.eq_zero_iff_mem
  unfold Ready
  rw [h]
  exact small_aug (small_aug small_bot _ _) _ _

theorem agree (b : Bool) : L2 (vr b) = R2 (vr b) := by
  apply sub_eq_zero.mp
  rw [L2,R2,← map_delta]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  cases b
  · exact le_aug _ _ (aug_mem _ _)
  · exact aug_mem _ _

noncomputable def mult2 : TT Series2 →+* Series2 :=
  (Algebra.TensorProduct.lmul' k2 : TT Series2 →ₐ[k2] Series2).toRingHom

theorem mult2_left (x : Series2) : mult2 (leftT Series2 x) = x :=
  (show x * 1 = x from mul_one _)
theorem mult2_right (x : Series2) : mult2 (rightT Series2 x) = x :=
  (show 1 * x = x from one_mul _)

theorem mult2_kernel : J0 ≤ RingHom.ker mult2 := by
  rw [J0,aug_le,aug_le]
  simp only [RingHom.mem_ker,deltaT,map_sub,mult2_left,mult2_right,sub_self,bot_le,
    and_self]

noncomputable def mu2 : E2 →+* Series2 :=
  Ideal.Quotient.lift J0 mult2 (fun _ hz => mult2_kernel hz)

theorem mu_left (x : Series2) : mu2 (L2 x) = x := mult2_left x
theorem mu_right (x : Series2) : mu2 (R2 x) = x := mult2_right x

theorem mu_dip {f : D2 → Series2} (h : Powers f) (a : D2) : mu2 (dip L2 R2 f a) = 0 := by
  rw [dip,map_sub,map_mul,map_one,mu_left,mu_right,power_inv h,sub_self]

theorem dip_divides {v : Bool} {f : D2 → Series2} (h : Axis v f) (a : D2) :
    L2 (vr v) ∣ dip L2 R2 f a := by
  obtain ⟨u,hu⟩ := h.dvd a
  rw [dip_delta _ _ h.law]
  apply dvd_mul_of_dvd_left
  have he : f a = 1 + vr v*u := by linear_combination hu
  rw [he,map_add,map_add,map_mul,map_mul,map_one,map_one,← agree,add_sub_add_left_eq_sub,
    ← mul_sub]
  exact dvd_mul_right _ _

theorem dip_all {v : Bool} {f : D2 → Series2} (h : Axis v f) :
    ∀ a (n : ℕ), L2 (vr v)^n ∣ dip L2 R2 f a := by
  exact dip_flat L2 R2 h.law (cp_map L2)
    (by rw [h.gen,map_add,map_add,map_one,map_one,agree]) (dip_divides h)

noncomputable def core (r l : D2 → E2) (a b c d : D2) : Ideal E2 :=
  aug (trio ((r c)^2) (r a-l b) (r c-l d)) ((r a)^2)

theorem exists_parameters {f g : D2 → Series2} (hf : Axis false f) (hg : Axis true g) :
    ∃ a b c d, Avoid 0 c ∧ Avoid 0 d ∧ Avoid c a ∧ Avoid d b ∧
      ∀ B C D F : E2, L2 (vr false)*B = dip L2 R2 f a →
      L2 (vr true)*C = dip L2 R2 g b → L2 (vr false)*D = dip L2 R2 f c →
      L2 (vr true)*F = dip L2 R2 g d →
      L2 (vr false) * (B^2*F-D^2*C) ∉ core (dip L2 R2 f) (dip L2 R2 g) a b c d := by
  have := many_pads
  obtain ⟨a,b,c,d,pc,pd,pa,pb,h⟩ := find_picks π2 Ideal.Quotient.mk_surjective qready
    (vr false) (vr true) (dip L2 R2 f) (dip L2 R2 g)
    (axis_vary π2 hf) (neg_vary π2 (axis_vary π2 hg)) (square_vary π2 hf)
    (mixed_vary π2 hf hg) (Avoid 0) Avoid (usual_avoid 0) usual_avoid
  have gg : Gap (mu2 (L2 (vr false))) (mu2 (L2 (vr true))) := by
    rw [mu_left,mu_left]
    exact series_gap
  exact ⟨a,b,c,d,pc,pd,pa,pb,use_picks mu2 h gg (mu_dip hf.law) (mu_dip hg.law)
    (dip_all hf) (dip_all hg)⟩

end PadicBalance

-- 11. An integral expression killed by two
namespace PadicBalance
open TensorProduct

variable {S E : Type} [CommRing S] [Algebra D2 S] [CommRing E]

noncomputable def lf (S : Type) [CommRing S] [Algebra D2 S] : S →+* S ⊗[D2] S :=
  (Algebra.TensorProduct.includeLeft : S →ₐ[D2] S ⊗[D2] S).toRingHom
noncomputable def rt (S : Type) [CommRing S] [Algebra D2 S] : S →+* S ⊗[D2] S :=
  (Algebra.TensorProduct.includeRight : S →ₐ[D2] S ⊗[D2] S).toRingHom

theorem tensor_map_exists (L R : S →+* E)
    (h : ∀ d : D2, L (algebraMap D2 S d) = R (algebraMap D2 S d)) :
    ∃ F : S ⊗[D2] S →+* E, F.comp (lf S) = L ∧ F.comp (rt S) = R := by
  let := (L.comp (algebraMap D2 S)).toAlgebra
  let l : S →ₐ[D2] E := { L with commutes' := fun d => rfl }
  let r : S →ₐ[D2] E := { R with commutes' := fun d => (h d).symm }
  refine ⟨(Algebra.TensorProduct.lift l r (fun x y => Commute.all _ _)).toRingHom,?_,?_⟩
  · apply RingHom.ext
    intro x
    change l x * r 1 = L x
    rw [map_one,mul_one]
    rfl
  · apply RingHom.ext
    intro x
    change l 1 * r x = R x
    rw [map_one,one_mul]
    rfl

theorem agree_base (L R : S →+* E) (hz : (2:E) = 0) :
    ∀ d : D2, L (algebraMap D2 S d) = R (algebraMap D2 S d) := by
  intro d
  have h := PadicInt.sub_zmodRepr_mem d
  rw [PadicInt.maximalIdeal_eq_span_p,Ideal.mem_span_singleton] at h
  obtain ⟨a,ha⟩ := h
  have hd : d = (2:D2)*a + ↑(d.zmodRepr) := by
    rw [← sub_eq_iff_eq_add]
    exact ha
  have hL : L (algebraMap D2 S d) = ↑(d.zmodRepr) := by
    nth_rw 1 [hd]
    rw [map_add,map_mul,map_natCast,map_add,map_mul,map_natCast]
    simp only [map_ofNat,hz,zero_mul,zero_add]
  have hR : R (algebraMap D2 S d) = ↑(d.zmodRepr) := by
    nth_rw 1 [hd]
    rw [map_add,map_mul,map_natCast,map_add,map_mul,map_natCast]
    simp only [map_ofNat,hz,zero_mul,zero_add]
  exact hL.trans hR.symm

noncomputable def bar (f : D2 → S) (a : D2) (u : S) : S ⊗[D2] S :=
  (lf S u - rt S u) * rt S (f (-a))

theorem eval_bar {f : D2 → S} (hf : Powers f) {a : D2} {u : S}
    (hd : f a - 1 = (f 1-1)*u) (F : S ⊗[D2] S →+* E)
    (h : F (lf S (f 1)) = F (rt S (f 1))) :
    F (lf S (f 1-1))*F (bar f a u) = dip (F.comp (lf S)) (F.comp (rt S)) f a := by
  rw [dip_delta _ _ hf,bar,map_mul F,map_sub F]
  have e : F (lf S (f 1-1)) * (F (lf S u) - F (rt S u)) =
      F (lf S (f a)) - F (rt S (f a)) := by
    have hfa : f a = (f 1-1)*u + 1 := (sub_eq_iff_eq_add.mp hd)
    rw [hfa]
    simp only [map_add,map_one,map_mul,map_sub,h]
    ring
  rw [← mul_assoc,e]
  rfl

theorem eval_bar_map {f : D2 → S} (hf : Powers f) {a : D2} {u : S}
    (hd : f a - 1 = (f 1-1)*u) (ρ : S →+* Series2)
    (F : S ⊗[D2] S →+* E2)
    (hL : F.comp (lf S) = L2.comp ρ) (hR : F.comp (rt S) = R2.comp ρ)
    {v : Bool} (h : ρ (f 1) = 1 + vr v) :
    L2 (vr v)*F (bar f a u) = dip L2 R2 (fun w => ρ (f w)) a := by
  have h₁ : ∀ s, F (lf S s) = L2 (ρ s) := DFunLike.congr_fun hL
  have h₂ : ∀ s, F (rt S s) = R2 (ρ s) := DFunLike.congr_fun hR
  have h₀ : F (lf S (f 1)) = F (rt S (f 1)) := by
    rw [h₁,h₂,h,map_add,map_add,map_one,map_one,agree]
  have he := eval_bar hf hd F h₀
  rw [hL,hR,h₁,map_sub,map_one,h,add_sub_cancel_left] at he
  exact he

def Binds {T : Type} (L R : S → T) (f g : D2 → S) (a b c d : D2) : Prop :=
  L (f 1) = R (f 1) ∧ L (g 1) = R (g 1) ∧
  L (f (a+a)) = R (f (a+a)) ∧ L (f (c+c)) = R (f (c+c)) ∧
  L (f a * g (-b)) = R (f a * g (-b)) ∧ L (f c * g (-d)) = R (f c * g (-d))

noncomputable def packet (f g : D2 → S) (a b c d : D2) (u v w z : S) : S ⊗[D2] S :=
  lf S (f 1-1) * (bar f a u ^ 2 * bar g d z - bar f c w ^ 2 * bar g b v)

theorem universal_two (f g : D2 → S) (hf : Powers f) (hg : Powers g)
    (a b c d : D2) (u v w z : S)
    (hu : f a-1 = (f 1-1)*u) (hv : g b-1 = (g 1-1)*v)
    (hw : f c-1 = (f 1-1)*w) (hz : g d-1 = (g 1-1)*z)
    (F : S ⊗[D2] S →+* E)
    (hb : Binds (F.comp (lf S)) (F.comp (rt S)) f g a b c d) :
    2 * F (packet f g a b c d u v w z) = 0 := by
  obtain ⟨h₁,h₂,ha,hc,hab,hcd⟩ := hb
  have hsq (i : D2) (hi : (F.comp (lf S)) (f (i+i)) = (F.comp (rt S)) (f (i+i))) :
      (1 + dip (F.comp (lf S)) (F.comp (rt S)) f i)^2 = 1 := by
    have he := (power_ratio (F.comp (lf S)) (F.comp (rt S)) hf).add i i
    rw [dip,add_sub_cancel,sq,← he,hi,← map_mul,power_inv hf,map_one]
  simp only [packet,map_mul F,map_sub F,map_pow F]
  apply balance_two (y := F (lf S (g 1-1)))
  · rw [eval_bar hf hu F h₁,eval_bar hg hv F h₂,dip_mixed _ _ hf hg,hab,sub_self,zero_mul]
  · rw [eval_bar hf hw F h₁,eval_bar hg hz F h₂,dip_mixed _ _ hf hg,hcd,sub_self,zero_mul]
  · rw [eval_bar hf hu F h₁]
    exact hsq _ ha
  · rw [eval_bar hf hw F h₁]
    exact hsq _ hc

end PadicBalance

-- 12. The same expression survives in characteristic two
namespace PadicBalance
open TensorProduct

variable {S E : Type} [CommRing S] [CommRing E]

theorem dip_zero_eq {A : Type} [CommRing A] (L R : A →+* E)
    {f : D2 → A} (hf : Powers f) (a : D2) (I : Ideal E) (hd : dip L R f a ∈ I) :
    (Ideal.Quotient.mk I) (L (f a)) = (Ideal.Quotient.mk I) (R (f a)) := by
  rw [Ideal.Quotient.eq]
  rw [dip_delta L R hf] at hd
  have h := I.mul_mem_right (R (f a)) hd
  rw [mul_assoc,mul_comm (R (f (-a))),← map_mul,power_inv hf,map_one,mul_one] at h
  exact h

theorem dip_mixed_eq {A : Type} [CommRing A] (L R : A →+* E)
    {f g : D2 → A} (hf : Powers f) (hg : Powers g) (a b : D2) (I : Ideal E)
    (hd : dip L R f a - dip L R g b ∈ I) :
    (Ideal.Quotient.mk I) (L (f a * g (-b))) = (Ideal.Quotient.mk I) (R (f a * g (-b))) := by
  rw [Ideal.Quotient.eq]
  rw [dip_mixed L R hf hg] at hd
  have hu := ((power_unit hf (-a)).map R).mul ((power_unit hg b).map L)
  exact I.mem_of_dvd (hu.mul_right_dvd.mpr dvd_rfl) hd

theorem core_binds {f g : D2 → Series2} (hf : Axis false f) (hg : Axis true g)
    (a b c d : D2) :
    let I := core (dip L2 R2 f) (dip L2 R2 g) a b c d
    Binds ((Ideal.Quotient.mk I).comp L2) ((Ideal.Quotient.mk I).comp R2) f g a b c d := by
  intro I
  obtain ⟨hH,ha,hc⟩ := basic_trio (dip L2 R2 f c ^ 2)
    (dip L2 R2 f a - dip L2 R2 g b) (dip L2 R2 f c - dip L2 R2 g d)
  refine ⟨?_,?_,dip_zero_eq L2 R2 hf.law _ I ?_,dip_zero_eq L2 R2 hf.law _ I ?_,
    dip_mixed_eq L2 R2 hf.law hg.law _ _ I (le_aug _ _ ha),
    dip_mixed_eq L2 R2 hf.law hg.law _ _ I (le_aug _ _ hc)⟩
  · simp only [RingHom.comp_apply,hf.gen,map_add,map_one,agree]
  · simp only [RingHom.comp_apply,hg.gen,map_add,map_one,agree]
  · rw [← dip_double L2 R2 hf.law (cp_map L2)]
    exact aug_mem _ _
  · rw [← dip_double L2 R2 hf.law (cp_map L2)]
    exact le_aug _ _ hH

structure IntegralAxis (f : D2 → S) : Prop where
  law : Powers f
  divides : ∀ a, f 1 - 1 ∣ f a - 1

theorem reduce_axis {f : D2 → S} (hf : IntegralAxis f) (ρ : S →+* Series2)
    {v : Bool} (e : ρ (f 1) = 1 + vr v) : Axis v (fun a => ρ (f a)) := by
  refine ⟨power_comap hf.law ρ,e,fun a => ?_⟩
  have h := map_dvd ρ (hf.divides a)
  rw [map_sub,map_sub,map_one,e,add_sub_cancel_left] at h
  exact h

theorem core_survives [Algebra D2 S] {f g : D2 → S} (hf : IntegralAxis f) (hg : IntegralAxis g)
    (ρ : S →+* Series2) (he : ρ (f 1) = 1 + vr false) (hk : ρ (g 1) = 1 + vr true) :
    ∃ (a b c d : D2) (z : S ⊗[D2] S) (I : Ideal E2) (P : S ⊗[D2] S →+* (E2 ⧸ I)),
      Binds (P.comp (lf S)) (P.comp (rt S)) f g a b c d ∧
      P z ≠ 0 ∧
      (∀ (U : Type) [CommRing U] (F : S ⊗[D2] S →+* U),
        Binds (F.comp (lf S)) (F.comp (rt S)) f g a b c d → 2 * F z = 0) := by
  have hf' := reduce_axis hf ρ he
  have hg' := reduce_axis hg ρ hk
  obtain ⟨a,b,c,d,_,_,_,_,hn⟩ := exists_parameters hf' hg'
  obtain ⟨u,hu⟩ := hf.divides a
  obtain ⟨v,hv⟩ := hg.divides b
  obtain ⟨w,hw⟩ := hf.divides c
  obtain ⟨z,hz⟩ := hg.divides d
  obtain ⟨P,hL,hR⟩ := tensor_map_exists (L2.comp ρ) (R2.comp ρ)
    (agree_base _ _ (cp_map L2))
  let I := core (dip L2 R2 (fun i => ρ (f i))) (dip L2 R2 (fun i => ρ (g i))) a b c d
  let Q := Ideal.Quotient.mk I
  refine ⟨a,b,c,d,packet f g a b c d u v w z, I,Q.comp P,?_,?_,?_⟩
  · rw [RingHom.comp_assoc,RingHom.comp_assoc,hL,hR]
    have h := core_binds hf' hg' a b c d
    simp only [Binds,RingHom.comp_apply,map_mul] at h ⊢
    exact h
  · rw [RingHom.comp_apply]
    apply mt Ideal.Quotient.eq_zero_iff_mem.mp
    have e : P (lf S (f 1-1)) = L2 (vr false) := by
      change P.comp (lf S) _ = _
      rw [hL,RingHom.comp_apply,map_sub ρ,map_one,he,add_sub_cancel_left]
    simp only [packet,map_mul P,map_sub P,map_pow P,e]
    exact hn _ _ _ _ (eval_bar_map hf.law hu ρ P hL hR he)
      (eval_bar_map hg.law hv ρ P hL hR hk) (eval_bar_map hf.law hw ρ P hL hR he)
      (eval_bar_map hg.law hz ρ P hL hR hk)
  · intro U i F h
    exact universal_two f g hf.law hg.law a b c d u v w z hu hv hw hz F h

end PadicBalance

-- 13. The ambient pro-2 group and its dense six-generator subgroup
namespace PadicBalance
open OMA.S_mo_300445 Topology Filter

abbrev G2 := Multiplicative (D2 × D2)
abbrev S2 := ↥(Completed D2 G2)

noncomputable def hor (a : D2) : G2 := Multiplicative.ofAdd (a,0)
noncomputable def ver (a : D2) : G2 := Multiplicative.ofAdd (0,a)

theorem hor_add (a b : D2) : hor (a+b) = hor a * hor b := by
  change Multiplicative.ofAdd (a+b,0) = Multiplicative.ofAdd ((a,0)+(b,0) : D2 × D2)
  simp
theorem ver_add (a b : D2) : ver (a+b) = ver a * ver b := by
  change Multiplicative.ofAdd (0,a+b) = Multiplicative.ofAdd ((0,a)+(0,b) : D2 × D2)
  simp

theorem tdisc : TotallyDisconnectedSpace G2 := by
  change TotallyDisconnectedSpace (D2 × D2)
  infer_instance

theorem contractD (a : D2) :
    Tendsto (fun n : ℕ => (2^n : ℕ) • a) atTop (𝓝 0) := by
  have h : ‖(2:D2)‖ < 1 := by
    have e := PadicInt.norm_p (p := 2)
    norm_num at e
    rw [e]
    norm_num
  have hh := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one h).mul_const a
  simpa only [zero_mul,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] using hh

theorem contractG (g : G2) :
    Tendsto (fun n : ℕ => g^(2^n)) atTop (𝓝 1) := by
  change Tendsto (fun n : ℕ => (g^(2^n)).toAdd) atTop (𝓝 (0 : D2 × D2))
  simp only [toAdd_pow]
  exact (contractD g.toAdd.1).prodMk_nhds (contractD g.toAdd.2)

theorem pro_two (U : OpenNormalSubgroup G2) : IsPGroup 2 (G2 ⧸ U.toSubgroup) := by
  intro x
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨n,hn⟩ := ((contractG g).eventually (U.toOpenSubgroup.isOpen.mem_nhds
    (show 1 ∈ U.toOpenSubgroup from U.one_mem))).exists
  refine ⟨n,?_⟩
  change (QuotientGroup.mk' U.toSubgroup g)^(2^n) = 1
  rw [← map_pow]
  exact (QuotientGroup.eq_one_iff _).mpr hn

noncomputable def six (a b c d : D2) : Set G2 :=
  {hor 1,ver 1,hor (a+a),hor (c+c),hor a * ver (-b),hor c * ver (-d)}

noncomputable def gamma (a b c d : D2) : Subgroup G2 :=
  Subgroup.closure (six a b c d)

theorem gamma_fg (a b c d : D2) : Group.FG (gamma a b c d) := by
  apply (Group.fg_iff_subgroup_fg _).mpr
  exact (Subgroup.fg_iff _).mpr ⟨six a b c d,rfl,by unfold six; simp⟩

theorem hor_nat (m : ℕ) : hor m = hor 1 ^ m := by
  induction m with
  | zero => rw [Nat.cast_zero,pow_zero]; rfl
  | succ m ih => rw [Nat.cast_succ,hor_add,ih,pow_succ]
theorem ver_nat (m : ℕ) : ver m = ver 1 ^ m := by
  induction m with
  | zero => rw [Nat.cast_zero,pow_zero]; rfl
  | succ m ih => rw [Nat.cast_succ,ver_add,ih,pow_succ]

theorem gamma_dense (a b c d : D2) : Dense (gamma a b c d : Set G2) := by
  have hd : DenseRange (fun n : ℕ => (n:D2)) := PadicInt.denseRange_natCast
  have h : DenseRange (fun t : ℕ × ℕ => Multiplicative.ofAdd ((t.1:D2),(t.2:D2))) :=
    hd.prodMap hd
  refine Dense.mono ?_ h
  rintro _ ⟨⟨m,n⟩,rfl⟩
  have hx : hor 1 ∈ gamma a b c d := Subgroup.subset_closure (by simp [six])
  have hy : ver 1 ∈ gamma a b c d := Subgroup.subset_closure (by simp [six])
  have hxy := (gamma a b c d).mul_mem ((gamma a b c d).pow_mem hx m)
    ((gamma a b c d).pow_mem hy n)
  rw [← hor_nat,← ver_nat] at hxy
  have e : hor m * ver n = Multiplicative.ofAdd ((m:D2),(n:D2)) := by
    rw [hor,ver,← ofAdd_add]
    simp
  rw [e] at hxy
  exact hxy

noncomputable def ge : G2 →* S2 where
  toFun := groupElement D2
  map_one' := by
    apply Subtype.ext
    funext U
    change (MonoidAlgebra.of _ _) (QuotientGroup.mk' U.toSubgroup 1) = 1
    rw [map_one,map_one]
  map_mul' a b := by
    apply Subtype.ext
    funext U
    change (MonoidAlgebra.of _ _) (QuotientGroup.mk' U.toSubgroup (a*b)) = _
    rw [map_mul,map_mul]
    rfl

theorem ge_hor : Powers (fun a => ge (hor a)) :=
  ⟨ge.map_one,fun a b => by rw [hor_add,map_mul]⟩
theorem ge_ver : Powers (fun a => ge (ver a)) :=
  ⟨ge.map_one,fun a b => by rw [ver_add,map_mul]⟩

end PadicBalance

-- 14. Integral divisibility by compactness over all open normal subgroups
namespace PadicBalance
open OMA.S_mo_300445

abbrev ON2 := OpenNormalSubgroup G2
abbrev Fib (U : ON2) := (G2 ⧸ U.toSubgroup) → D2
abbrev Bundle := (U : ON2) → Fib U

noncomputable def coord (U : ON2) : Stage D2 U ≃ₗ[D2] Fib U :=
  (MonoidAlgebra.coeffLinearEquiv D2).trans (Finsupp.linearEquivFunOnFinite D2 D2 _)

noncomputable def pack (w : S2) : Bundle := fun U => coord U (w.val U)

theorem continuous_coord_map {U V : ON2} (L : Stage D2 U →ₗ[D2] Stage D2 V) :
    Continuous (fun w : D2 × Bundle => coord V (L ((coord U).symm (w.2 U)))) :=
  ((coord V).toLinearMap.comp (L.comp (coord U).symm.toLinearMap)).continuous_on_pi.comp
    ((continuous_apply U).comp continuous_snd)

theorem continuous_ge {p : D2 → G2} (hc : Continuous p) (U : ON2) :
    Continuous (fun w : D2 × Bundle => coord U ((ge (p w.1)).val U)) := by
  have h : Continuous (fun a : G2 ⧸ U.toSubgroup => coord U (MonoidAlgebra.of D2 _ a)) :=
    continuous_of_discreteTopology
  exact h.comp (QuotientGroup.continuous_mk.comp (hc.comp continuous_fst))

theorem closed_range_mult {p : D2 → G2} (hc : Continuous p) (b : S2) :
    IsClosed {a | b ∣ ge (p a)-1} := by
  let P : Set (D2 × Bundle) := {w | ∀ (U V : ON2) (h : U ≤ V),
    coord V (transition D2 h ((coord U).symm (w.2 U))) = w.2 V}
  let Q : Set (D2 × Bundle) := {w | ∀ U : ON2,
    coord U (b.val U * (coord U).symm (w.2 U)) =
      coord U ((ge (p w.1)).val U) - coord U 1}
  have hp : IsClosed P := by
    unfold P
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun U => isClosed_iInter fun V => isClosed_iInter fun h =>
      isClosed_eq (continuous_coord_map (transition D2 h).toLinearMap)
        ((continuous_apply V).comp continuous_snd)
  have hq : IsClosed Q := by
    unfold Q
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun U => isClosed_eq
      (continuous_coord_map (LinearMap.mulLeft D2 (b.val U)))
      ((continuous_ge hc U).sub continuous_const)
  have he : {a | b ∣ ge (p a)-1} = Prod.fst '' (P ∩ Q) := by
    ext a
    constructor
    · rintro ⟨z,hz⟩
      refine ⟨(a,pack z),⟨?_,?_⟩,rfl⟩
      · intro U V h
        change coord V (transition D2 h ((coord U).symm (coord U (z.val U)))) =
          coord V (z.val V)
        rw [LinearEquiv.symm_apply_apply,z.property U V h]
      · intro U
        have e := congrArg (fun t : S2 => t.val U) hz
        change (ge (p a)).val U - 1 = b.val U * z.val U at e
        change coord U (b.val U * (coord U).symm (coord U (z.val U))) =
          coord U ((ge (p a)).val U) - coord U 1
        rw [LinearEquiv.symm_apply_apply,← e,map_sub]
    · rintro ⟨⟨a,u⟩,⟨hp',hq'⟩,rfl⟩
      have hu : ∀ (U V : ON2) (h : U ≤ V), transition D2 h ((coord U).symm (u U)) =
          (coord V).symm (u V) := by
        intro U V h
        apply (coord V).injective
        rw [LinearEquiv.apply_symm_apply]
        exact hp' U V h
      refine ⟨(⟨(fun U => (coord U).symm (u U)),hu⟩ : S2),?_⟩
      apply Subtype.ext
      funext U
      change (ge (p a)).val U - 1 = b.val U * (coord U).symm (u U)
      apply (coord U).injective
      rw [map_sub]
      exact (hq' U).symm
  rw [he]
  exact ((hp.inter hq).isCompact.image continuous_fst).isClosed

theorem integral_axis {p : D2 → G2} (hc : Continuous p) (h : Powers (fun a => ge (p a))) :
    IntegralAxis (fun a => ge (p a)) := by
  refine ⟨h,fun a => ?_⟩
  have hr : DenseRange (Nat.cast : ℕ → D2) := PadicInt.denseRange_natCast
  refine hr.induction_on (p := fun a => ge (p 1)-1 ∣ ge (p a)-1)
    a (closed_range_mult hc _) (fun n => ?_)
  have he : ge (p n) = ge (p 1) ^ n := power_nat h n
  rw [he]
  simpa only [one_pow] using sub_dvd_pow_sub_pow (ge (p 1)) 1 n

theorem int_hor : IntegralAxis (fun a => ge (hor a)) :=
  integral_axis (continuous_id.prodMk continuous_const) ge_hor

theorem int_ver : IntegralAxis (fun a => ge (ver a)) :=
  integral_axis (continuous_const.prodMk continuous_id) ge_ver

end PadicBalance

-- 15. Finite quotient characters for truncated power series
namespace PadicBalance
open OMA.S_mo_300445

noncomputable def vecIdeal (n : ℕ) : Ideal D2 := Ideal.span {(2:D2)^n}
theorem open_vec (n : ℕ) : IsOpen (vecIdeal n : Set D2) := by
  have he : (vecIdeal n : Set D2) = Metric.closedBall (0 : D2) ((2:ℝ)^(-(n:ℤ))) := by
    ext x
    rw [Metric.mem_closedBall,dist_zero_right]
    simpa [vecIdeal] using (PadicInt.norm_le_pow_iff_mem_span_pow x n).symm
  rw [he]
  exact IsUltrametricDist.isOpen_closedBall _ (by positivity)

noncomputable def grid (n : ℕ) : ON2 where
  carrier := {g | g.toAdd.1 ∈ vecIdeal n ∧ g.toAdd.2 ∈ vecIdeal n}
  one_mem' := ⟨Ideal.zero_mem _,Ideal.zero_mem _⟩
  mul_mem' := fun ha hb =>
    ⟨(vecIdeal n).add_mem ha.1 hb.1,(vecIdeal n).add_mem ha.2 hb.2⟩
  inv_mem' := fun ha => ⟨(vecIdeal n).neg_mem ha.1,(vecIdeal n).neg_mem ha.2⟩
  isOpen' := (open_vec n).prod (open_vec n)

theorem vec_mono {n m : ℕ} (h : m ≤ n) : vecIdeal n ≤ vecIdeal m :=
  (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton.mpr
    (pow_dvd_pow _ h))

theorem grid_mono {n m : ℕ} (h : m ≤ n) : grid n ≤ grid m :=
  fun _ hg => ⟨vec_mono h hg.1,vec_mono h hg.2⟩

noncomputable def baseIdeal : Ideal Series2 := Ideal.span (Set.range vr)
abbrev Tr (n : ℕ) := Series2 ⧸ (baseIdeal ^ n)
noncomputable def pr (n : ℕ) : Series2 →+* Tr n := Ideal.Quotient.mk _
noncomputable def xt (n : ℕ) (b : Bool) : Tr n := pr n (1+vr b)

theorem xt_period (n : ℕ) (b : Bool) : xt n b ^ (2^n) = 1 := by
  have := cp_series
  have hv : vr b ∈ baseIdeal := Ideal.subset_span (Set.mem_range_self b)
  have hm : vr b ^ (2^n) ∈ baseIdeal ^ n :=
    (baseIdeal^n).mem_of_dvd (pow_dvd_pow (vr b) (Nat.lt_two_pow_self (n := n)).le)
      (Ideal.pow_mem_pow hv n)
  have hz : pr n (vr b^(2^n)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hm
  rw [xt,← map_pow,add_pow_char_pow (p := 2),one_pow,map_add,hz,map_one,add_zero]

noncomputable def px (n : ℕ) (b : Bool) (a : D2) := xt n b ^ a.appr n

theorem appr_mod (n : ℕ) (x : D2) (a : ℕ) (ha : x-↑a ∈ vecIdeal n) :
    x.appr n ≡ a [MOD 2^n] := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  exact PadicInt.zmod_congr_of_sub_mem_span n x _ _ (PadicInt.appr_spec n x) ha

theorem appr_mem (n : ℕ) (x : D2) : x - ↑(x.appr n) ∈ vecIdeal n :=
  PadicInt.appr_spec n x

theorem px_eval (n : ℕ) (b : Bool) (x : D2) (a : ℕ) (ha : x-↑a ∈ vecIdeal n) :
    px n b x = xt n b ^ a := pow_eq_pow_of_modEq (appr_mod n x a ha) (xt_period n b)

theorem px_trivial {n : ℕ} (b : Bool) {x : D2} (hx : x ∈ vecIdeal n) :
    px n b x = 1 := by
  rw [px_eval n b x 0 (by simpa using hx),pow_zero]

theorem px_law (n : ℕ) (b : Bool) : Powers (px n b) := by
  refine ⟨px_trivial b (Ideal.zero_mem _),fun a c => ?_⟩
  change px n b (a+c) = xt n b ^ a.appr n * xt n b ^ c.appr n
  rw [← pow_add]
  apply px_eval
  rw [Nat.cast_add,add_sub_add_comm]
  exact (vecIdeal n).add_mem (appr_mem n a) (appr_mem n c)

noncomputable def pairPower (n : ℕ) : G2 →* Tr n where
  toFun := fun g => px n false g.toAdd.1 * px n true g.toAdd.2
  map_one' := by
    change px n false 0 * px n true 0 = 1
    rw [(px_law n false).zero,(px_law n true).zero,mul_one]
  map_mul' g h := by
    change px n false (g.toAdd.1+h.toAdd.1) * px n true (g.toAdd.2+h.toAdd.2) = _
    rw [(px_law n false).add,(px_law n true).add]
    ring

theorem grid_le_ker (n : ℕ) : (grid n).toSubgroup ≤ (pairPower n).ker := by
  intro g hg
  change px n false g.toAdd.1 * px n true g.toAdd.2 = 1
  rw [px_trivial _ hg.1,px_trivial _ hg.2,mul_one]

noncomputable def finitePower (n : ℕ) : (G2 ⧸ (grid n).toSubgroup) →* Tr n :=
  QuotientGroup.lift _ (pairPower n) (grid_le_ker n)

theorem px_step {m n : ℕ} (h : m ≤ n) (b : Bool) (a : D2) :
    Ideal.Quotient.factorPow baseIdeal h (px n b a) = px m b a := by
  rw [px, map_pow, px_eval m b a (a.appr n) (vec_mono h (appr_mem n a))]
  rfl

theorem pair_step {m n : ℕ} (h : m ≤ n) (g : G2) :
    Ideal.Quotient.factorPow baseIdeal h (pairPower n g) = pairPower m g := by
  change Ideal.Quotient.factorPow baseIdeal h (px n false g.toAdd.1 * px n true g.toAdd.2) =
    px m false g.toAdd.1 * px m true g.toAdd.2
  rw [map_mul,px_step,px_step]

theorem pair_hor (n : ℕ) : pairPower n (hor 1) = xt n false := by
  change px n false 1 * px n true 0 = _
  rw [(px_law n true).zero,mul_one,px_eval n false 1 1 (by simp),pow_one]

theorem pair_ver (n : ℕ) : pairPower n (ver 1) = xt n true := by
  change px n false 0 * px n true 1 = _
  rw [(px_law n false).zero,one_mul,px_eval n true 1 1 (by simp),pow_one]

end PadicBalance

-- 16. The ring homomorphism to two-variable power series
namespace PadicBalance
open OMA.S_mo_300445

noncomputable def digit (n : ℕ) : D2 →+* Tr n :=
  (pr n).comp ((algebraMap k2 Series2).comp PadicInt.toZMod)

noncomputable def evaluateStage (n : ℕ) : Stage D2 (grid n) →+* Tr n :=
  letI := (digit n).toAlgebra
  (MonoidAlgebra.lift D2 (Tr n) _ (finitePower n)).toRingHom

theorem evScalar (n : ℕ) (a : D2) :
    evaluateStage n (algebraMap D2 (Stage D2 (grid n)) a) = digit n a := by
  let := (digit n).toAlgebra
  exact (MonoidAlgebra.lift D2 (Tr n) _ (finitePower n)).commutes a

theorem evGroup (n : ℕ) (x : G2) :
    evaluateStage n ((ge x).val (grid n)) = pairPower n x := by
  let := (digit n).toAlgebra
  exact MonoidAlgebra.lift_of (finitePower n) (QuotientGroup.mk' (grid n).toSubgroup x)

theorem evStep {m n : ℕ} (h : m ≤ n) (x : Stage D2 (grid n)) :
    (Ideal.Quotient.factorPow baseIdeal h) (evaluateStage n x) =
    evaluateStage m (transition D2 (grid_mono h) x) := by
  induction x using MonoidAlgebra.induction_on with
  | of x =>
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
    change (Ideal.Quotient.factorPow baseIdeal h) (evaluateStage n ((ge g).val (grid n))) =
      evaluateStage m (transition D2 (grid_mono h) ((ge g).val (grid n)))
    rw [(ge g).property _ _ (grid_mono h),evGroup,evGroup,pair_step]
  | add a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]
  | smul r a ha =>
    rw [Algebra.smul_def,map_mul,map_mul,map_mul,map_mul,
      AlgHom.commutes,evScalar,evScalar,ha]
    rfl

noncomputable def stageAt (U : ON2) : S2 →+* Stage D2 U where
  toFun s := s.val U
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

noncomputable def finiteEv (n : ℕ) : S2 →+* Tr n :=
  (evaluateStage n).comp (stageAt (grid n))

theorem ev_compat {m n : ℕ} (h : m ≤ n) :
    (Ideal.Quotient.factorPow baseIdeal h).comp (finiteEv n) = finiteEv m := by
  apply RingHom.ext
  intro z
  change (Ideal.Quotient.factorPow baseIdeal h) (evaluateStage n (z.val (grid n))) =
    evaluateStage m (z.val (grid m))
  rw [evStep,z.property]

theorem baseComplete : IsAdicComplete baseIdeal Series2 := by
  unfold baseIdeal vr
  infer_instance

noncomputable def rho : S2 →+* Series2 :=
  letI := baseComplete
  IsAdicComplete.liftRingHom baseIdeal finiteEv ev_compat

theorem rho_eval (x : G2) (s : Series2)
    (h : ∀ n, pairPower n x = pr n s) : rho (ge x) = s := by
  have := baseComplete
  apply sub_eq_zero.mp
  apply IsHausdorff.haus' (I := baseIdeal)
  intro n
  rw [SModEq.sub_mem,sub_zero,Ideal.smul_eq_mul,Ideal.mul_top,← Ideal.Quotient.eq]
  rw [rho, IsAdicComplete.mk_liftRingHom]
  exact (evGroup n x).trans (h n)

theorem rho_hor : rho (ge (hor 1)) = 1 + vr false :=
  rho_eval _ _ pair_hor

theorem rho_ver : rho (ge (ver 1)) = 1 + vr true :=
  rho_eval _ _ pair_ver

end PadicBalance

-- 17. The balanced submodule and the final witness
namespace PadicBalance
open TensorProduct OMA.S_mo_300445

abbrev ST := S2 ⊗[D2] S2

noncomputable def bal (H : Subgroup G2) : Submodule D2 ST := balancedRelations D2 H

noncomputable def inside (H : Subgroup G2) : Ideal ST where
  carrier := {z | ∀ w : ST, z*w ∈ bal H}
  zero_mem' := fun w => by rw [zero_mul]; exact (bal H).zero_mem
  add_mem' := fun h₁ h₂ w => by rw [add_mul]; exact (bal H).add_mem (h₁ w) (h₂ w)
  smul_mem' r z hz w := by
    rw [smul_eq_mul,mul_comm r,mul_assoc]
    exact hz (r*w)

theorem inside_le {H : Subgroup G2} {z : ST} (h : z ∈ inside H) : z ∈ bal H := by
  have he : z*1 ∈ bal H := h 1
  rwa [mul_one] at he

theorem balanced_mul {S : Type} [CommRing S] [Algebra D2 S] (a b t : S) :
    (lf S t - rt S t) * (a ⊗ₜ[D2] b) =
      (a*t) ⊗ₜ[D2] b - a ⊗ₜ[D2] (t*b) := by
  change (t ⊗ₜ[D2] (1:S) - (1:S) ⊗ₜ[D2] t) * _ = _
  rw [sub_mul,Algebra.TensorProduct.tmul_mul_tmul,Algebra.TensorProduct.tmul_mul_tmul,
    one_mul,one_mul,mul_comm t a]

set_option synthInstance.maxSize 512 in
theorem inside_delta {H : Subgroup G2} {x : G2} (hx : x ∈ H) :
    lf S2 (ge x)-rt S2 (ge x) ∈ inside H := by
  intro w
  induction w using TensorProduct.inductionOn with
  | tmul a b =>
    rw [balanced_mul a b (ge x)]
    exact Submodule.subset_span ⟨a,b,⟨x,hx⟩,rfl⟩
  | add w z hw hz => rw [mul_add]; exact (bal H).add_mem hw hz

theorem inside_binds (a b c d : D2) :
    let P := Ideal.Quotient.mk (inside (gamma a b c d))
    Binds (P.comp (lf S2)) (P.comp (rt S2)) (fun t => ge (hor t)) (fun t => ge (ver t))
      a b c d := by
  intro P
  have h (x : G2) (hx : x ∈ six a b c d) :
      P.comp (lf S2) (ge x) = P.comp (rt S2) (ge x) :=
    Ideal.Quotient.eq.mpr (inside_delta (Subgroup.subset_closure hx))
  refine ⟨h _ (by simp [six]),h _ (by simp [six]),h _ (by simp [six]),h _ (by simp [six]),?_,?_⟩
  · rw [← map_mul]
    exact h _ (by simp [six])
  · rw [← map_mul]
    exact h _ (by simp [six])

variable {T : Type} [CommRing T]

theorem same_inv {L R : S2 →+* T} {x : G2} (h : L (ge x) = R (ge x)) :
    L (ge (x⁻¹)) = R (ge (x⁻¹)) := by
  have hl : L (ge (x⁻¹)) * L (ge x) = 1 := by rw [← map_mul,← map_mul,inv_mul_cancel,map_one,map_one]
  have hr : R (ge x) * R (ge (x⁻¹)) = 1 := by rw [← map_mul,← map_mul,mul_inv_cancel,map_one,map_one]
  calc
    _ = L (ge (x⁻¹)) * (R (ge x)*R (ge (x⁻¹))) := by rw [hr,mul_one]
    _ = _ := by rw [← h,← mul_assoc,hl,one_mul]

theorem same_gamma {L R : S2 →+* T} {a b c d : D2}
    (h : Binds L R (fun t => ge (hor t)) (fun t => ge (ver t)) a b c d)
    (x : G2) (hx : x ∈ gamma a b c d) : L (ge x) = R (ge x) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    simp only [six,Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
    · exact h₁
    · exact h₂
    · exact h₃
    · exact h₄
    · rw [map_mul]; exact h₅
    · rw [map_mul]; exact h₆
  | one => rw [map_one,map_one,map_one]
  | mul x y _ _ h₁ h₂ => rw [map_mul,map_mul,map_mul,h₁,h₂]
  | inv _ _ ih => exact same_inv ih

theorem tensor_factors (a b : S2) : a ⊗ₜ[D2] b = lf S2 a * rt S2 b := by
  change _ = (a ⊗ₜ[D2] (1:S2)) * ((1:S2) ⊗ₜ[D2] b)
  rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]

set_option synthInstance.maxSize 512 in
theorem vanish_bal {a b c d : D2} (P : ST →+* T)
    (h : Binds (P.comp (lf S2)) (P.comp (rt S2)) (fun t => ge (hor t)) (fun t => ge (ver t))
      a b c d) {z : ST} (hz : z ∈ bal (gamma a b c d)) : P z = 0 := by
  induction hz using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨u,v,x,rfl⟩ := hw
    change P ((u * ge x.val) ⊗ₜ[D2] v - u ⊗ₜ[D2] (ge x.val * v)) = 0
    have he : P (lf S2 (ge x.val)) = P (rt S2 (ge x.val)) := same_gamma h x.val x.property
    rw [tensor_factors,tensor_factors,map_sub,map_mul (lf S2),map_mul (rt S2)]
    simp only [map_mul P,he,mul_assoc,sub_self]
  | zero => exact map_zero _
  | add x y _ _ h₁ h₂ => rw [map_add,h₁,h₂,add_zero]
  | smul r u _ hu => rw [Algebra.smul_def r u,map_mul,hu,mul_zero]

theorem two_inside {S : Type} [CommRing S] [Algebra D2 S] {f g : D2 → S}
    {a b c d : D2} (z : S ⊗[D2] S) (I : Ideal (S ⊗[D2] S))
    (h : Binds ((Ideal.Quotient.mk I).comp (lf S)) ((Ideal.Quotient.mk I).comp (rt S))
      f g a b c d)
    (ht : ∀ (U : Type) [CommRing U] (F : S ⊗[D2] S →+* U),
        Binds (F.comp (lf S)) (F.comp (rt S)) f g a b c d → 2 * F z = 0) :
    (2:ℕ) • z ∈ I := by
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [two_smul,map_add,← two_mul]
  exact ht _ _ h

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 480000 in
theorem witness :
    ∃ (Γ : Subgroup G2) (_ : Group.FG Γ), Dense (Γ : Set G2) ∧
      ∃ z : ST, (2 : ℕ) • z ∈ balancedRelations D2 Γ ∧ z ∉ balancedRelations D2 Γ := by
  obtain ⟨a,b,c,d,z,I,P,h,hz,ht⟩ := core_survives int_hor int_ver rho rho_hor rho_ver
  refine ⟨gamma a b c d,gamma_fg a b c d,gamma_dense a b c d,z,?_,
    fun hm => hz (vanish_bal (T := E2 ⧸ I) (a := a) (b := b) (c := c) (d := d) P h hm)⟩
  exact inside_le (two_inside z (inside (gamma a b c d)) (inside_binds a b c d) ht)

end PadicBalance

open PadicBalance

theorem OMA.disproof : ¬ OMA.S_mo_300445.Target := by
  intro h
  obtain ⟨Γ,hΓ,hd,z,hz,hn⟩ := witness
  exact hn (@h 2 inferInstance G2 _ _ _ _ _ tdisc pro_two Γ hΓ hd 2 z (by decide) hz)
