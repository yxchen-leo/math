module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Logic.PowersOfTwo.PowersSpec

@[expose] public section

namespace ExponentPlane

/-- The inverse image of the positive cone is the full exponent monoid. -/
theorem project_iff (v : ℤ × ℤ) :
    positive (project v) ↔ 0 < v.1 ∨ (v.1 = 0 ∧ (5 : ℤ) ∣ v.2) := by
  simp [positive, project, Prod.ext_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- Residue two modulo five, with index coprime to any prescribed factorial. -/
theorem liftScalar (n : ℕ) :
    ∃ k : ℕ, (k : ZMod 5) = 2 ∧ k.Coprime n.factorial :=
  letI : NeZero (5 * n.factorial) := ⟨mul_ne_zero (NeZero.ne 5) (Nat.factorial_ne_zero n)⟩
  (ZMod.unitsMap_surjective (dvd_mul_right 5 n.factorial)
    (ZMod.unitOfCoprime 2 (by decide))).elim fun u e =>
    ⟨(u.val).val,
      (ZMod.natCast_val u.val).trans
        ((ZMod.unitsMap_val _ u).symm.trans
          ((congrArg Units.val e).trans ((ZMod.coe_unitOfCoprime _ _).trans Nat.cast_ofNat))),
      (Nat.coprime_mul_iff_right.mp (ZMod.val_coe_unit_coprime u)).2⟩

/-- No automorphism of the whole exponent group induces this quotient map. -/
theorem noLift (e : (ℤ × ℤ) ≃+ (ℤ × ℤ)) (h : ∀ v, project (e v) = beta (project v)) :
    False := by
  obtain ⟨x, hx⟩ := e.surjective (0, 1)
  have h₁ : x.1 = 0 := (congrArg Prod.fst (h x)).symm.trans (congrArg Prod.fst hx)
  have he : x.2 • ((0, 1) : ℤ × ℤ) = x :=
    Prod.ext ((smul_zero x.2).trans h₁.symm) (by simp)
  have hk : (e (0,1)).2 * x.2 = 1 :=
    (mul_comm _ _).trans
      (congrArg Prod.snd ((map_zsmul e x.2 ((0,1) : ℤ × ℤ)).symm.trans
        ((congrArg e he).trans hx)))
  have hr : ((e (0,1)).2 : ZMod 5) = 2 := by
    simpa [project, beta] using congrArg Prod.snd (h (0, 1))
  have h5 : ¬ (((1 : ℤ) : ZMod 5) = 2 ∨ (((-1) : ℤ) : ZMod 5) = 2) := by decide
  exact h5 ((Int.eq_one_or_neg_one_of_mul_eq_one hk).imp
    (fun a => (congrArg (Int.cast (R := ZMod 5)) a.symm).trans hr) (fun a => (congrArg (Int.cast (R := ZMod 5)) a.symm).trans hr))

/-- Multiplication by three on the finite coordinate is inverse to beta. -/
def inverse (w : ℤ × ZMod 5) : ℤ × ZMod 5 := (w.1, 3 * w.2)

lemma left_inverse (w : ℤ × ZMod 5) : inverse (beta w) = w :=
  Prod.ext rfl ((mul_assoc (3 : ZMod 5) 2 w.2).symm.trans
    ((congrArg (· * w.2) (show (3 : ZMod 5) * 2 = 1 from by decide)).trans (one_mul _)))

lemma right_inverse (w : ℤ × ZMod 5) : beta (inverse w) = w :=
  (show beta (inverse w) = inverse (beta w) from
    Prod.ext rfl (mul_left_comm (2 : ZMod 5) 3 w.2)).trans (left_inverse w)

lemma beta_positive (w : ℤ × ZMod 5) : positive (beta w) ↔ positive w :=
  or_congr Iff.rfl (show beta w = 0 ↔ w = 0 from
    ⟨fun h => (left_inverse w).symm.trans
      ((congrArg inverse h).trans (Prod.ext rfl (mul_zero _))),
     fun h => h.symm ▸ Prod.ext rfl (mul_zero _)⟩)

/-- The quotient map is additive, bijective and preserves the positive cone. -/
theorem quotientSymmetry :
    Function.Bijective beta ∧ (∀ x y, beta (x + y) = beta x + beta y) ∧
    (∀ w, positive (beta w) ↔ positive w) ∧ ∀ m, beta (m, 0) = (m, 0) :=
  ⟨⟨Function.LeftInverse.injective left_inverse, Function.RightInverse.surjective right_inverse⟩,
    fun _ _ => Prod.ext rfl (mul_add _ _ _), beta_positive,
    fun _ => Prod.ext rfl (mul_zero _)⟩

lemma scale_projects {k : ℕ} (h : (k : ZMod 5) = 2) (v : ℤ × ℤ) :
    project (scale k v) = beta (project v) := by
  simp [project, scale, beta, h]

lemma nonzero {k : ℕ} (h : (k : ZMod 5) = 2) : k ≠ 0 :=
  fun e =>
    (show (0 : ZMod 5) ≠ 2 from by decide) (((congrArg Nat.cast e).trans Nat.cast_zero).symm.trans h)

lemma scale_injective {k : ℕ} (h : (k : ZMod 5) = 2) : Function.Injective (scale k) :=
  have hk := nonzero h
  fun a b e =>
    have e₁ := congrArg Prod.fst e
    have e₂ : (k : ℤ) * a.2 = k * b.2 := congrArg Prod.snd e
    Prod.ext e₁ (mul_left_cancel₀ (Nat.cast_ne_zero.mpr hk) e₂)

lemma scale_image (k : ℕ) (v : ℤ × ℤ) :
    (∃ u, scale k u = v) ↔ (k : ℤ) ∣ v.2 :=
  ⟨fun ⟨u, e⟩ => ⟨u.2, (congrArg Prod.snd e).symm⟩,
    fun ⟨a, e⟩ => ⟨(v.1, a), Prod.ext rfl e.symm⟩⟩

private def residue (k : ℕ) : (ℤ × ℤ) →+ ZMod k where
  toFun v := v.2
  map_zero' := Int.cast_zero
  map_add' v w := Int.cast_add v.2 w.2

/-- The exact index of the image is the multiplier. -/
theorem scale_index (k : ℕ) [NeZero k] : (scaleHom k).range.index = k :=
  have eq : (scaleHom k).range = (residue k).ker :=
    SetLike.ext fun v => AddMonoidHom.mem_range.trans
      (show (∃ u, scale k u = v) ↔ ((v.2 : ZMod k) = 0) from
        Iff.trans
          (scale_image k v)
          (ZMod.intCast_zmod_eq_zero_iff_dvd v.2 k).symm)
  have surj : Function.Surjective (residue k) := fun y =>
    (ZMod.intCast_surjective y).elim fun z e => ⟨(0,z),e⟩
  (congrArg AddSubgroup.index eq).trans ((AddSubgroup.index_ker _).trans (by
    rw [(residue k).range_eq_top_of_surjective surj, AddSubgroup.card_top,
        Nat.card_eq_fintype_card, ZMod.card]))

/-- Finite-index embeddings approximating the quotient map, uniformly in n. -/
theorem approximants (n : ℕ) :
    ∃ k : ℕ, (k : ZMod 5) = 2 ∧ k.Coprime n.factorial ∧
      (scaleHom k).range.index = k ∧ Function.Injective (scale k) ∧
      (∀ v w, scale k (v + w) = scale k v + scale k w) ∧
      (∀ m, scale k (m, 0) = (m, 0)) ∧
      (∀ v, project (scale k v) = beta (project v)) ∧
      (∀ v, positive (project (scale k v)) ↔ positive (project v)) ∧
      ∀ v, (∃ u, scale k u = v) ↔ (k : ℤ) ∣ v.2 :=
  (liftScalar n).elim fun k ⟨h, hp⟩ =>
    letI : NeZero k := ⟨nonzero h⟩
    ⟨k, h, hp, scale_index k, scale_injective h,
      fun _ _ => Prod.ext rfl (mul_add _ _ _),
      fun _ => Prod.ext rfl (mul_zero _), scale_projects h,
      fun v => (iff_of_eq (congrArg positive (scale_projects h v))).trans (beta_positive _),
      scale_image k⟩

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {x : K}

private lemma half_term (hx : 2 ≤ x) {a b : ℤ} (e : x ^ a + x ^ b = 1) :
    x = 2 ∧ a = -1 :=
  have h : 1 < x := lt_of_lt_of_le one_lt_two hx
  have hp : 0 < x := zero_lt_one.trans h
  have bound {i j : ℤ} (hij : x ^ i + x ^ j = 1) : x ^ i ≤ x⁻¹ :=
    have hi : i < 0 := (zpow_lt_one_iff_right₀ h).mp
      ((lt_add_of_pos_right _ (zpow_pos hp j)).trans_eq hij)
    (zpow_le_zpow_right₀ h.le (Int.le_sub_one_iff.mpr hi)).trans_eq (zpow_neg_one _)
  have inv : x⁻¹ ≤ 1/2 := (inv_anti₀ zero_lt_two hx).trans_eq (one_div 2).symm
  have ha := bound e
  have hb := (bound ((add_comm _ _).trans e)).trans inv
  have eq : x^a = 1/2 := eq_of_le_of_not_lt (ha.trans inv) fun lt =>
    (add_lt_add_of_lt_of_le lt hb).ne (e.trans (add_halves _).symm)
  have ea : x ^ a = x⁻¹ := ha.antisymm (inv.trans_eq eq.symm)
  ⟨inv_injective ((ea.symm.trans eq).trans (one_div _)),
    (zpow_right_strictMono₀ h).injective (ea.trans (zpow_neg_one x).symm)⟩

/-- The unit equation for a cyclic group generated by an element at least two. -/
theorem twoPowers (hx : 2 ≤ x) (a b : ℤ) :
    x ^ a + x ^ b = 1 ↔ x = 2 ∧ a = -1 ∧ b = -1 :=
  ⟨fun e => ⟨(half_term hx e).1, (half_term hx e).2,
      (half_term hx ((add_comm _ _).trans e)).2⟩,
    fun ⟨e, ha, hb⟩ => by simp only [e, ha, hb, zpow_neg_one, ← one_div, add_halves]⟩

end ExponentPlane
