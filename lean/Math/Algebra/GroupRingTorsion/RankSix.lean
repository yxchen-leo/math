module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Algebra.GroupRingTorsion.TorsionPlane

/-! The six chosen elements freely generate their abstract subgroup. -/

@[expose] public section

namespace PadicBalance

abbrev Zsix := Multiplicative (Fin 6 → ℤ)

/-- The six integer exponents in the order of the generators defining gamma. -/
noncomputable def word (a b c d : D2) : Zsix →* G2 where
  toFun v :=
    hor 1 ^ v.toAdd 0 * ver 1 ^ v.toAdd 1 *
    hor (a+a) ^ v.toAdd 2 * hor (c+c) ^ v.toAdd 3 *
    (hor a * ver (-b)) ^ v.toAdd 4 * (hor c * ver (-d)) ^ v.toAdd 5
  map_one' := by simp
  map_mul' v w := by
    simp [zpow_add]
    ac_rfl

theorem word_injective {a b c d : D2} (hc : Avoid 0 c) (hd : Avoid 0 d)
    (ha : Avoid c a) (hb : Avoid d b) : Function.Injective (word a b c d) := by
  rw [injective_iff_map_eq_one]
  intro v hv
  have h := congrArg (fun g : G2 => g.toAdd) hv
  simp [word, hor, ver, zsmul_eq_mul] at h
  have hy := no_relation hd hb (i := v.toAdd 1) (j := -v.toAdd 5) (k := -v.toAdd 4)
    (by simpa only [Int.cast_neg, neg_mul, add_right_comm] using h.2)
  simp only [neg_eq_zero] at hy
  have hx := no_relation hc ha (i := v.toAdd 0)
    (j := v.toAdd 3 + v.toAdd 3) (k := v.toAdd 2 + v.toAdd 2)
    (by simpa [hy.2.1, hy.2.2, add_mul, add_right_comm] using h.1)
  apply Multiplicative.toAdd.injective
  funext i
  change v.toAdd i = 0
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem word_range (a b c d : D2) : (word a b c d).range = gamma a b c d := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    simp only [word, MonoidHom.coe_mk, OneHom.coe_mk]
    repeat' apply Subgroup.mul_mem
    all_goals apply Subgroup.zpow_mem
    all_goals apply Subgroup.subset_closure
    all_goals simp [six]
  · apply (Subgroup.closure_le _).mpr
    simp only [six, Set.insert_subset_iff, Set.singleton_subset_iff]
    let e := fun i : Fin 6 => Multiplicative.ofAdd (fun j : Fin 6 => if j = i then (1 : ℤ) else 0)
    refine ⟨⟨e 0, ?_⟩, ⟨e 1, ?_⟩, ⟨e 2, ?_⟩, ⟨e 3, ?_⟩, ⟨e 4, ?_⟩, ⟨e 5, ?_⟩⟩
    all_goals simp [word, e]

/-- The chosen dense subgroup is abstractly free abelian of rank six. -/
theorem gamma_rank {a b c d : D2} (hc : Avoid 0 c) (hd : Avoid 0 d)
    (ha : Avoid c a) (hb : Avoid d b) : Nonempty (Zsix ≃* gamma a b c d) :=
  ⟨(MonoidHom.ofInjective (word_injective hc hd ha hb)).trans
    (MulEquiv.subgroupCongr (word_range a b c d))⟩

end PadicBalance
