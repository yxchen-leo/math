module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Logic.PowersOfTwo.FieldExtension

/-!
# Signed relations and simultaneous rescaling

A tuple gives a zero sum with signs fixed in advance. Extending the
automorphism preserves this equality in the generated field. Multiplying
all coordinates by a common fraction also preserves it, a fact that can
be expressed internally by cross-multiplication.
-/

@[expose] public section
noncomputable section
namespace MonoidTrace
open FirstOrder FirstOrder.Language OMA.S_mo_484017
set_option autoImplicit false

variable {ι κ : Type} {D : Submonoid ℂ}

lemma balance_zero {s : Finset ι} {c : ι → Bool} {v : ι → D} :
    balance s c v = 0 ↔
      (∑ i ∈ s, if c i then includeD D (v i) else -(includeD D (v i))) = 0 := by
  let t := ∑ i ∈ s, if c i then includeD D (v i) else -(includeD D (v i))
  have eq : balance s c v = (t:ℂ) := by
    unfold balance t
    change _ = (generated D).subtype _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    split <;> rfl
  rw [eq]
  exact ⟨fun h => Subtype.ext h,fun h => congrArg (fun a : generated D => (a:ℂ)) h⟩

theorem AutomorphismsExtend.preserve (h : AutomorphismsExtend D) (e : D ≃[arithmeticLanguage] D)
    {s : Finset ι} {c : ι → Bool} {v : ι → D} (z : balance s c v = 0) :
    balance s c (e ∘ v) = 0 := by
  obtain ⟨F,hF⟩ := h e
  rw [balance_zero] at z ⊢
  unfold Extends at hF
  have b := congrArg F z
  simpa only [map_zero,map_sum,apply_ite F,map_neg,hF,Function.comp_def] using b

lemma val_ne (hz : (0:ℂ) ∉ D) (x : D) : (x:ℂ) ≠ 0 := fun h => hz (h ▸ x.property)

theorem proportional.transfer (hz : (0:ℂ) ∉ D) {s : Finset ι} {u v : ι → D}
    (h : proportional s u v) {c : ι → Bool} (z : balance s c u = 0) :
    balance s c v = 0 := by
  rcases s.eq_empty_or_nonempty with he|⟨j,hj⟩
  · simp [he,balance]
  have eq : balance s c v * (u j : ℂ) = balance s c u * (v j : ℂ) := by
    rw [balance,balance,Finset.sum_mul,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    have t : (u i:ℂ) * (v j:ℂ) = (u j:ℂ) * (v i:ℂ) :=
      congrArg (fun d : D => (d:ℂ)) (h ⟨i,hi⟩ ⟨j,hj⟩)
    split <;> simp only [neg_mul,t,mul_comm (v i : ℂ)]
  rw [z,zero_mul] at eq
  exact (mul_eq_zero.mp eq).resolve_right (val_ne hz _)

theorem proportional.of_ratios (hz : (0:ℂ) ∉ D) {s : Finset ι} {u v : ι → D} (k : ↥s)
    (h : (fun i : ↥s => (u i:ℂ) / (u k:ℂ)) = (fun i : ↥s => (v i:ℂ) / (v k:ℂ))) :
    proportional s u v := by
  have eq (i : ↥s) : (u i:ℂ) * (v k:ℂ) = (v i:ℂ) * (u k:ℂ) :=
    (div_eq_div_iff (val_ne hz _) (val_ne hz _)).mp (congrFun h i)
  intro i j
  apply Subtype.ext
  change (u i:ℂ) * (v j:ℂ) = (u j:ℂ) * (v i:ℂ)
  apply mul_right_cancel₀ (val_ne hz (v k))
  rw [mul_right_comm,eq i,mul_right_comm (u j:ℂ),eq j]
  ring

end MonoidTrace
end
