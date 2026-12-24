module

-- Math collection. Rebased project imports. Qualified OMA.disproof as OMA.S_mo_484017.disproof to avoid collisions between catalogue problems. See notices/sources.json.

public import Math.Logic.PowersOfTwo.DyadicPowers

/-!
# Complex parameters for powers of two

Binary carrying proves the parameter-free case. Repeated doubling defines
each power of two without a parameter. The general criterion then eliminates
all ambient complex parameters.
-/

@[expose] public section
noncomputable section
namespace DyadicTrace

open OMA.S_mo_484017 FirstOrder MonoidTrace
set_option autoImplicit false

def dyadicMonoid : Submonoid ℂ where
  carrier := powersOfTwo
  one_mem' := ⟨0,pow_zero _⟩
  mul_mem' := by
    rintro _ _ ⟨m,rfl⟩ ⟨n,rfl⟩
    exact ⟨m+n,pow_add _ _ _⟩

theorem dyadic_parameters : Parameters dyadicMonoid := by
  apply dyadic_all
  · exact ⟨1,pow_one _⟩
  · rintro _ ⟨n,rfl⟩
    exact ⟨(n:ℤ),zpow_natCast _ _⟩

theorem internalize {ι : Type} (φ : expandedLanguage.Formula ι) :
    Ar (fun v : ι → D => φ.Realize (fun i => dv (v i))) :=
  dyadic_parameters.plain.sums.internalize (Set.countable_range _) φ

theorem with_parameters {ι κ : Type} (φ : expandedLanguage.Formula (ι ⊕ κ)) (z : κ → ℂ) :
    Ar (fun v : ι → D => φ.Realize (Sum.elim (fun i => dv (v i)) z)) :=
  dyadic_parameters ι κ φ z

end DyadicTrace
end

theorem OMA.S_mo_484017.disproof : ¬ OMA.S_mo_484017.Target := by
  rintro ⟨n,φ,no⟩
  obtain ⟨ψ,hψ⟩ := DyadicTrace.internalize φ
  exact no ⟨ψ,fun v => (hψ v).symm⟩
