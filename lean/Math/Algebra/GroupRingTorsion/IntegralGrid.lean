module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Algebra.GroupRingTorsion.TorsionGrid

/-!
# Integral identities and a criterion for a countable direct sum

The order is arbitrary. The last theorem assumes that the corner has the
required order after reduction. The existence proof at two is separate.
-/

@[expose] public section

namespace IntegralGrid

variable {E : Type} [CommRing E]

/-- The remainder after the constant and linear terms is a multiple of z squared.
No cancellation or division in E is needed. -/
theorem binomial_remainder (m : ℕ) (z : E) :
    ∃ g : E, (1 + z) ^ m - 1 = (m : E) * z + z ^ 2 * g := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨g, hg⟩ := ih
    refine ⟨g * (1 + z) + (m : E), ?_⟩
    rw [pow_succ, Nat.cast_succ]
    linear_combination (1 + z) * hg

/-- The identities for one entry of the integral grid before imposing
the last two relations. Here q and v stand for x^j and y^k. -/
theorem entry_identities (q v m B₁ B₂ C₁ C₂ g₁ g₂ : E)
    (h₁ : q * B₁ = v * C₁) (h₂ : q * B₂ = v * C₂) :
    let T := q * (B₁ ^ 2 * C₂ * g₁ - B₂ ^ 2 * C₁ * g₂)
    let H₁ := m * (q * B₁) + (q * B₁) ^ 2 * g₁
    let H₂ := m * (q * B₂) + (q * B₂) ^ 2 * g₂
    q * T = H₁ * C₂ - H₂ * C₁ ∧
    v * T = H₁ * B₂ - H₂ * B₁ ∧
    T = v * C₁ * C₂ * (B₁ * g₁ - B₂ * g₂) := by
  refine ⟨?_, ?_, ?_⟩
  · linear_combination m * C₁ * h₂ - m * C₂ * h₁
  · linear_combination q * B₂ ^ 2 * g₂ * h₁ - q * B₁ ^ 2 * g₁ * h₂
  · linear_combination B₁ * C₂ * g₁ * h₁ - B₂ * C₁ * g₂ * h₂

/-- Annihilation in the balanced quotient. In particular the last
identity is integral and does not use cancellation of m. -/
theorem annihilation (q v m B₁ B₂ C₁ C₂ g₁ g₂ : E)
    (h₁ : q * B₁ = v * C₁) (h₂ : q * B₂ = v * C₂)
    (h₃ : m * (q * B₁) + (q * B₁) ^ 2 * g₁ = 0)
    (h₄ : m * (q * B₂) + (q * B₂) ^ 2 * g₂ = 0) :
    let T := q * (B₁ ^ 2 * C₂ * g₁ - B₂ ^ 2 * C₁ * g₂)
    q * T = 0 ∧ v * T = 0 ∧ m * T = 0 := by
  obtain ⟨hx, hy, ht⟩ := entry_identities q v m B₁ B₂ C₁ C₂ g₁ g₂ h₁ h₂
  simp only [h₃, h₄, zero_mul, sub_zero] at hx hy
  refine ⟨hx, hy, ?_⟩
  rw [← h₁] at ht
  linear_combination (m + q * B₁ * g₁) * ht +
    C₂ * (B₁ * g₁ - B₂ * g₂) * h₃ - B₁ * g₁ * hx

/-- The rectangular shifts reduce independence at every order m to the
order of a single corner modulo m. Indices in Lean start at zero. -/
theorem direct_sum (m : ℕ) (hm : 1 < m) (x y : E) (z : ℕ × ℕ → E)
    (h₀ : ∀ t, m • z t = 0)
    (hx : ∀ i j, x ^ (i+1) * z (i,j) = 0)
    (hy : ∀ i j, y ^ (j+1) * z (i,j) = 0)
    (ht : ∀ i j, x ^ i * y ^ j * z (i,j) = z (0,0))
    (hc : ∀ c : ℕ, 0 < c → c < m → ∀ w, c • z (0,0) ≠ m • w) :
    ∃ f : ((ℕ × ℕ) →₀ ZMod m) →+ E,
      (∀ t, f (Finsupp.single t 1) = z t) ∧ Function.Injective f ∧
      ∀ u, u ≠ 0 → ∀ w : E, f u ≠ m • w := by
  let g (t : ℕ × ℕ) : ZMod m →+ E :=
    ZMod.lift m ⟨zmultiplesHom E (z t), by
      simpa only [zmultiplesHom_apply, natCast_zsmul] using h₀ t⟩
  have : NeZero m := ⟨(lt_trans Nat.zero_lt_one hm).ne'⟩
  have eval (t : ℕ × ℕ) (c : ZMod m) : g t c = c.val • z t := by
    have hn : ((c.val : ℤ) : ZMod m) = c :=
      (Int.cast_natCast c.val).trans (ZMod.natCast_zmod_val c)
    conv_lhs => rw [← hn]
    simp only [g, ZMod.lift_coe, zmultiplesHom_apply, natCast_zsmul]
  have hi (u : (ℕ × ℕ) →₀ ZMod m) (hu : u ≠ 0) (w : E) :
      Finsupp.liftAddHom g u ≠ m • w := by
    obtain ⟨⟨i,j⟩, hmem, hmax⟩ := u.support.exists_max_image (fun t => t.1 + t.2)
      (Finsupp.support_nonempty_iff.mpr hu)
    intro he
    have h := congrArg (fun e : E => x ^ i * y ^ j * e) he
    simp only [Finsupp.liftAddHom_apply, Finsupp.sum, eval, Finset.mul_sum, mul_smul_comm] at h
    rw [Finset.sum_eq_single_of_mem (i,j) hmem, ht] at h
    · exact hc _ (ZMod.val_pos.mpr (Finsupp.mem_support_iff.mp hmem)) (ZMod.val_lt _) _ h
    rintro ⟨a,b⟩ hab hne
    have hle : a + b ≤ i + j := hmax _ hab
    by_cases ha : a < i
    · rw [mul_comm (x ^ i), mul_assoc, PadicBalance.grid_shift (hx a b) ha, mul_zero, smul_zero]
    have hdiff : ¬(a = i ∧ b = j) := fun h => hne (Prod.ext h.1 h.2)
    have hb : b < j := by omega
    rw [mul_assoc, PadicBalance.grid_shift (hy a b) hb, mul_zero, smul_zero]
  refine ⟨Finsupp.liftAddHom g, ?_, (injective_iff_map_eq_zero _).mpr (fun u he =>
    by_contra fun hu => hi u hu 0 (he.trans (smul_zero m).symm)), hi⟩
  simp [eval, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hm]

end IntegralGrid
