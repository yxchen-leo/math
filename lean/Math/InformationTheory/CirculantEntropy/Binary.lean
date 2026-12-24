module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.InformationTheory.CirculantEntropy.Definitions

-- Adapted and reorganized for Lean 4.35.0. See NOTICE for attribution.

@[expose] public section

-- Binary projections for log n <= 99. The next part is due to @para1lel.
-- Credit: @para1lel


namespace OMA.S_mo_176987

open Finset
open scoped BigOperators

theorem circShiftIdx_eq_sub (n : ℕ) (hn : 0 < n) (k : ℕ) (j : Fin n)
    (hkj : k ≤ j.val) :
    shiftIdx n hn k j = ⟨j.val - k, by have := j.isLt; omega⟩ := by
  have hj := j.isLt
  apply Fin.ext
  change (j.val + n - k % n) % n = j.val - k
  rw [Nat.mod_eq_of_lt (show k < n by omega),
    show j.val + n - k = j.val - k + n by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem circKernel_card_le (n s : ℕ) (hn : 0 < n) (hs : 0 < s) (hsn : s ≤ n)
    (a : Fin s → ZMod 2) (ha : a ≠ 0) :
    (Finset.univ.filter (fun r : Fin n → ZMod 2 =>
      ∀ j : Fin n, (∑ i : Fin s, a i * r (shiftIdx n hn i.val j)) = 0)).card ≤
      2 ^ (s - 1) := by
  classical
  let support : Finset (Fin s) := univ.filter (fun i => a i ≠ 0)
  have hsupport : support.Nonempty := by
    by_contra he
    apply ha
    funext i
    by_contra hi
    exact he ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩
  let k := support.min' hsupport
  have hk0 : a k ≠ 0 := (mem_filter.mp (support.min'_mem hsupport)).2
  have hk (i : Fin s) (hi : a i ≠ 0) : k.val ≤ i.val :=
    support.min'_le i (mem_filter.mpr ⟨mem_univ i, hi⟩)
  have hks := k.isLt
  let kernel : Finset (Fin n → ZMod 2) := univ.filter (fun r =>
    ∀ j : Fin n, (∑ i : Fin s, a i * r (shiftIdx n hn i.val j)) = 0)
  -- For j from s - 1 through n - 1, the equation at j determines the bit at j - k.
  -- Keep the prefix before this determined interval and the suffix after it.
  let free (u : Fin (s - 1)) : Fin n :=
    ⟨if u.val < s - 1 - k.val then u.val else u.val + (n - (s - 1)), by
      have := u.isLt
      split <;> omega⟩
  let restrictFree (r : Fin n → ZMod 2) (u : Fin (s - 1)) : ZMod 2 := r (free u)
  have hinj : Set.InjOn restrictFree ↑kernel := by
    intro r hr r' hr' heq
    have hrs := (mem_filter.mp (show r ∈ kernel from hr)).2
    have hrs' := (mem_filter.mp (show r' ∈ kernel from hr')).2
    have hfree (u : Fin (s - 1)) : r (free u) = r' (free u) := congrFun heq u
    have hbits : ∀ (t : ℕ) (ht : t < n), r ⟨t, ht⟩ = r' ⟨t, ht⟩ := by
      intro t
      induction t using Nat.strong_induction_on with
      | h t ih =>
        intro ht
        by_cases hprefix : t < s - 1 - k.val
        · let u : Fin (s - 1) := ⟨t, by omega⟩
          have hu : free u = ⟨t, ht⟩ := Fin.ext (ite_eq_left hprefix)
          simpa only [hu] using hfree u
        by_cases hsuffix : n - k.val ≤ t
        · let u : Fin (s - 1) := ⟨t - (n - (s - 1)), by omega⟩
          have hu : free u = ⟨t, ht⟩ := by
            have hup : ¬ u.val < s - 1 - k.val := by
              change ¬ t - (n - (s - 1)) < s - 1 - k.val
              omega
            apply Fin.ext
            change (if u.val < s - 1 - k.val then u.val else u.val + (n - (s - 1))) = t
            rw [ite_eq_right hup]
            change t - (n - (s - 1)) + (n - (s - 1)) = t
            omega
          simpa only [hu] using hfree u
        let j : Fin n := ⟨t + k.val, by omega⟩
        have hij (i : Fin s) : i.val ≤ j.val := by
          have := i.isLt
          change i.val ≤ t + k.val
          omega
        let term (v : Fin n → ZMod 2) (i : Fin s) := a i * v (shiftIdx n hn i.val j)
        have hsum : (∑ i ∈ (univ : Finset (Fin s)).erase k, term r i) =
            ∑ i ∈ (univ : Finset (Fin s)).erase k, term r' i := by
          apply sum_congr rfl
          intro i hi
          by_cases hai : a i = 0
          · simp [term, hai]
          have hki : k.val < i.val :=
            lt_of_le_of_ne (hk i hai) (fun h => (mem_erase.mp hi).1 (Fin.ext h.symm))
          have hjt : j.val - i.val < t := by
            change t + k.val - i.val < t
            omega
          simpa only [term, circShiftIdx_eq_sub n hn i.val j (hij i)] using
            congrArg (fun z => a i * z) (ih (j.val - i.val) hjt (by omega))
        have heqTerms : (∑ i ∈ (univ : Finset (Fin s)).erase k, term r i) + term r k =
            (∑ i ∈ (univ : Finset (Fin s)).erase k, term r' i) + term r' k := by
          rw [sum_erase_add _ _ (mem_univ k), sum_erase_add _ _ (mem_univ k)]
          exact (hrs j).trans (hrs' j).symm
        rw [← hsum] at heqTerms
        have hlast := mul_left_cancel₀ hk0 (add_left_cancel heqTerms)
        have hshift : shiftIdx n hn k.val j = ⟨t, ht⟩ := by
          rw [circShiftIdx_eq_sub n hn k.val j (hij k)]
          apply Fin.ext
          change t + k.val - k.val = t
          omega
        simpa only [hshift] using hlast
    funext i
    exact hbits i.val i.isLt
  have hcard := card_le_card_of_injOn (t := (univ : Finset (Fin (s - 1) → ZMod 2)))
    restrictFree (fun _ _ => mem_univ _) hinj
  change kernel.card ≤ _
  simpa [Fintype.card_fun, ZMod.card] using hcard

end OMA.S_mo_176987

namespace OMA.S_mo_176987

open Finset
open scoped BigOperators

variable {Ω α β : Type*} [Fintype Ω] [DecidableEq α] [DecidableEq β]

/-- A fibre is contained in any fibre whose defining equality it implies. -/
theorem fibre_le_of_eq_imp {f : Ω → α} {g : Ω → β} {a : α} {b : β}
    (h : ∀ ω, f ω = a → g ω = b) : fibre f a ≤ fibre g b := by
  apply Finset.card_le_card
  intro ω hω
  obtain ⟨hmem, heq⟩ := Finset.mem_filter.mp hω
  exact Finset.mem_filter.mpr ⟨hmem, h ω heq⟩

/-- Postprocessing can only enlarge the fibre through a given output. -/
theorem fibre_le_comp (f : Ω → α) (g : α → β) (a : α) :
    fibre f a ≤ fibre (g ∘ f) (g a) :=
  fibre_le_of_eq_imp (fun _ h => congrArg g h)

private theorem fibre_pos_at (f : Ω → α) (ω : Ω) : 0 < fibre f (f ω) := by
  unfold fibre
  exact Finset.card_pos.mpr ⟨ω, by simp⟩

/-- Entropy is the average information over the sample space. -/
theorem entropy_eq_average_information (f : Ω → α) :
    entropy f =
      (∑ ω, -(Real.log ((fibre f (f ω) : ℝ) / Fintype.card Ω) / Real.log 2)) /
        Fintype.card Ω := by
  let information (a : α) := -(Real.log ((fibre f a : ℝ) / Fintype.card Ω) / Real.log 2)
  change -(∑ a ∈ univ.image f, ((fibre f a : ℝ) / Fintype.card Ω) *
      (Real.log ((fibre f a : ℝ) / Fintype.card Ω) / Real.log 2)) =
    (∑ ω, information (f ω)) / Fintype.card Ω
  rw [← Finset.sum_neg_distrib]
  calc
    _ = (∑ a ∈ univ.image f, (fibre f a : ℝ) * information a) / Fintype.card Ω := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro a _
      dsimp [information]
      ring
    _ = _ := by
      have hsum := Finset.sum_fiberwise_of_maps_to'
        (s := (univ : Finset Ω)) (t := univ.image f)
        (fun ω hω => mem_image_of_mem f hω) information
      simpa only [Finset.sum_const, nsmul_eq_mul, fibre] using
        congrArg (fun x : ℝ => x / Fintype.card Ω) hsum

/-- Smaller fibres at every sample point give greater entropy. -/
theorem entropy_le_of_fibre_le (f : Ω → α) (g : Ω → β)
    (h : ∀ ω, fibre f (f ω) ≤ fibre g (g ω)) : entropy g ≤ entropy f := by
  rw [entropy_eq_average_information, entropy_eq_average_information]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro ω _
  have hcard : 0 < (Fintype.card Ω : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨ω⟩
  have hpos : 0 < (fibre f (f ω) : ℝ) := by exact_mod_cast fibre_pos_at f ω
  have hle : (fibre f (f ω) : ℝ) ≤ fibre g (g ω) := by exact_mod_cast h ω
  exact neg_le_neg (div_le_div_of_nonneg_right
    (Real.log_le_log (div_pos hpos hcard) (div_le_div_of_nonneg_right hle hcard.le))
    (Real.log_nonneg (by norm_num)))

/-- Entropy decreases under deterministic postprocessing. -/
theorem entropy_comp_le (f : Ω → α) (g : α → β) : entropy (g ∘ f) ≤ entropy f :=
  entropy_le_of_fibre_le f (g ∘ f) (fun ω => fibre_le_comp f g (f ω))

variable [Nonempty Ω]

/-- A uniform upper bound on occupied fibre sizes gives a lower bound on entropy. -/
theorem entropy_ge_of_fibre_le_real (f : Ω → α) (B : ℝ)
    (h : ∀ ω, (fibre f (f ω) : ℝ) ≤ B) :
    -(Real.log (B / Fintype.card Ω) / Real.log 2) ≤ entropy f := by
  have hcard : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [entropy_eq_average_information]
  apply (le_div_iff₀ hcard).2
  have hsum := Finset.sum_le_sum (s := (univ : Finset Ω)) (fun ω _ => by
    have hpos : 0 < (fibre f (f ω) : ℝ) := by exact_mod_cast fibre_pos_at f ω
    exact neg_le_neg (div_le_div_of_nonneg_right
      (Real.log_le_log (div_pos hpos hcard) (div_le_div_of_nonneg_right (h ω) hcard.le))
      (Real.log_nonneg (by norm_num : 1 ≤ (2 : ℝ)))))
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm] using hsum

/-- A multiplicative fibre bound using a real exponent gives the same number of entropy bits. -/
theorem le_entropy_of_rpow_mul_fibre_le (f : Ω → α) (b : ℝ)
    (h : ∀ a, (2 : ℝ) ^ b * (fibre f a : ℝ) ≤ Fintype.card Ω) : b ≤ entropy f := by
  have htwo : 0 < (2 : ℝ) := by norm_num
  have hpow := Real.rpow_pos_of_pos htwo b
  have hcard : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos
  have hbound := entropy_ge_of_fibre_le_real f (Fintype.card Ω / (2 : ℝ) ^ b)
    (fun ω => (le_div_iff₀ hpow).2 (by simpa only [mul_comm] using h (f ω)))
  have hratio : ((Fintype.card Ω : ℝ) / (2 : ℝ) ^ b) / Fintype.card Ω = ((2 : ℝ) ^ b)⁻¹ := by
    field_simp [hcard.ne', hpow.ne']
  rw [hratio, Real.log_inv, Real.log_rpow htwo, neg_div, neg_neg,
    mul_div_cancel_right₀ _ (Real.log_pos (by norm_num : 1 < (2 : ℝ))).ne'] at hbound
  exact hbound

/-- If every fibre has at most `card Ω / 2^b` outcomes, entropy is at least `b` bits. -/
theorem le_entropy_of_pow_mul_fibre_le (f : Ω → α) (b : ℕ)
    (h : ∀ a, 2 ^ b * fibre f a ≤ Fintype.card Ω) : (b : ℝ) ≤ entropy f := by
  apply le_entropy_of_rpow_mul_fibre_le f (b : ℝ)
  intro a
  rw [Real.rpow_natCast]
  exact_mod_cast h a

/-- A bound on the fibres of projected outputs also bounds the entropy of the original outputs. -/
theorem le_entropy_of_pow_mul_comp_fibre_le (f : Ω → α) (g : α → β) (b : ℕ)
    (h : ∀ a, 2 ^ b * fibre (g ∘ f) a ≤ Fintype.card Ω) : (b : ℝ) ≤ entropy f :=
  (le_entropy_of_pow_mul_fibre_le (g ∘ f) b h).trans (entropy_comp_le f g)

end OMA.S_mo_176987

namespace OMA.S_mo_176987

open Finset
open scoped BigOperators

/-- The integer-valued Walsh character of one bit. -/
def walshSign (x : ZMod 2) : ℤ := if x = 0 then 1 else -1

private theorem walshSign_add_one (x : ZMod 2) : walshSign (x + 1) = -walshSign x := by
  have hx : x = 0 ∨ x = 1 := by revert x; decide
  rcases hx with rfl | rfl
  · decide
  · decide

private theorem card_binaryWords (d : ℕ) : Fintype.card (Fin d → ZMod 2) = 2 ^ d := by
  simp [Fintype.card_pi, ZMod.card]

private theorem sum_walshSign_dot_add {d : ℕ} (c : Fin d → ZMod 2) (t : ZMod 2) :
    (∑ v : Fin d → ZMod 2, walshSign ((∑ i, c i * v i) + t)) =
      if c = 0 then (2 : ℤ) ^ d * walshSign t else 0 := by
  classical
  by_cases hc : c = 0
  · subst c
    simp
  · obtain ⟨i, hi⟩ : ∃ i, c i ≠ 0 := by
      by_contra! h
      exact hc (funext h)
    have hi' : c i = 1 := by
      have h : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
      exact h _ hi
    let e : Fin d → ZMod 2 := Pi.single i 1
    have he : (∑ j, c j * e j) = 1 := by
      calc
        (∑ j, c j * e j) = c i * e i := by
          apply Finset.sum_eq_single i
          · intro j _ hj
            simp [e, Pi.single_eq_of_ne hj]
          · simp
        _ = 1 := by simp [e, hi']
    have hshift (v : Fin d → ZMod 2) :
        walshSign ((∑ j, c j * (v + e) j) + t) =
          -walshSign ((∑ j, c j * v j) + t) := by
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, he]
      rw [add_right_comm, walshSign_add_one]
    have h := Equiv.sum_comp (Equiv.addRight e)
      (fun v : Fin d → ZMod 2 => walshSign ((∑ i, c i * v i) + t))
    change (∑ v : Fin d → ZMod 2, walshSign ((∑ i, c i * (v + e) i) + t)) = _ at h
    simp only [hshift, Finset.sum_neg_distrib] at h
    rw [ite_eq_right hc]
    omega

/-- Walsh inversion for a finite mixture of binary linear maps. Each mask contributes its
sign at the target times the number of matrices annihilated by that mask. -/
theorem fibre_binaryMatrix_mul_pow_eq {F : Type*} [Fintype F] {s n : ℕ}
    (A : F → Fin s → Fin n → ZMod 2) (y : Fin s → ZMod 2) :
    (fibre (fun p : F × (Fin n → ZMod 2) => fun i => ∑ j, A p.1 i j * p.2 j) y : ℤ)
        * (2 : ℤ) ^ s =
      (2 : ℤ) ^ n * ∑ a : Fin s → ZMod 2,
        ((univ.filter fun r => ∀ j, ∑ i, a i * A r i j = 0).card : ℤ) *
          walshSign (∑ i, a i * y i) := by
  classical
  let B (p : F × (Fin n → ZMod 2)) (i : Fin s) := ∑ j, A p.1 i j * p.2 j
  let C (a : Fin s → ZMod 2) (r : F) (j : Fin n) := ∑ i, a i * A r i j
  let phase (p : F × (Fin n → ZMod 2)) (a : Fin s → ZMod 2) :=
    walshSign (∑ i, (B p i + y i) * a i)
  have htarget (p : F × (Fin n → ZMod 2)) : (fun i => B p i + y i) = 0 ↔ B p = y := by
    have hbit (x z : ZMod 2) : x + z = 0 ↔ x = z := by revert x z; decide
    exact ⟨fun h => funext fun i => (hbit ..).mp (congrFun h i),
      fun h => funext fun i => (hbit ..).mpr (congrFun h i)⟩
  have hphase (r : F) (v : Fin n → ZMod 2) (a : Fin s → ZMod 2) :
      phase (r, v) a = walshSign ((∑ j, C a r j * v j) + ∑ i, a i * y i) := by
    unfold phase
    congr 1
    simp only [add_mul, Finset.sum_add_distrib]
    congr 1
    · unfold B C
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    · exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hmask (a : Fin s → ZMod 2) (r : F) : C a r = 0 ↔ ∀ j, ∑ i, a i * A r i j = 0 :=
    ⟨fun h j => congrFun h j, fun h => funext h⟩
  change (fibre B y : ℤ) * (2 : ℤ) ^ s = _
  calc
    (fibre B y : ℤ) * (2 : ℤ) ^ s = ∑ p, (if B p = y then 1 else 0) * (2 : ℤ) ^ s := by
      rw [← Finset.sum_mul, Finset.sum_boole, fibre]
    _ = ∑ p, ∑ a, phase p a := by
      apply Finset.sum_congr rfl
      intro p _
      unfold phase
      have hzero : walshSign 0 = 1 := by decide
      simpa only [add_zero, htarget, hzero, mul_one, one_mul, zero_mul, ite_mul] using
        (sum_walshSign_dot_add (fun i => B p i + y i) 0).symm
    _ = ∑ a, ∑ p, phase p a := Finset.sum_comm
    _ = (2 : ℤ) ^ n * ∑ a : Fin s → ZMod 2,
        ((univ.filter fun r => ∀ j, ∑ i, a i * A r i j = 0).card : ℤ) *
          walshSign (∑ i, a i * y i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [Fintype.sum_prod_type]
      simp only [hphase, sum_walshSign_dot_add, hmask]
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul]
      ring

/-- A uniform bound on every fibre from bounds on the annihilating matrices of nonzero masks. -/
theorem fibre_binaryMatrix_mul_pow_le {F : Type*} [Fintype F] {s n : ℕ}
    (A : F → Fin s → Fin n → ZMod 2) (y : Fin s → ZMod 2) (K : ℕ)
    (hK : ∀ a : Fin s → ZMod 2, a ≠ 0 →
      (univ.filter fun r => ∀ j, ∑ i, a i * A r i j = 0).card ≤ K) :
    fibre (fun p : F × (Fin n → ZMod 2) => fun i => ∑ j, A p.1 i j * p.2 j) y * 2 ^ s ≤
      2 ^ n * (Fintype.card F + (2 ^ s - 1) * K) := by
  classical
  let f (a : Fin s → ZMod 2) : ℤ :=
    ((univ.filter fun r => ∀ j, ∑ i, a i * A r i j = 0).card : ℤ) *
      walshSign (∑ i, a i * y i)
  have h0 : f 0 = Fintype.card F := by simp [f, walshSign]
  have hnonzero : (∑ a ∈ (univ : Finset (Fin s → ZMod 2)).erase 0, f a) ≤
      ((2 ^ s - 1 : ℕ) : ℤ) * K := by
    have hcard : ((univ : Finset (Fin s → ZMod 2)).erase 0).card = 2 ^ s - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_binaryWords]
    rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro a ha
    have hcast := Int.ofNat_le.mpr (hK a (Finset.mem_erase.mp ha).1)
    unfold f walshSign
    split_ifs <;> omega
  apply Int.ofNat_le.mp
  push_cast
  rw [fibre_binaryMatrix_mul_pow_eq A y]
  change (2 : ℤ) ^ n * (∑ a, f a) ≤ _
  rw [← Finset.sum_erase_add univ f (Finset.mem_univ (0 : Fin s → ZMod 2)), h0, add_comm]
  exact mul_le_mul_of_nonneg_left (add_le_add (le_refl _) hnonzero) (by positivity)

end OMA.S_mo_176987

namespace OMA.S_mo_176987

abbrev bitsOut (n m : ℕ) (hn : 0 < n) (p : (Fin n → Bool) × (Fin n → Bool)) : Fin m → ℤ :=
  circ n m hn (bit ∘ p.1) (bit ∘ p.2)

abbrev parOut (n s : ℕ) (hn : 0 < n) (p : (Fin n → ZMod 2) × (Fin n → ZMod 2)) : Fin s → ZMod 2 :=
  fun i => ∑ j : Fin n, p.1 (shiftIdx n hn i.val j) * p.2 j

def castBits {n : ℕ} (p : (Fin n → Bool) × (Fin n → Bool)) :
    (Fin n → ZMod 2) × (Fin n → ZMod 2) :=
  (fun j => (bit (p.1 j) : ZMod 2), fun j => (bit (p.2 j) : ZMod 2))

theorem injective_bit : Function.Injective (fun x : Bool => (bit x : ZMod 2)) := by decide

private theorem injective_castBits (n : ℕ) : Function.Injective (@castBits n) := by
  rintro ⟨r,v⟩ ⟨r',v'⟩ h
  apply Prod.ext <;> funext i
  · exact injective_bit (congrFun (congrArg Prod.fst h) i)
  · exact injective_bit (congrFun (congrArg Prod.snd h) i)

theorem fibres_project (n m s : ℕ) (hn : 0<n) (hsm : s ≤ m) (y : Fin m → ℤ) :
    fibre (bitsOut n m hn) y ≤ fibre (parOut n s hn) (fun i => (y (Fin.castLE hsm i) : ZMod 2)) := by
  classical
  apply Finset.card_le_card_of_injOn castBits _ (injective_castBits n).injOn
  intro p hp
  have h := (Finset.mem_filter.mp hp).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  funext i
  rw [← h]
  simp [parOut, castBits, bitsOut, circ]

/-- Dividing out the Fourier estimate costs at most one bit when twice the prefix fits. -/
theorem scaled_fibre_le {n s f : ℕ} (hs : 0<s) (hfit : 2*s-1≤n)
    (h : f*2^s ≤ 2^n*(2^n+(2^s-1)*2^(s-1))) : 2^(s-1)*f ≤ 2^n*2^n := by
  have he : 2^s * 2^(s-1) ≤ 2^n := by
    rw [←pow_add]; apply Nat.pow_le_pow_right (by decide); omega
  have ht : (2^s-1)*2^(s-1) ≤ 2^n := (Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans he
  have h' := h.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left ht _))
  have hpow : 2^s = 2^(s-1)*2 := by cases s <;> simp_all [pow_succ]
  rw [hpow] at h'
  nlinarith only [h']
end OMA.S_mo_176987

namespace OMA.S_mo_176987

theorem output_fibre_bound (n m s : ℕ) (hn : 0 < n) (hs : 0 < s) (hsn : s ≤ n) (hsm : s ≤ m)
    (y : Fin m → ℤ) : fibre (bitsOut n m hn) y * 2^s ≤ 2^n*(2^n+(2^s-1)*2^(s-1)) := by
  have h := fibre_binaryMatrix_mul_pow_le
    (fun (r : Fin n → ZMod 2) (i : Fin s) (j : Fin n) => r (shiftIdx n hn i.val j))
    (fun i => (y (Fin.castLE hsm i) : ZMod 2)) _ (circKernel_card_le n s hn hs hsn)
  apply (Nat.mul_le_mul_right _ (fibres_project n m s hn hsm y)).trans
  simpa [parOut, Fintype.card_pi, ZMod.card] using h

theorem entropy_prefix (n m s : ℕ) (hn : 0 < n) (hs : 0 < s) (hfit : 2*s-1 ≤ n) (hsm : s ≤ m) :
    ((s-1 : ℕ) : ℝ) ≤ entropy (bitsOut n m hn) := by
  apply le_entropy_of_pow_mul_fibre_le
  intro y
  simpa [Fintype.card_pi] using scaled_fibre_le hs hfit
    (output_fibre_bound n m s hn hs (by omega) hsm y)

private theorem entropy_two (m : ℕ) (hm : 0 < m) : (2:ℝ)/10 ≤ entropy (bitsOut 2 m (by decide)) := by
  apply le_entropy_of_rpow_mul_fibre_le
  intro y
  have hf := output_fibre_bound 2 m 1 (by decide) (by decide) (by decide) hm y
  have hf' : fibre (bitsOut 2 m (by decide)) y ≤ 10 := by norm_num at hf; omega
  have hfR : (fibre (bitsOut 2 m (by decide)) y : ℝ) ≤ 10 := by exact_mod_cast hf'
  have hpow : (2:ℝ)^((2:ℝ)/10) ≤ Real.sqrt 2 := by
    rw [Real.sqrt_eq_rpow]; apply Real.rpow_le_rpow_of_exponent_le <;> norm_num
  have hroot : Real.sqrt 2 ≤ 3/2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  norm_num [Fintype.card_pi]
  nlinarith only [mul_le_mul (hpow.trans hroot) hfR (Nat.cast_nonneg _) (by norm_num : (0:ℝ)≤3/2)]

/-- The proposed one-tenth bound holds throughout the range `log n ≤ 99`. -/
theorem entropy_log_le_99 (n : ℕ) (hn : 2≤n) (hlog : Real.log n ≤ 99) :
    (n:ℝ)/10 ≤ entropy (bitsOut n ⌊(10:ℝ)*n/Real.log n⌋₊ (by omega)) := by
  have hl : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast (show 1<n by omega))
  by_cases h2 : n=2
  · subst n
    apply entropy_two
    apply (Nat.one_le_floor_iff _).mpr
    apply (le_div_iff₀ hl).mpr
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at *
    linarith
  let s := (n+9)/10+1
  have hs : 0<s := by dsimp [s]; omega
  have hfit : 2*s-1≤n := by dsimp [s]; omega
  have hval : n ≤ 10*(s-1) := by dsimp [s]; omega
  have hs_le : 10*s ≤ n+19 := by dsimp [s]; omega
  have hsize : (s:ℝ) ≤ (10:ℝ)*n/Real.log n := by
    apply (le_div_iff₀ hl).mpr
    by_cases hn' : 2000≤n
    · have h99 : s*99≤10*n := by omega
      exact (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg s)).trans (by exact_mod_cast h99)
    · have h11 : Real.log (n:ℝ) ≤ 11 := by
        have h := Real.log_le_log (by positivity : (0:ℝ)<n) (show (n:ℝ) ≤ 2^11 by exact_mod_cast (show n ≤ 2^11 by omega))
        rw [Real.log_pow] at h
        have h2' := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
        norm_num at h
        linarith
      have hsmall : s*11≤10*n := by dsimp [s]; omega
      exact (mul_le_mul_of_nonneg_left h11 (Nat.cast_nonneg s)).trans (by exact_mod_cast hsmall)
  have h := entropy_prefix n _ s (by omega) hs hfit (Nat.le_floor hsize)
  apply le_trans _ h
  exact (div_le_iff₀ (by norm_num)).mpr (by exact_mod_cast (by omega : n≤(s-1)*10))

end OMA.S_mo_176987


namespace Circulant

open OMA.S_mo_176987

/-- The range supplied by anti-concentration of binary projections of the output. -/
def H1 : Prop := ∀ (n : ℕ) (hn : 2 ≤ n), Real.log n ≤ 99 → (n : ℝ) / 10 ≤
  entropy (fun p : (Fin n → Bool) × (Fin n → Bool) =>
    circ n ⌊(10 : ℝ) * n / Real.log n⌋₊ (by omega)
      (fun j => bit (p.1 j)) (fun j => bit (p.2 j)))

/-- The remaining range where the matrix has relatively few rows. -/
def H2 : Prop := ∀ (n : ℕ) (hn : 2 ≤ n), 99 < Real.log n → (n : ℝ) / 10 ≤
  entropy (fun p : (Fin n → Bool) × (Fin n → Bool) =>
    circ n ⌊(10 : ℝ) * n / Real.log n⌋₊ (by omega)
      (fun j => bit (p.1 j)) (fun j => bit (p.2 j)))

theorem close : H1 → H2 → OMA.S_mo_176987.FullStatement := by
  intro h₁ h₂
  refine ⟨2, fun n hn => ?_⟩
  rcases le_or_gt (Real.log n) 99 with h | h
  · exact h₁ n hn h
  · exact h₂ n hn h

end Circulant
