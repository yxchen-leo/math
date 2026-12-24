module

public import Math.Library.Combinatorics.PrefixRealization
public import Mathlib.Data.Finset.Max

@[expose] public section

/-!
# The exact criterion for a binary prefix realization

For sufficiency one need only test compositions that are actually present.
No unique-decipherability hypothesis is required.
-/

open Finset FiniteBinaryCode
namespace PrefixRealization

theorem length_as_sum (v : Word) : v.length = v.count false + v.count true := by
  induction v with
  | nil => simp
  | cons x v ih =>
    cases x <;> simp [ih] <;> omega

theorem of_same_shape {x y : Word} (h : comp x = comp y) : x.length = y.length := by
  have e := Prod.mk.inj h
  rw [length_as_sum, length_as_sum, e.1, e.2]

def Free (P : Lang) (i j : ℕ) : Prop :=
  ∃ v : Word, comp v = (i,j) ∧ ∀ x ∈ P, ¬ x <+: v

theorem free_cons (P : Lang) (h : [] ∉ P) (b : Bool) {i j : ℕ}
    (hv : Free (tails P b) i j) :
    Free P (if b then i else i+1) (if b then j+1 else j) := by
  obtain ⟨v, hv, hn⟩ := hv
  refine ⟨b :: v, ?_, ?_⟩
  · have e := Prod.mk.inj hv
    cases b <;> simp [comp,e.1,e.2]
  · rintro (_ | ⟨a,x⟩) hx ⟨r, he⟩
    · exact h hx
    · obtain ⟨rfl, q⟩ := List.cons.inj he
      exact hn _ ((mem_tails ..).mpr hx) ⟨r,q⟩

theorem free_of_slack (n : ℕ) (P : Lang) (i j : ℕ) (hn : i+j ≤ n)
    (h : score P i j < (i+j).choose i) : Free P i j := by
  induction n using Nat.strong_induction_on generalizing P i j with
  | h n ih =>
    have hp : [] ∉ P := by
      intro hnil
      have b : extCount i j [] ≤ score P i j :=
        single_le_sum (f := extCount i j) (fun x _ => Nat.zero_le _) hnil
      rw [ext_nil] at b
      exact h.not_ge b
    have split := score_split false (tails P false) (tails P true) i j
    rw [← split_of_nil_not_mem P hp] at split
    rw [split] at h
    have aux (b : Bool) (i' j' : ℕ) (hs : i'+j' < n)
        (hl : score (tails P b) i' j' < (i'+j').choose i') :
        Free P (if b then i' else i'+1) (if b then j'+1 else j') :=
      free_cons P hp b (ih _ hs _ _ _ le_rfl hl)
    cases i <;> cases j
    · refine ⟨[], rfl, ?_⟩
      rintro x hx ⟨v, hv⟩
      exact hp ((List.append_eq_nil_iff.mp hv).1 ▸ hx)
    · next v => exact aux true 0 v (by omega) (by simpa using h)
    · next u => exact aux false u 0 (by omega) (by simpa using h)
    · next u v =>
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.succ_ne_zero,
          Nat.zero_add, Nat.add_sub_cancel, Nat.succ_add] at h
        rw [Nat.choose_succ_succ] at h
        by_cases hl : score (tails P false) u (v+1) < (u+(v+1)).choose u
        · exact aux false u (v+1) (by omega) hl
        · exact aux true (u+1) v (by omega) (by
            rw [show u+1+v = u+(v+1) by omega]
            by_contra hr
            exact h.not_ge (Nat.add_le_add (not_lt.mp hl) (not_lt.mp hr)))

theorem equal_profile {A P : Lang} (e : A ≃ P) (he : ∀ v : A, comp (e v) = comp v)
    (f : Shape → ℕ) : profile f A = profile f P := by
  unfold profile
  rw [← sum_attach A, ← sum_attach P]
  exact Fintype.sum_equiv e _ _ fun x => congrArg f (he x).symm

theorem attainable (U : Lang)
    (h : ∀ w ∈ U, score U (w.count false) (w.count true) ≤
      (w.count false + w.count true).choose (w.count false)) : Realizable U := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, by simp [IsPrefixCode], Equiv.refl _, fun _ => rfl⟩
    obtain ⟨x,hx,hl⟩ := U.exists_max_image List.length hne
    have hs (i j : ℕ) : score (U.erase x) i j + extCount i j x = score U i j :=
      sum_erase_add U (extCount i j) hx
    have hr : Realizable (U.erase x) := by
      apply ih _ (erase_ssubset hx)
      intro z hz
      exact (Nat.le_add_right _ _).trans ((hs _ _).trans_le (h z (mem_of_mem_erase hz)))
    obtain ⟨P, hp, e, he⟩ := hr
    have sl : score P (x.count false) (x.count true) <
        (x.count false + x.count true).choose (x.count false) := by
      rw [← score_transport e (fun w => Prod.mk.inj (he w))]
      have b := (hs (x.count false) (x.count true)).trans_le (h _ hx)
      have c : extCount (x.count false) (x.count true) x = 1 := by simp [extCount]
      rw [c] at b
      exact b
    obtain ⟨v,hv,hf⟩ := free_of_slack _ _ _ _ le_rfl sl
    have heq : comp v = comp x := hv
    have hn : v ∉ P := fun hm => hf v hm (List.prefix_refl _)
    refine ⟨insert v P, ?_, equiv_of_profile ?_⟩
    · intro a ha b hb hne'
      rcases mem_insert.mp ha with e₁ | h₁ <;> rcases mem_insert.mp hb with e₂ | h₂
      · exact (hne' (e₁.trans e₂.symm)).elim
      · subst a
        intro hprefix
        obtain ⟨u, hu⟩ := e.surjective ⟨b,h₂⟩
        have eq : comp b = comp u := by rw [← he u, hu]
        exact hne' (hprefix.eq_of_length_le
          (by rw [of_same_shape eq, of_same_shape heq]; exact hl u (mem_of_mem_erase u.property)))
      · subst b
        exact hf a h₁
      · exact hp _ h₁ _ h₂ hne'
    · intro f
      rw [← profile_erase hx f, equal_profile e he f]
      unfold profile
      rw [sum_insert hn, heq, add_comm]

theorem realization_iff (U : Lang) :
    Realizable U ↔ ∀ i j, score U i j ≤ (i+j).choose i :=
  ⟨fun h => h.bound, fun h => attainable U fun _ _ => h _ _⟩

theorem count_shift (w a : Word) (i j : ℕ) :
    extCount (w.count false+i) (w.count true+j) (w ++ a) = extCount i j a := by
  simp [extCount, List.count_append, Nat.add_sub_add_left]

theorem count_self (w : Word) (i j : ℕ) :
    extCount (w.count false+i) (w.count true+j) w = (i+j).choose i := by
  simpa [ext_nil] using count_shift w [] i j

/-- Below either letter count there is no extension of a prescribed prefix. -/
theorem short_of_miss {w : Word} {i j : ℕ} (h : ¬ (w.count false ≤ i ∧ w.count true ≤ j)) (v : Word) :
    extCount i j (w ++ v) = 0 := by
  unfold extCount
  rw [ite_eq_right]
  simp only [List.count_append]
  omega

theorem branch_balance (i j : ℕ) (h : 0 < i+j) :
    extCount i j [false] + extCount i j [true] = (i+j).choose i := by
  rw [ext_zero, ext_one]
  cases i <;> cases j
  · omega
  · simp [ext_nil]
  · simp [ext_nil]
  · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one, ext_nil, Nat.succ_add]
    exact (Nat.choose_succ_succ _ _).symm

/-- The coefficient of X^i Y^j in (1 - A)/(1 - X - Y). -/
def coeff (A : Lang) (i j : ℕ) : ℤ := ((i+j).choose i : ℤ) - score A i j

/-- Multiplicity in the commutative image of a language. -/
def mult (A : Lang) (i j : ℕ) := (A.filter fun v => comp v = (i,j)).card

/-- Coefficientwise meaning of (1-X-Y)T = 1 - A. Negative indices are zero. -/
def SeriesFor (A : Lang) (T : ℕ → ℕ → ℤ) : Prop :=
  ∀ i j, T i j = (if i = 0 ∧ j = 0 then 1 else 0) - (mult A i j : ℤ) +
    (if i = 0 then 0 else T (i-1) j) + (if j = 0 then 0 else T i (j-1))

theorem ext_rec (w : Word) (i j : ℕ) :
    extCount i j w = (if comp w = (i,j) then 1 else 0) +
      (if i = 0 then 0 else extCount (i-1) j w) +
      (if j = 0 then 0 else extCount i (j-1) w) := by
  have x : extCount i j (w ++ [false]) = extCount i j (false :: w) := by
    simp [extCount, List.count_append]
  have y : extCount i j (w ++ [true]) = extCount i j (true :: w) := by
    simp [extCount, List.count_append]
  rw [← ext_zero, ← ext_one, ← x, ← y]
  by_cases le : w.count false ≤ i ∧ w.count true ≤ j
  · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le le.1
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le le.2
    rw [count_self, count_shift, count_shift]
    by_cases h : a = 0 ∧ b = 0
    · obtain ⟨rfl, rfl⟩ := h
      simp [comp, ext_zero, ext_one]
    · have ne : comp w ≠ (w.count false + a, w.count true + b) := by
        intro e
        have he := Prod.mk.inj e
        omega
      rw [ite_eq_right ne, zero_add, branch_balance a b (by omega)]
  · have e : extCount i j w = 0 := by simpa using short_of_miss le []
    have ne : comp w ≠ (i,j) := by
      intro h
      have he := Prod.mk.inj h
      omega
    rw [ite_eq_right ne, e, short_of_miss le, short_of_miss le]

theorem score_rec (A : Lang) (i j : ℕ) :
    score A i j = mult A i j + (if i = 0 then 0 else score A (i-1) j) +
      (if j = 0 then 0 else score A i (j-1)) := by
  have e : score A i j = ∑ w ∈ A, ((if comp w = (i,j) then 1 else 0) +
      (if i = 0 then 0 else extCount (i-1) j w) +
      (if j = 0 then 0 else extCount i (j-1) w)) := sum_congr rfl fun v _ => ext_rec v i j
  rw [sum_add_distrib, sum_add_distrib] at e
  rw [e, ← sum_filter]
  unfold score mult
  by_cases h : i = 0 <;> by_cases k : j = 0 <;> simp [h,k]

theorem coeff_series (A : Lang) : SeriesFor A (coeff A) := by
  intro i j
  have h := ext_rec [] i j
  simp only [ext_nil, show comp [] = (0,0) from rfl, Prod.mk.injEq] at h
  have e := score_rec A i j
  unfold coeff
  cases i <;> cases j <;> simp at h e ⊢ <;> omega

theorem series_unique (A : Lang) {T : ℕ → ℕ → ℤ} (ht : SeriesFor A T) :
    T = coeff A := by
  funext i j
  suffices ∀ n i j, i+j ≤ n → T i j = coeff A i j from this _ _ _ le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro i j h
    rw [ht i j, coeff_series A i j]
    have x : (if i = 0 then 0 else T (i-1) j) = (if i = 0 then 0 else coeff A (i-1) j) := by
      split
      · rfl
      · exact ih _ (by omega : i-1+j < n) _ _ le_rfl
    have y : (if j = 0 then 0 else T i (j-1)) = (if j = 0 then 0 else coeff A i (j-1)) := by
      split
      · rfl
      · exact ih _ (by omega : i+(j-1) < n) _ _ le_rfl
    rw [x, y]

theorem realization_iff_nonnegative (U : Lang) :
    Realizable U ↔ ∀ i j, 0 ≤ coeff U i j := by
  rw [realization_iff]
  simp [coeff]

end PrefixRealization
