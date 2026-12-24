module

public import Math.Library.Algebra.WordPolynomial
public import Math.Library.Combinatorics.CodeCover

@[expose] public section

/-!
# Nonnegative polynomials of the form 1 - P (1-a-b) Q

Only the constant coefficients of P and Q are required to be one.
Both factors may have negative coefficients. Finite truncations of the formal
inverse give a covering. A uniform finite mass bound rules out collisions.
-/

open FiniteBinaryCode WordSeries WordPolynomial BinaryCover

namespace SignedFactorization

def Nonnegative (t : Poly) : Prop := ∀ w : Word, 0 ≤ cf t w

theorem root_mass (c : ℤ) (h : 0 ≤ c) :
    (if decide (c ≠ 0) then (1:ℚ) else 0) ≤ c := by
  by_cases hz : c = 0
  · simp [hz]
  · simpa [hz] using (show (1:ℚ) ≤ c by exact_mod_cast (by omega : (1:ℤ) ≤ c))

/-- With nonnegative integral coefficients the support has mass at most the
value. Equality forces every nonzero coefficient to be exactly one. -/
theorem support_bound (t : Poly) (h : Nonnegative t) :
    mass (support t) ≤ value t ∧
    (mass (support t) = value t → ∀ w : Word, cf t w = 0 ∨ cf t w = 1) := by
  induction t with
  | z => simp [support,trie,value,Trie.words,mass,cf]
  | node c a b ha hb =>
    obtain ⟨la,ea⟩ := ha (fun w => h (false :: w))
    obtain ⟨lb,eb⟩ := hb (fun w => h (true :: w))
    have lc := root_mass c (h [])
    have eq : mass (support (.node c a b)) =
        (if decide (c ≠ 0) then (1:ℚ) else 0) +
        (mass (support a) + mass (support b))/2 := by
      exact mass_split (decide (c ≠ 0)) (support a) (support b)
    rw [eq, value]
    refine ⟨by linarith, ?_⟩
    intro tight w
    cases w with
    | nil =>
      have e : (if decide (c ≠ 0) then (1:ℚ) else 0) = (c:ℚ) := by linarith
      by_cases hz : c = 0
      · exact Or.inl hz
      · simp only [ne_eq, hz, not_false_eq_true, decide_true, ↓reduceIte] at e
        exact Or.inr (by change c = 1; exact_mod_cast e.symm)
    | cons x w =>
      cases x
      · exact ea (by linarith) w
      · exact eb (by linarith) w

theorem length_of_ball (n : ℕ) {w : Word} (h : w ∈ ball n) : w.length ≤ n := by
  induction n generalizing w with
  | zero => simp [ball] at h; simp [h]
  | succ n ih =>
    cases w with
    | nil => simp
    | cons b w =>
      have hw : w ∈ ball n := by
        cases b <;> simpa [ball,Trie.liftBit] using h
      simpa using ih hw

/-- Every nonzero coefficient of (1+C+...+C^n)P comes from a spelling with
at most n factors of the support of C and a word in the support of P. -/
theorem partial_support (c p : Poly) (n : ℕ) (w : Word)
    (h : partialSum (cf c) (cf p) n w ≠ 0) :
    w ∈ product (through (support c) n) (support p) := by
  induction n generalizing w with
  | zero =>
    have emp : [] ∈ through (support c) 0 :=
      (mem_through ..).mpr ⟨[],le_rfl,by simp,rfl⟩
    exact BinaryCover.mem_product.mpr ⟨[],emp,w,(mem_support ..).mpr h,rfl⟩
  | succ n ih =>
    by_cases hp : cf p w = 0
    · have he : conv (cf c) (partialSum (cf c) (cf p) n) w ≠ 0 := by
        change cf p w + conv (cf c) (partialSum (cf c) (cf p) n) w ≠ 0 at h
        rwa [hp, zero_add] at h
      obtain ⟨u,v,rfl,hu,hv⟩ := split_nonzero he
      obtain ⟨a,ha,b,hb,rfl⟩ := BinaryCover.mem_product.mp (ih v hv)
      obtain ⟨s,hs,hs',rfl⟩ := (mem_through ..).mp ha
      refine BinaryCover.mem_product.mpr ⟨u ++ s.flatten,?_,b,hb,List.append_assoc ..⟩
      refine (mem_through ..).mpr ⟨u :: s,by simpa using hs,?_,rfl⟩
      simpa using And.intro ((mem_support ..).mpr hu) hs'
    · have emp : [] ∈ through (support c) (n+1) :=
        (mem_through ..).mpr ⟨[],Nat.zero_le _,by simp,rfl⟩
      exact BinaryCover.mem_product.mpr ⟨[],emp,w,(mem_support ..).mpr hp,rfl⟩

theorem cover {p q : Poly} (hp : cf p [] = 1) (hq : cf q [] = 1) :
    Covers (support (candidate p q)) (support q) (support p) := by
  intro n w hw
  have h := inverse_through (cf p) (cf q) (cf (candidate p q)) hp
    (candidate_constant hp hq) (factorization p q) n w (length_of_ball n hw)
  obtain ⟨u,v,rfl,hu,hv⟩ := split_nonzero (ne_of_eq_of_ne h one_ne_zero)
  exact BinaryCover.mem_product.mpr
    ⟨u,(mem_support ..).mpr hu,v,partial_support _ _ n _ hv,rfl⟩

theorem signed {p q : Poly} (hp : cf p [] = 1) (hq : cf q [] = 1)
    (hn : Nonnegative (candidate p q)) :
    IsMaximalCode (support (candidate p q)) ∧
    ∀ w : Word, cf (candidate p q) w = if w ∈ support (candidate p q) then 1 else 0 := by
  have hc := cover hp hq
  obtain ⟨le,eq⟩ := support_bound _ hn
  rw [candidate_value] at le eq
  have he : [] ∉ support (candidate p q) := by
    rw [mem_support, candidate_constant hp hq]
    simp
  refine ⟨maximal hc he le, ?_⟩
  intro w
  rcases eq (mass_eq hc le) w with e | e <;> simp [mem_support,e]

/-- The statement for arbitrary finitely supported integer coefficient functions,
without a choice of data structure for either polynomial. -/
theorem finite_series (p q : Series) (P Q : Lang)
    (fp : ∀ w, p w ≠ 0 → w ∈ P) (fq : ∀ w, q w ≠ 0 → w ∈ Q)
    (hp : p [] = 1) (hq : q [] = 1)
    (hn : ∀ w, 0 ≤ unit w - conv (conv p drift) q w) :
    ∃ C : Lang, IsMaximalCode C ∧
      ∀ w, unit w - conv (conv p drift) q w = if w ∈ C then 1 else 0 := by
  obtain ⟨a,rfl⟩ := represent p P fp
  obtain ⟨b,rfl⟩ := represent q Q fq
  have e (w : Word) :
      unit w - conv (conv (cf a) drift) (cf b) w = cf (candidate a b) w := by
    rw [factorization]
    exact sub_sub_cancel _ _
  simp only [e] at hn ⊢
  exact ⟨_, signed hp hq hn⟩

end SignedFactorization
