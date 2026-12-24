module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.InformationTheory.CirculantEntropy.SourceComparison

@[expose] public section

noncomputable section
namespace BinaryToeplitz.Online
open OMA.S_mo_176987

/-- Section 7, consistency within a scale and separation across scales. -/
def position (N a g i j : ℕ) := N - 1 - a - g - i + j

theorem consistent {N a g h : ℕ} (fit : a + g + h ≤ N)
    {M : Matrix (Fin h) (Fin a) ℤ} (ht : IsToeplitz M)
    {i k : Fin h} {j l : Fin a}
    (he : position N a g i j = position N a g k l) : M i j = M k l := by
  apply ht
  unfold position at he
  omega

lemma position_bounds {N a g h : ℕ} (fit : a + g + h ≤ N)
    (i : Fin h) (j : Fin a) :
    N - a - g - h ≤ position N a g i j ∧ position N a g i j + g + 2 ≤ N := by
  unfold position
  omega

/-- A shared window coordinate determines both the scale and the entry. -/
theorem same_entry {ι : Type} {N : ℕ} {a g h : ι → ℕ}
    (fit : ∀ p, a p + g p + h p ≤ N)
    (sep : ∀ p q, p ≠ q → a p + g p + h p < g q ∨ a q + g q + h q < g p)
    (M : ∀ p, Matrix (Fin (h p)) (Fin (a p)) ℤ) (ht : ∀ p, IsToeplitz (M p))
    {p q : ι} (i : Fin (h p)) (j : Fin (a p)) (k : Fin (h q)) (l : Fin (a q))
    (he : position N (a p) (g p) i j = position N (a q) (g q) k l) :
    M p i j = M q k l := by
  have e : p = q := by
    by_contra ne
    obtain ⟨left, right, gap⟩ := And.intro (position_bounds (fit p) i j)
      (And.intro (position_bounds (fit q) k l) (sep p q ne))
    omega
  subst q
  exact consistent (fit p) (ht p) he

/-- All prescribed Toeplitz blocks can be embedded into one binary window. -/
theorem common {ι : Type} {N : ℕ} {a g h : ι → ℕ}
    (fit : ∀ p, a p + g p + h p ≤ N)
    (sep : ∀ p q, p ≠ q → a p + g p + h p < g q ∨ a q + g q + h q < g p)
    (M : ∀ p, Matrix (Fin (h p)) (Fin (a p)) ℤ)
    (hb : ∀ p, Binary (M p)) (ht : ∀ p, IsToeplitz (M p)) :
    ∃ F : Fin N → Bool, ∀ p (i : Fin (h p)) (j : Fin (a p)) (u : Fin N),
      position N (a p) (g p) i j = u.val → bit (F u) = M p i j := by
  classical
  refine ⟨fun u => decide (∃ (q : ι) (k : Fin (h q)) (l : Fin (a q)),
    position N (a q) (g q) k l = u.val ∧ M q k l = 1), fun p i j u hu => ?_⟩
  have he : (∃ (q : ι) (k : Fin (h q)) (l : Fin (a q)),
      position N (a q) (g q) k l = u.val ∧ M q k l = 1) ↔ M p i j = 1 :=
    ⟨fun ⟨_, k, l, hk, hkl⟩ => (same_entry fit sep M ht i j k l (hu.trans hk.symm)).trans hkl,
     fun h1 => ⟨p, i, j, hu, h1⟩⟩
  simp only [bit, decide_eq_true_eq, he]
  rcases hb p i j with hz | hz <;> simp [hz]

/-- All the scales in Section 7 can use the same vector F. -/
theorem simultaneous {ι : Type} {N : ℕ} (e g : ι → ℕ)
    (fit : ∀ p, 2^e p * e p + g p + 2^e p ≤ N)
    (sep : ∀ p q, p ≠ q → 2^e p * e p + g p + 2^e p < g q ∨
                            2^e q * e q + g q + 2^e q < g p) :
    ∃ F : Fin N → Bool, ∀ p, ∃ M : Matrix (Fin (2^e p)) (Fin (2^e p * e p)) ℤ,
      Binary M ∧ IsToeplitz M ∧ (2:ℝ)^e p * e p / 300 ≤ entropy (outputs M) ∧
      ∀ i j (u : Fin N), position N (2^e p * e p) (g p) i.val j.val = u.val →
        bit (F u) = M i j := by
  choose M hb ht he using fun p => power_matrix (e p)
  exact (common (a := fun p => 2^e p * e p) (h := fun p => 2^e p) fit sep M hb ht).imp
    (fun _ hF p => ⟨M p, hb p, ht p, he p, hF p⟩)

end BinaryToeplitz.Online
end
