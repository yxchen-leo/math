module

-- Math collection. Rebased imports. The shared signed digit and product lemmas are imported from their new locations. See notices/sources.json.

public import Math.Combinatorics.DyadicFourCycles.CycleStatements
public import Math.Support.Combinatorics.DyadicFourCycles

@[expose] public section
open ArithmeticProofFramework Filter
open OAI.NumberTheory.Transcendence.Tensor.Diagonal
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open scoped BigOperators
noncomputable section
namespace CycleComparison
variable {N J : ℕ}

abbrev Signs (N u v : ℕ) := Fin 4 → Label N → Label u → Label v → SignType

def evalSigns {u v : ℕ} (a : Signs N u v) (x : Fin 4 → Label N) : ℤ :=
  ∑ i, ∑ j, ∑ l, ∑ b,
    (a 0 (x 0) i b : ℤ) * (a 1 (x 1) i l : ℤ) *
      (a 2 (x 2) j l : ℤ) * (a 3 (x 3) j b : ℤ)

def extendByZero {v d : ℕ} (_hv : v ≤ d) (f : Label v → SignType)
    (b : Label d) : SignType :=
  if h : b.val < 2^v then f ⟨b.val, h⟩ else 0

variable {u v : ℕ}

lemma pad_signs (a : Signs N u v) (hu : u+v ≤ N)
    (x : Fin 4 → Label N) :
    evalSigns a x =
      evalSigns (v:=N-u) (fun i y j => extendByZero (by omega) (a i y j)) x := by
  have h : 2^v ≤ 2^(N-u) := Nat.pow_le_pow_right (by decide) (by omega)
  unfold evalSigns
  refine Fintype.sum_congr _ _ fun i => Fintype.sum_congr _ _ fun j => ?_
  refine Fintype.sum_of_injective _ (Fin.castLE_injective h) _ _ ?_ ?_
  · intro l hl
    have hn : ¬l.val < 2^v := fun f => hl ⟨⟨l.val,f⟩,rfl⟩
    simp [extendByZero, hn]
  · intro l
    simp only [extendByZero,Fin.val_castLE,l.isLt,dite_eq_left]
    refine Fintype.sum_of_injective _ (Fin.castLE_injective h) _ _ ?_ ?_
    · intro b hb
      have hn : ¬b.val < 2^v := fun f => hb ⟨⟨b.val,f⟩,rfl⟩
      simp [hn]
    · intro b
      simp

def signTerm (a : Signs N u v) (hu : u+v ≤ N) (e : ℤ) :
    DyadicFourCycleTable N where
  p := u
  hp := by omega
  h := (-e).toNat
  table i y j := extendByZero (by omega) (a i y j)

set_option maxHeartbeats 550000 in
lemma sign_eval (a : Signs N u v) (hu : u+v ≤ N) (e : ℤ)
    (x : Fin 4 → Label N) :
    (signTerm a hu e).contract x = (evalSigns a x : ℝ) / 2^(-e).toNat := by
  rw [pad_signs a hu]
  simp only [DyadicFourCycleTable.contract, signTerm, evalSigns, Int.cast_sum, Int.cast_mul,
    SignType.intCast_cast]
  refine congrArg (fun r : ℝ => r / (2:ℝ)^(-e).toNat) ?_
  refine Fintype.sum_congr _ _ fun i => Fintype.sum_congr _ _ fun j => ?_
  exact Finset.sum_comm

lemma mod_sign (a : Signs N u v) (hu : u+v ≤ N) (e : ℤ)
    (x : Fin 4 → Label N) :
    ∃ z : ℤ, (2:ℝ)^e * (evalSigns a x : ℝ) = (signTerm a hu e).contract x + z := by
  rw [sign_eval]
  rcases le_total 0 e with he|he
  · refine ⟨(2^e.toNat-1)*evalSigns a x, ?_⟩
    have h1 : (-e).toNat = 0 := by omega
    rw [h1, pow_zero, div_one, ← Int.toNat_of_nonneg he, zpow_natCast]
    push_cast
    simp only [Int.toNat_natCast]
    ring
  · refine ⟨0, ?_⟩
    rw [Int.cast_zero, add_zero, ← zpow_natCast, Int.toNat_of_nonneg (by omega : 0 ≤ -e),
      zpow_neg, div_inv_eq_mul,mul_comm]

end CycleComparison
end
