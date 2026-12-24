module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.InformationTheory.CirculantEntropy.ProbeModel

/-!
# Embedding the changing bits into an input stream
-/

@[expose] public section
noncomputable section

open OMA.S_mo_176987 Finset Circulant Circulant.Conditional

namespace BinaryToeplitz.Online

set_option maxHeartbeats 950000

variable {w N : ℕ}


/-- The initial window is zero. On update r the bit from time j occupies
position N-1-r+j, with the oldest position numbered 0. -/
def convolution (F x : Fin N → Bool) (r : ℕ) : ℤ :=
  ∑ j ∈ range (r+1), bit (inputAt F (N-1-r+j)) * bit (inputAt x j)

def CorrectOn (F : Fin N → Bool) (p : Machine w) (x : Fin N → Bool) :=
  ∀ r < N, (runAt p x r).reply = convolution F x r

def Correct (F : Fin N → Bool) (p : Machine w) :=
  ∀ x, CorrectOn F p x

variable {t a g h : ℕ}

def replaceBlock (x : Fin N → Bool) (t : ℕ) (z : Fin a → Bool) : Fin N → Bool :=
  fun j => if hj : t ≤ j.val ∧ j.val < t+a then z ⟨j.val-t,by omega⟩ else x j

def sliceBlock (x : Fin N → Bool) (fit : t+a ≤ N) : Fin a → Bool :=
  fun j => x ⟨t+j.val,by omega⟩

private lemma outside (x : Fin N → Bool) (z : Fin a → Bool) (r : ℕ)
    (hr : r < t ∨ t+a ≤ r) :
    inputAt (replaceBlock x t z) r = inputAt x r := by
  by_cases hi : r < N
  · have h : ¬ (t ≤ r ∧ r < t+a) := by omega
    simp [inputAt, hi, replaceBlock, h]
  · simp [inputAt, hi]

private lemma inside (x : Fin N → Bool) (z : Fin a → Bool) (fit : t+a ≤ N) (j : Fin a) :
    inputAt (replaceBlock x t z) (t+j.val) = z j := by
  rw [inputAt, dite_eq_left (by omega), replaceBlock, dite_eq_left (by dsimp; omega)]
  congr 1
  ext
  dsimp
  omega

private def switchBlock (fit : t+a ≤ N) (b : (Fin N → Bool) × (Fin a → Bool)) :=
  (replaceBlock b.1 t b.2, sliceBlock b.1 fit)

private lemma switch_twice (fit : t+a ≤ N) :
    Function.Involutive (switchBlock fit) := by
  rintro ⟨x,z⟩
  apply Prod.ext
  · funext j
    change replaceBlock (replaceBlock x t z) t (sliceBlock x fit) j = x j
    unfold replaceBlock
    by_cases hj : t ≤ j.val ∧ j.val < t+a
    · rw [dite_eq_left hj,sliceBlock]
      congr 1
      ext
      dsimp
      omega
    · rw [dite_eq_right hj, dite_eq_right hj]
  · funext j
    change sliceBlock (replaceBlock x t z) fit j = z j
    have hh := inside x z fit j
    rwa [inputAt, dite_eq_left (by omega)] at hh

/-- Starting with a full uniform stream and replacing a substring by
independent uniform bits preserves the uniform distribution. -/
lemma sum_replace (f : (Fin N → Bool) → ℝ) (fit : t+a ≤ N) :
    (∑ x : Fin N → Bool, ∑ z : Fin a → Bool, f (replaceBlock x t z)) =
      (Fintype.card (Fin a → Bool) : ℝ) * ∑ x, f x := by
  let B := (Fin N → Bool) × (Fin a → Bool)
  let e : B ≃ B := ⟨switchBlock fit,switchBlock fit,switch_twice fit,switch_twice fit⟩
  calc
    _ = ∑ b : B, f (replaceBlock b.1 t b.2) := (Fintype.sum_prod_type _).symm
    _ = ∑ b : B, f b.1 := Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = _ := by
      dsimp only [B]
      rw [Fintype.sum_prod_type,Finset.mul_sum]
      simp [nsmul_eq_mul]

/-- During the third block, changing just the first block changes the
replies by the difference of two matrix-vector products. -/
lemma output_difference {F : Fin N → Bool} {M : Matrix (Fin h) (Fin a) ℤ}
    (fit : t+a+g+h ≤ N)
    (place : ∀ (i : Fin h) (j : Fin a) (u : Fin N),
      position N a g i j = u.val → bit (F u) = M i j)
    (x : Fin N → Bool) (z y : Fin a → Bool) (i : Fin h) :
    convolution F (replaceBlock x t z) (t+a+(g+i.val)) -
      convolution F (replaceBlock x t y) (t+a+(g+i.val)) = outputs M z i - outputs M y i := by
  let r := t+a+(g+i.val)
  let d (j : ℕ) := bit (inputAt F (N-1-r+j)) * bit (inputAt (replaceBlock x t z) j)
                    - bit (inputAt F (N-1-r+j)) * bit (inputAt (replaceBlock x t y) j)
  have hs : ∑ j ∈ Ico t (t+a), d j = ∑ j ∈ range (r+1), d j := by
    apply Finset.sum_subset
    · intro j hj
      rw [mem_Ico] at hj
      rw [mem_range]
      omega
    · intro j _ hj
      rw [mem_Ico] at hj
      have h' : j < t ∨ t+a ≤ j := by omega
      dsimp only [d]
      rw [outside x z j h',outside x y j h', sub_self]
  unfold convolution outputs Matrix.mulVec dotProduct
  rw [← sum_sub_distrib,← sum_sub_distrib]
  change ∑ j ∈ range (r+1), d j = _
  rw [← hs, Finset.sum_Ico_eq_sum_range,Nat.add_sub_cancel_left,
    ← Fin.sum_univ_eq_sum_range (fun j => d (t+j)) a]
  apply Finset.sum_congr rfl
  intro j _
  have hu : N-1-r+(t+j.val) < N := by dsimp only [r]; omega
  have he := place i j ⟨N-1-r+(t+j.val),hu⟩ (by dsimp only [position,r]; omega)
  have hm : bit (inputAt F (N-1-r+(t+j.val))) = M i j := by
    rw [inputAt,dite_eq_left hu]
    exact he
  dsimp only [d]
  rw [hm,inside x z (by omega) j, inside x y (by omega) j]

/-- The matrix output is determined by the transferred cells and the
updates outside the first block. No assumption on the distribution of
the algorithm's probe schedule is used. -/
theorem block_entropy {F : Fin N → Bool} {M : Matrix (Fin h) (Fin a) ℤ}
    (fit : t+a+g+h ≤ N) (place : ∀ (i : Fin h) (j : Fin a) (u : Fin N),
      position N a g i j = u.val → bit (F u) = M i j)
    {p : Machine w} (ok : Correct F p) :
    (Fintype.card (Fin N → Bool) : ℝ) * entropy (outputs M) ≤
      ∑ x : Fin N → Bool, (codeLength (transfer p x t (t+a) (t+a+g+h)) : ℝ) := by
  let cost (x : Fin N → Bool) := (codeLength (transfer p x t (t+a) (t+a+g+h)) : ℝ)
  have hp : (0:ℝ) < Fintype.card (Fin a → Bool) := by positivity
  have he (x : Fin N → Bool) :
      entropy (outputs M) * (Fintype.card (Fin a → Bool) : ℝ) ≤
      ∑ z : Fin a → Bool, cost (replaceBlock x t z) := by
    apply (le_div_iff₀ hp).mp
    apply message_bound (fun z : Fin a → Bool =>
      transfer p (replaceBlock x t z) t (t+a) (t+a+g+h)) (outputs M)
    intro z y msg
    funext i
    have hd := decode p (by omega)
      (fun r hr => (outside x z r (Or.inl hr)).trans (outside x y r (Or.inl hr)).symm)
      (fun r hr _ => (outside x z r (Or.inr hr)).trans (outside x y r (Or.inr hr)).symm)
      msg (g+i.val) (by omega)
    rw [ok _ _ (by omega),ok _ _ (by omega)] at hd
    apply sub_eq_zero.mp
    rw [← output_difference fit place x z y i,hd,sub_self]
  have hl := sum_le_sum (s:=univ) fun x _ => he x
  rw [sum_replace cost (t:=t) (a:=a) (by omega),sum_const,card_univ,nsmul_eq_mul,
      ← mul_assoc,mul_comm _ (Fintype.card (Fin a → Bool) : ℝ)] at hl
  exact (mul_le_mul_iff_right₀ hp).mp hl

end BinaryToeplitz.Online
end
