module

public import Math.Analysis.SkewHilbert.SignSound
public import Math.Analysis.SkewHilbert.SignOrder8
public import Math.Analysis.SkewHilbert.SignOrder32
public import Math.Analysis.SkewHilbert.SignOrder64
public import Math.Analysis.SkewHilbert.SignOrder128

/-! # The leading minors in equation (4.1) at both decimal endpoints -/

@[expose] public section
noncomputable section
namespace HilbertEdge.FiniteSigns
open Matrix Complex
open scoped ComplexConjugate

variable {n D L : ℕ}

/-- Denominator of w / 10^10 in lowest terms, extended by the common multiples. -/
def common (k w : ℕ) : ℕ :=
  (List.range k).foldl (fun d i => Nat.lcm d (i+1)) (10^10 / Nat.gcd w (10^10))

def diagNum (k w : ℕ) := (w * common k w) / (10^10)

def minor (k w j : ℕ) :=
  (sectionH (diagNum k w) (common k w) j).det

/-- The determinants are real. The exceptional negative entry is the last
minor at the lower endpoint. -/
def brackets (k w : ℕ) :=
  (∀ j : ℕ, 0 < j → j ≤ k →
      0 < (minor k w j).re ∧ (minor k w j).im = 0) ∧
  (minor k w (k+1)).re < 0 ∧ (minor k w (k+1)).im = 0 ∧
  (∀ j : ℕ, 0 < j → j ≤ k+1 →
      0 < (minor k (w+1) j).re ∧ (minor k (w+1) j).im = 0)

theorem minor_pos {k w i : ℕ}
    (h : AtCorner (diagNum k w) (common k w) i true) :
    0 < (minor k w (i+1)).re ∧ (minor k w (i+1)).im = 0 := by
  refine ⟨determinant_sign h,?_⟩
  obtain ⟨_,e,_,_,_,_,he⟩ := h
  rw [minor,he]; simp

theorem signs_to_brackets {k w : ℕ}
    (hlo : test k (common k w) (diagNum k w) false = true)
    (hhi : test k (common k (w+1)) (diagNum k (w+1)) true = true) :
    brackets k w := by
  have lo := checked hlo
  have hi := checked hhi
  refine ⟨?_,determinant_sign lo.2,?_,?_⟩
  · rintro (_|j) hj hk
    · omega
    exact minor_pos (lo.1 j hk)
  · obtain ⟨_,e,_,_,_,_,he⟩ := lo.2
    rw [minor,he];simp
  · rintro (_|j) hj hk
    · omega
    apply minor_pos
    rcases lt_or_eq_of_le (Nat.le_of_succ_le_succ hk) with h|rfl
    · exact hi.1 _ h
    · exact hi.2

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
theorem all_minors :
    brackets 7 23542933667 ∧ brackets 31 28958381750 ∧
    brackets 63 30080543908 ∧ brackets 127 30697950660 := by
  refine ⟨signs_to_brackets ?_ ?_,signs_to_brackets ?_ ?_,
    signs_to_brackets ?_ ?_,signs_to_brackets ?_ ?_⟩
  · have hs : common 7 (23542933667) =
        210000000000 := by decide +kernel
    have hd : diagNum 7 (23542933667) =
        494401607007 := by decide +kernel
    rw [hs,hd]
    exact below8
  · have hs : common 7 (23542933667+1) =
        52500000000 := by decide +kernel
    have hd : diagNum 7 (23542933667+1) =
        123600401757 := by decide +kernel
    rw [hs,hd]
    exact above8
  · have hs : common 31 (28958381750) =
        7220177644680000000 := by decide +kernel
    have hd : diagNum 31 (28958381750) =
        20908466053745929659 := by decide +kernel
    rw [hs,hd]
    exact below32
  · have hs : common 31 (28958381750+1) =
        1805044411170000000000 := by decide +kernel
    have hd : diagNum 31 (28958381750+1) =
        5227116513616986855867 := by decide +kernel
    rw [hs,hd]
    exact above32
  · have hs : common 63 (30080543908) =
        1847292006410659792986502500000000 := by decide +kernel
    have hd : diagNum 63 (30080543908) =
        5556754830973326938218067890260177 := by decide +kernel
    rw [hs,hd]
    exact below64
  · have hs : common 63 (30080543908+1) =
        7389168025642639171946010000000000 := by decide +kernel
    have hd : diagNum 63 (30080543908+1) =
        22227019324632224555436535478235309 := by decide +kernel
    rw [hs,hd]
    exact above64
  · have hs : common 127 (30697950660) =
        417304877843669111856367162638757391954339771501533500000000 := by decide +kernel
    have hd : diagNum 127 (30697950660) =
        1281040455022228158913278016552876982192460327842974949733711 := by decide +kernel
    rw [hs,hd]
    exact below128
  · have hs : common 127 (30697950660+1) =
        8346097556873382237127343252775147839086795430030670000000000 := by decide +kernel
    have hd : diagNum 127 (30697950660+1) =
        25620809101279172933952898554770273969126721340768178537677287 := by decide +kernel
    rw [hs,hd]
    exact above128

end HilbertEdge.FiniteSigns
end
