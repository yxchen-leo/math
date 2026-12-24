module

public import Math.Analysis.SkewHilbert.SignNorm
public import Math.Analysis.SkewHilbert.SignOrder8
public import Math.Analysis.SkewHilbert.SignOrder32
public import Math.Analysis.SkewHilbert.SignOrder64
public import Math.Analysis.SkewHilbert.SignOrder128

/-! # Verification of both numerical columns in Section 4.1 -/

@[expose] public section
noncomputable section
namespace HilbertEdge.FiniteSigns
open Matrix Complex
open scoped ComplexConjugate

variable {n D L : ℕ}

open OMA.S_oeis_a076823

theorem signs8 : Signs 494401607007
    210000000000 7 false ∧
    Signs 123600401757
      52500000000 7 true :=
  ⟨checked below8, checked above8⟩

theorem row8 : row 8 2.3542933667 3.028887 := by
  apply decimals (k:=3) (by decide) (by decide) (by norm_num)
  · calc
      _ = (494401607007:ℝ) /
          210000000000 := by norm_num
      _ < _ := norm_lower (by decide) signs8.1
  · calc
      _ < (123600401757:ℝ) /
          52500000000 := norm_upper (by decide) signs8.2
      _ = _ := by norm_num
  · norm_num
  · norm_num

theorem signs32 : Signs 20908466053745929659
    7220177644680000000 31 false ∧
    Signs 5227116513616986855867
      1805044411170000000000 31 true :=
  ⟨checked below32, checked above32⟩

theorem row32 : row 32 2.8958381750 2.269112 := by
  apply decimals (k:=5) (by decide) (by decide) (by norm_num)
  · calc
      _ = (20908466053745929659:ℝ) /
          7220177644680000000 := by norm_num
      _ < _ := norm_lower (by decide) signs32.1
  · calc
      _ < (5227116513616986855867:ℝ) /
          1805044411170000000000 := norm_upper (by decide) signs32.2
      _ = _ := by norm_num
  · norm_num
  · norm_num

theorem signs64 : Signs 5556754830973326938218067890260177
    1847292006410659792986502500000000 63 false ∧
    Signs 22227019324632224555436535478235309
      7389168025642639171946010000000000 63 true :=
  ⟨checked below64, checked above64⟩

theorem row64 : row 64 3.0080543908 2.054986 := by
  apply decimals (k:=6) (by decide) (by decide) (by norm_num)
  · calc
      _ = (5556754830973326938218067890260177:ℝ) /
          1847292006410659792986502500000000 := by norm_num
      _ < _ := norm_lower (by decide) signs64.1
  · calc
      _ < (22227019324632224555436535478235309:ℝ) /
          7389168025642639171946010000000000 := norm_upper (by decide) signs64.2
      _ = _ := by norm_num
  · norm_num
  · norm_num

theorem signs128 : Signs 1281040455022228158913278016552876982192460327842974949733711
    417304877843669111856367162638757391954339771501533500000000 127 false ∧
    Signs 25620809101279172933952898554770273969126721340768178537677287
      8346097556873382237127343252775147839086795430030670000000000 127 true :=
  ⟨checked below128, checked above128⟩

theorem row128 : row 128 3.0697950660 1.894071 := by
  apply decimals (k:=7) (by decide) (by decide) (by norm_num)
  · calc
      _ = (1281040455022228158913278016552876982192460327842974949733711:ℝ) /
          417304877843669111856367162638757391954339771501533500000000 := by norm_num
      _ < _ := norm_lower (by decide) signs128.1
  · calc
      _ < (25620809101279172933952898554770273969126721340768178537677287:ℝ) /
          8346097556873382237127343252775147839086795430030670000000000 := norm_upper (by decide) signs128.2
      _ = _ := by norm_num
  · norm_num
  · norm_num

theorem all_rows :
    row 8 2.3542933667 3.028887 ∧
    row 32 2.8958381750 2.269112 ∧
    row 64 3.0080543908 2.054986 ∧
    row 128 3.0697950660 1.894071 :=
  ⟨row8,row32,row64,row128⟩

end HilbertEdge.FiniteSigns
end
