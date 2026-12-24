module

public import Math.Geometry.LobeTriangles.CoverMargins

/-!
# Strict bounds for blocks 61 through 102

Each kernel computation reads a single previously verified block.
The bound is a strict inequality on the corresponding real values.
-/

@[expose] public section
noncomputable section
namespace Lobe.Dual.Survey.Inventory
open Real

set_option maxRecDepth 10000
set_option maxHeartbeats 80000000

private theorem margin61 : blockTest (collect block61) := by decide +kernel
private theorem margin62 : blockTest (collect block62) := by decide +kernel
private theorem margin63 : blockTest (collect block63) := by decide +kernel
private theorem margin64 : blockTest (collect block64) := by decide +kernel
private theorem margin65 : blockTest (collect block65) := by decide +kernel
private theorem margin66 : blockTest (collect block66) := by decide +kernel
private theorem margin67 : blockTest (collect block67) := by decide +kernel
private theorem margin68 : blockTest (collect block68) := by decide +kernel
private theorem margin69 : blockTest (collect block69) := by decide +kernel
private theorem margin70 : blockTest (collect block70) := by decide +kernel
private theorem margin71 : blockTest (collect block71) := by decide +kernel
private theorem margin72 : blockTest (collect block72) := by decide +kernel
private theorem margin73 : blockTest (collect block73) := by decide +kernel
private theorem margin74 : blockTest (collect block74) := by decide +kernel
private theorem margin75 : blockTest (collect block75) := by decide +kernel
private theorem margin76 : blockTest (collect block76) := by decide +kernel
private theorem margin77 : blockTest (collect block77) := by decide +kernel
private theorem margin78 : blockTest (collect block78) := by decide +kernel
private theorem margin79 : blockTest (collect block79) := by decide +kernel
private theorem margin80 : blockTest (collect block80) := by decide +kernel
private theorem margin81 : blockTest (collect block81) := by decide +kernel
private theorem margin82 : blockTest (collect block82) := by decide +kernel
private theorem margin83 : blockTest (collect block83) := by decide +kernel
private theorem margin84 : blockTest (collect block84) := by decide +kernel
private theorem margin85 : blockTest (collect block85) := by decide +kernel
private theorem margin86 : blockTest (collect block86) := by decide +kernel
private theorem margin87 : blockTest (collect block87) := by decide +kernel
private theorem margin88 : blockTest (collect block88) := by decide +kernel
private theorem margin89 : blockTest (collect block89) := by decide +kernel
private theorem margin90 : blockTest (collect block90) := by decide +kernel
private theorem margin91 : blockTest (collect block91) := by decide +kernel
private theorem margin92 : blockTest (collect block92) := by decide +kernel
private theorem margin93 : blockTest (collect block93) := by decide +kernel
private theorem margin94 : blockTest (collect block94) := by decide +kernel
private theorem margin95 : blockTest (collect block95) := by decide +kernel
private theorem margin96 : blockTest (collect block96) := by decide +kernel
private theorem margin97 : blockTest (collect block97) := by decide +kernel
private theorem margin98 : blockTest (collect block98) := by decide +kernel
private theorem margin99 : blockTest (collect block99) := by decide +kernel
private theorem margin100 : blockTest (collect block100) := by decide +kernel
private theorem margin101 : blockTest (collect block101) := by decide +kernel
private theorem margin102 : blockTest (collect block102) := by decide +kernel

def batch61 : List (Block true true false) :=
  [collect block61, collect block62, collect block63, collect block64, collect block65, collect block66]

theorem test61 : tableTest batch61 :=
  (cons_test margin61 (cons_test margin62 (cons_test margin63 (cons_test margin64 (cons_test margin65 (cons_test margin66 empty_test))))))

def batch67 : List (Block true true false) :=
  [collect block67, collect block68, collect block69, collect block70, collect block71, collect block72]

theorem test67 : tableTest batch67 :=
  (cons_test margin67 (cons_test margin68 (cons_test margin69 (cons_test margin70 (cons_test margin71 (cons_test margin72 empty_test))))))

def batch73 : List (Block true true false) :=
  [collect block73, collect block74, collect block75, collect block76, collect block77, collect block78]

theorem test73 : tableTest batch73 :=
  (cons_test margin73 (cons_test margin74 (cons_test margin75 (cons_test margin76 (cons_test margin77 (cons_test margin78 empty_test))))))

def batch79 : List (Block true true false) :=
  [collect block79, collect block80, collect block81, collect block82, collect block83, collect block84]

theorem test79 : tableTest batch79 :=
  (cons_test margin79 (cons_test margin80 (cons_test margin81 (cons_test margin82 (cons_test margin83 (cons_test margin84 empty_test))))))

def batch85 : List (Block true true false) :=
  [collect block85, collect block86, collect block87, collect block88, collect block89, collect block90]

theorem test85 : tableTest batch85 :=
  (cons_test margin85 (cons_test margin86 (cons_test margin87 (cons_test margin88 (cons_test margin89 (cons_test margin90 empty_test))))))

def batch91 : List (Block true true false) :=
  [collect block91, collect block92, collect block93, collect block94, collect block95, collect block96]

theorem test91 : tableTest batch91 :=
  (cons_test margin91 (cons_test margin92 (cons_test margin93 (cons_test margin94 (cons_test margin95 (cons_test margin96 empty_test))))))

def batch97 : List (Block true true false) :=
  [collect block97, collect block98, collect block99, collect block100, collect block101, collect block102]

theorem test97 : tableTest batch97 :=
  (cons_test margin97 (cons_test margin98 (cons_test margin99 (cons_test margin100 (cons_test margin101 (cons_test margin102 empty_test))))))

end Lobe.Dual.Survey.Inventory
end
