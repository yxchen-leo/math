module

public import Math.Geometry.LobeTriangles.CoverMargins

/-!
# Strict bounds for blocks 103 through 140

Each kernel computation reads a single previously verified block.
The bound is a strict inequality on the corresponding real values.
-/

@[expose] public section
noncomputable section
namespace Lobe.Dual.Survey.Inventory
open Real

set_option maxRecDepth 10000
set_option maxHeartbeats 80000000

private theorem margin103 : blockTest (collect block103) := by decide +kernel
private theorem margin104 : blockTest (collect block104) := by decide +kernel
private theorem margin105 : blockTest (collect block105) := by decide +kernel
private theorem margin106 : blockTest (collect block106) := by decide +kernel
private theorem margin107 : blockTest (collect block107) := by decide +kernel
private theorem margin108 : blockTest (collect block108) := by decide +kernel
private theorem margin109 : blockTest (collect block109) := by decide +kernel
private theorem margin110 : blockTest (collect block110) := by decide +kernel
private theorem margin111 : blockTest (collect block111) := by decide +kernel
private theorem margin112 : blockTest (collect block112) := by decide +kernel
private theorem margin113 : blockTest (collect block113) := by decide +kernel
private theorem margin114 : blockTest (collect block114) := by decide +kernel
private theorem margin115 : blockTest (collect block115) := by decide +kernel
private theorem margin116 : blockTest (collect block116) := by decide +kernel
private theorem margin117 : blockTest (collect block117) := by decide +kernel
private theorem margin118 : blockTest (collect block118) := by decide +kernel
private theorem margin119 : blockTest (collect block119) := by decide +kernel
private theorem margin120 : blockTest (collect block120) := by decide +kernel
private theorem margin121 : blockTest (collect block121) := by decide +kernel
private theorem margin122 : blockTest (collect block122) := by decide +kernel
private theorem margin123 : blockTest (collect block123) := by decide +kernel
private theorem margin124 : blockTest (collect block124) := by decide +kernel
private theorem margin125 : blockTest (collect block125) := by decide +kernel
private theorem margin126 : blockTest (collect block126) := by decide +kernel
private theorem margin127 : blockTest (collect block127) := by decide +kernel
private theorem margin128 : blockTest (collect block128) := by decide +kernel
private theorem margin129 : blockTest (collect block129) := by decide +kernel
private theorem margin130 : blockTest (collect block130) := by decide +kernel
private theorem margin131 : blockTest (collect block131) := by decide +kernel
private theorem margin132 : blockTest (collect block132) := by decide +kernel
private theorem margin133 : blockTest (collect block133) := by decide +kernel
private theorem margin134 : blockTest (collect block134) := by decide +kernel
private theorem margin135 : blockTest (collect block135) := by decide +kernel
private theorem margin136 : blockTest (collect block136) := by decide +kernel
private theorem margin137 : blockTest (collect block137) := by decide +kernel
private theorem margin138 : blockTest (collect block138) := by decide +kernel
private theorem margin139 : blockTest (collect block139) := by decide +kernel
private theorem margin140 : blockTest (collect block140) := by decide +kernel

def batch103 : List (Block true true false) :=
  [collect block103, collect block104, collect block105, collect block106, collect block107, collect block108]

theorem test103 : tableTest batch103 :=
  (cons_test margin103 (cons_test margin104 (cons_test margin105 (cons_test margin106 (cons_test margin107 (cons_test margin108 empty_test))))))

def batch109 : List (Block true true false) :=
  [collect block109, collect block110, collect block111, collect block112, collect block113, collect block114]

theorem test109 : tableTest batch109 :=
  (cons_test margin109 (cons_test margin110 (cons_test margin111 (cons_test margin112 (cons_test margin113 (cons_test margin114 empty_test))))))

def batch115 : List (Block true true false) :=
  [collect block115, collect block116, collect block117, collect block118, collect block119, collect block120]

theorem test115 : tableTest batch115 :=
  (cons_test margin115 (cons_test margin116 (cons_test margin117 (cons_test margin118 (cons_test margin119 (cons_test margin120 empty_test))))))

def batch121 : List (Block true true false) :=
  [collect block121, collect block122, collect block123, collect block124, collect block125, collect block126]

theorem test121 : tableTest batch121 :=
  (cons_test margin121 (cons_test margin122 (cons_test margin123 (cons_test margin124 (cons_test margin125 (cons_test margin126 empty_test))))))

def batch127 : List (Block true true false) :=
  [collect block127, collect block128, collect block129, collect block130, collect block131, collect block132]

theorem test127 : tableTest batch127 :=
  (cons_test margin127 (cons_test margin128 (cons_test margin129 (cons_test margin130 (cons_test margin131 (cons_test margin132 empty_test))))))

def batch133 : List (Block true true false) :=
  [collect block133, collect block134, collect block135, collect block136, collect block137, collect block138]

theorem test133 : tableTest batch133 :=
  (cons_test margin133 (cons_test margin134 (cons_test margin135 (cons_test margin136 (cons_test margin137 (cons_test margin138 empty_test))))))

def batch139 : List (Block true true false) :=
  [collect block139, collect block140]

theorem test139 : tableTest batch139 :=
  (cons_test margin139 (cons_test margin140 empty_test))

end Lobe.Dual.Survey.Inventory
end
