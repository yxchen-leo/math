module

public import Math.Geometry.LobeTriangles.CoverMargins

/-!
# Strict bounds for blocks 19 through 60

Each kernel computation reads a single previously verified block.
The bound is a strict inequality on the corresponding real values.
-/

@[expose] public section
noncomputable section
namespace Lobe.Dual.Survey.Inventory
open Real

set_option maxRecDepth 10000
set_option maxHeartbeats 80000000

private theorem margin19 : blockTest (collect block19) := by decide +kernel
private theorem margin20 : blockTest (collect block20) := by decide +kernel
private theorem margin21 : blockTest (collect block21) := by decide +kernel
private theorem margin22 : blockTest (collect block22) := by decide +kernel
private theorem margin23 : blockTest (collect block23) := by decide +kernel
private theorem margin24 : blockTest (collect block24) := by decide +kernel
private theorem margin25 : blockTest (collect block25) := by decide +kernel
private theorem margin26 : blockTest (collect block26) := by decide +kernel
private theorem margin27 : blockTest (collect block27) := by decide +kernel
private theorem margin28 : blockTest (collect block28) := by decide +kernel
private theorem margin29 : blockTest (collect block29) := by decide +kernel
private theorem margin30 : blockTest (collect block30) := by decide +kernel
private theorem margin31 : blockTest (collect block31) := by decide +kernel
private theorem margin32 : blockTest (collect block32) := by decide +kernel
private theorem margin33 : blockTest (collect block33) := by decide +kernel
private theorem margin34 : blockTest (collect block34) := by decide +kernel
private theorem margin35 : blockTest (collect block35) := by decide +kernel
private theorem margin36 : blockTest (collect block36) := by decide +kernel
private theorem margin37 : blockTest (collect block37) := by decide +kernel
private theorem margin38 : blockTest (collect block38) := by decide +kernel
private theorem margin39 : blockTest (collect block39) := by decide +kernel
private theorem margin40 : blockTest (collect block40) := by decide +kernel
private theorem margin41 : blockTest (collect block41) := by decide +kernel
private theorem margin42 : blockTest (collect block42) := by decide +kernel
private theorem margin43 : blockTest (collect block43) := by decide +kernel
private theorem margin44 : blockTest (collect block44) := by decide +kernel
private theorem margin45 : blockTest (collect block45) := by decide +kernel
private theorem margin46 : blockTest (collect block46) := by decide +kernel
private theorem margin47 : blockTest (collect block47) := by decide +kernel
private theorem margin48 : blockTest (collect block48) := by decide +kernel
private theorem margin49 : blockTest (collect block49) := by decide +kernel
private theorem margin50 : blockTest (collect block50) := by decide +kernel
private theorem margin51 : blockTest (collect block51) := by decide +kernel
private theorem margin52 : blockTest (collect block52) := by decide +kernel
private theorem margin53 : blockTest (collect block53) := by decide +kernel
private theorem margin54 : blockTest (collect block54) := by decide +kernel
private theorem margin55 : blockTest (collect block55) := by decide +kernel
private theorem margin56 : blockTest (collect block56) := by decide +kernel
private theorem margin57 : blockTest (collect block57) := by decide +kernel
private theorem margin58 : blockTest (collect block58) := by decide +kernel
private theorem margin59 : blockTest (collect block59) := by decide +kernel
private theorem margin60 : blockTest (collect block60) := by decide +kernel

def batch19 : List (Block true true false) :=
  [collect block19, collect block20, collect block21, collect block22, collect block23, collect block24]

theorem test19 : tableTest batch19 :=
  (cons_test margin19 (cons_test margin20 (cons_test margin21 (cons_test margin22 (cons_test margin23 (cons_test margin24 empty_test))))))

def batch25 : List (Block true true false) :=
  [collect block25, collect block26, collect block27, collect block28, collect block29, collect block30]

theorem test25 : tableTest batch25 :=
  (cons_test margin25 (cons_test margin26 (cons_test margin27 (cons_test margin28 (cons_test margin29 (cons_test margin30 empty_test))))))

def batch31 : List (Block true true false) :=
  [collect block31, collect block32, collect block33, collect block34, collect block35, collect block36]

theorem test31 : tableTest batch31 :=
  (cons_test margin31 (cons_test margin32 (cons_test margin33 (cons_test margin34 (cons_test margin35 (cons_test margin36 empty_test))))))

def batch37 : List (Block true true false) :=
  [collect block37, collect block38, collect block39, collect block40, collect block41, collect block42]

theorem test37 : tableTest batch37 :=
  (cons_test margin37 (cons_test margin38 (cons_test margin39 (cons_test margin40 (cons_test margin41 (cons_test margin42 empty_test))))))

def batch43 : List (Block true true false) :=
  [collect block43, collect block44, collect block45, collect block46, collect block47, collect block48]

theorem test43 : tableTest batch43 :=
  (cons_test margin43 (cons_test margin44 (cons_test margin45 (cons_test margin46 (cons_test margin47 (cons_test margin48 empty_test))))))

def batch49 : List (Block true true false) :=
  [collect block49, collect block50, collect block51, collect block52, collect block53, collect block54]

theorem test49 : tableTest batch49 :=
  (cons_test margin49 (cons_test margin50 (cons_test margin51 (cons_test margin52 (cons_test margin53 (cons_test margin54 empty_test))))))

def batch55 : List (Block true true false) :=
  [collect block55, collect block56, collect block57, collect block58, collect block59, collect block60]

theorem test55 : tableTest batch55 :=
  (cons_test margin55 (cons_test margin56 (cons_test margin57 (cons_test margin58 (cons_test margin59 (cons_test margin60 empty_test))))))

end Lobe.Dual.Survey.Inventory
end
