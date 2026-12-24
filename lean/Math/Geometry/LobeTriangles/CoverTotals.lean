module

public import Math.Geometry.LobeTriangles.CoverReader
public import Math.Geometry.LobeTriangles.Survey

/-!
# Table 1, read from the statements of the 143 checked blocks

Each record takes its flags, depth, bit string and route from an existing
proof of the geometric test. No second copy of the trial data is needed.
The extra checks below concern binary encoding and the number of leaves.
-/

@[expose] public section
noncomputable section
namespace Lobe.Dual.Survey.Inventory

/-- A block carrying the geometrical check at its specified route. -/
structure Block (i j k : Bool) where
  d : ℕ
  n : ℕ
  h : ℕ
  p : ℕ
  verified : verify i j k d n (route (start i j k) h p) = true

variable {i j k : Bool}

def collect {d n h p : ℕ}
    (a : verify i j k d n (route (start i j k) h p) = true) :
    Block i j k := ⟨d,n,h,p,a⟩

def scan : List (Block i j k) → Reading → Option Counts
  | [], r => finish r
  | a::as, r =>
    match tally a.d a.n a.h a.p r with
    | none => none
    | some r' => scan as r'

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def group000 : List (Block false false false) :=
  [collect block0]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 40000000 in
theorem count000 : scan group000 beginCount = some ⟨1,28,0⟩ := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def group001 : List (Block false false true) :=
  [collect block1]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 40000000 in
theorem count001 : scan group001 beginCount = some ⟨1,2,0⟩ := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def group100 : List (Block true false false) :=
  [collect block2, collect block3, collect block4, collect block5,
   collect block6]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 40000000 in
theorem count100 : scan group100 beginCount = some ⟨5,81,0⟩ := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def group101 : List (Block true false true) :=
  [collect block7]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 40000000 in
theorem count101 : scan group101 beginCount = some ⟨1,8,0⟩ := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def group010 : List (Block false true false) :=
  [collect block8, collect block9, collect block10, collect block11,
   collect block12, collect block13, collect block14, collect block15,
   collect block16, collect block17]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 40000000 in
theorem count010 : scan group010 beginCount = some ⟨10,316,0⟩ := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def group011 : List (Block false true true) :=
  [collect block18]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 40000000 in
theorem count011 : scan group011 beginCount = some ⟨1,13,0⟩ := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def group110 : List (Block true true false) :=
  [collect block19, collect block20, collect block21, collect block22,
   collect block23, collect block24, collect block25, collect block26,
   collect block27, collect block28, collect block29, collect block30,
   collect block31, collect block32, collect block33, collect block34,
   collect block35, collect block36, collect block37, collect block38,
   collect block39, collect block40, collect block41, collect block42,
   collect block43, collect block44, collect block45, collect block46,
   collect block47, collect block48, collect block49, collect block50,
   collect block51, collect block52, collect block53, collect block54,
   collect block55, collect block56, collect block57, collect block58,
   collect block59, collect block60, collect block61, collect block62,
   collect block63, collect block64, collect block65, collect block66,
   collect block67, collect block68, collect block69, collect block70,
   collect block71, collect block72, collect block73, collect block74,
   collect block75, collect block76, collect block77, collect block78,
   collect block79, collect block80, collect block81, collect block82,
   collect block83, collect block84, collect block85, collect block86,
   collect block87, collect block88, collect block89, collect block90,
   collect block91, collect block92, collect block93, collect block94,
   collect block95, collect block96, collect block97, collect block98,
   collect block99, collect block100, collect block101, collect block102,
   collect block103, collect block104, collect block105, collect block106,
   collect block107, collect block108, collect block109, collect block110,
   collect block111, collect block112, collect block113, collect block114,
   collect block115, collect block116, collect block117, collect block118,
   collect block119, collect block120, collect block121, collect block122,
   collect block123, collect block124, collect block125, collect block126,
   collect block127, collect block128, collect block129, collect block130,
   collect block131, collect block132, collect block133, collect block134,
   collect block135, collect block136, collect block137, collect block138,
   collect block139, collect block140]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 40000000 in
theorem count110 : scan group110 beginCount = some ⟨122,3115,69⟩ := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
def group111 : List (Block true true true) :=
  [collect block141, collect block142]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 40000000 in
theorem count111 : scan group111 beginCount = some ⟨2,50,0⟩ := by
  decide +kernel

end Lobe.Dual.Survey.Inventory
end
