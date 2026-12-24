module

public import Math.Geometry.LobeTriangles.GaussianWide

/-!
# Arithmetic tests for one closed cell

Each comparison uses the real values carried by the interval
arithmetic. Strict inequalities in the first two tests locate
the contact. The next two tests make division and squaring safe.
-/

@[expose] public section
noncomputable section
namespace Lobe.Fixed.Curvature
open Set Real Filter
open scoped Topology

open Lobe.Dual

def betaV : V := 9999/10000
def leftTest (a c l : V) := (1+l+2*a*l*(1-l))*V.exp (-(c/betaV)*l)
def rightTest (a c r : V) := (1+r+2*c*r*(1-r)/betaV)*V.exp (-a*r)
def oddsV (a l : V) := 1/(2*l*(1/(1-l)+a))
def mixedV (a l : V) := 1/2-(1/betaV-1/2)*oddsV a l
def spatialV (a c l r : V) :=
  oddsV a l*(2*c/(betaV*(1-r))+c^2/betaV^2)-1/(4*r^2)
def capV (a c l r : V) :=
  (r/betaV)^2*oddsV a l*(1+oddsV a l)-(mixedV a l)^2/spatialV a c l r -
    gaussian (c/betaV) 4 false/gaussian a 0 false +
    (gaussian a 2 false/(betaV*gaussian (c/betaV) 0 false))^2

def edgeV (i : ℕ) := 7/4 + V.num i / 512
def nodeV (k : ℕ) := V.num k / 131072

def checkBounds (a c l r : V) : Bool :=
  V.pos (leftTest a c l - 1) && V.lt (rightTest a c r) 1 &&
  V.pos (mixedV a l) && V.pos (spatialV a c l r) &&
  V.below (capV a c l r) (-(9526/1000000))

def checkCell (i j k : ℕ) : Bool :=
  decide (0 < j ∧ j < k ∧ k < 131072) &&
  checkBounds (edgeV i) (edgeV (i+1)) (nodeV j) (nodeV k)

def checkSeries (i : ℕ) : List (ℕ × ℕ) → Bool
  | [] => decide (i = 128)
  | (j,k)::t => checkCell i j k && checkSeries (i+1) t

def witnesses : List (ℕ × ℕ) := [
  (64435,64586), (64380,64531), (64325,64476), (64270,64421),
  (64216,64366), (64161,64311), (64107,64257), (64052,64202),
  (63998,64148), (63944,64094), (63890,64039), (63836,63985),
  (63782,63931), (63728,63877), (63675,63824), (63621,63770),
  (63568,63716), (63514,63663), (63461,63609), (63408,63556),
  (63355,63503), (63302,63450), (63249,63397), (63196,63344),
  (63144,63291), (63091,63238), (63039,63186), (62987,63133),
  (62934,63081), (62882,63028), (62830,62976), (62778,62924),
  (62726,62872), (62674,62820), (62623,62768), (62571,62716),
  (62520,62665), (62468,62613), (62417,62562), (62366,62510),
  (62315,62459), (62264,62408), (62213,62357), (62162,62306),
  (62111,62255), (62060,62204), (62010,62153), (61959,62103),
  (61909,62052), (61859,62002), (61809,61951), (61758,61901),
  (61708,61851), (61659,61801), (61609,61751), (61559,61701),
  (61509,61651), (61460,61601), (61410,61552), (61361,61502),
  (61312,61453), (61262,61403), (61213,61354), (61164,61305),
  (61115,61256), (61066,61207), (61018,61158), (60969,61109),
  (60920,61060), (60872,61011), (60823,60963), (60775,60914),
  (60727,60866), (60678,60818), (60630,60769), (60582,60721),
  (60534,60673), (60487,60625), (60439,60577), (60391,60529),
  (60343,60481), (60296,60434), (60249,60386), (60201,60339),
  (60154,60291), (60107,60244), (60060,60197), (60013,60150),
  (59966,60102), (59919,60055), (59872,60008), (59825,59962),
  (59779,59915), (59732,59868), (59686,59822), (59639,59775),
  (59593,59729), (59547,59682), (59501,59636), (59455,59590),
  (59409,59544), (59363,59498), (59317,59452), (59271,59406),
  (59225,59360), (59180,59314), (59134,59268), (59089,59223),
  (59044,59177), (58998,59132), (58953,59087), (58908,59041),
  (58863,58996), (58818,58951), (58773,58906), (58728,58861),
  (58683,58816), (58639,58771), (58594,58726), (58550,58682),
  (58505,58637), (58461,58593), (58416,58548), (58372,58504),
  (58328,58459), (58284,58415), (58240,58371), (58196,58327)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem all_tests : checkSeries 0 witnesses := by decide +kernel

end Lobe.Fixed.Curvature
end
