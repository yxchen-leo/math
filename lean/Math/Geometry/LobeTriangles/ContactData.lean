module

public import Math.Geometry.LobeTriangles.LobeValue

/-!
# Fifteen terminal brackets for the integer comparisons

Row n encodes two adjacent multiples of 2^(-123) and a decimal
lower endpoint with 25 decimal places. The sign checks use powers
by repeated squaring. For the mass we use partial sums of degrees
91 and 92. No prior information about the optimum enters the tests.
-/

@[expose] public section
noncomputable section
namespace Lobe.Fixed.Curvature
open Set Real Filter
open scoped Topology

open IntegerOpt Lobe.Dual

def dyadic (k : ℕ) : V := (V.num k).shrink (2^123)
def signAt (b : V) (n : ℕ) (x : V) :=
  let u := x^2
  (1+u+2*V.num n*b*u*(1-u)/(1-b*u))*power (1-b*u) n - 1

def finalTest (a n k p : ℕ) : Bool :=
  let b := stepV a
  let l := dyadic k
  let r := dyadic (k+1)
  l.pos && V.lt l r && V.lt r 1 &&
    (signAt b n l).pos && V.lt (signAt b n r) 0 &&
    V.lt (decV p 25 * boundV n 92 0 1 b * (1-ordinate b n r)) l &&
    V.lt r (decV (p+1) 25 * boundV n 91 0 1 b * (1-ordinate b n l))

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem sign_187 : finalTest 10 187
    7273121069265503080134082598179928607 8953810230683146258921268 := by decide +kernel

theorem sign_188 : finalTest 10 188
    7258248542142909438106838933283040626 8953822758327290102570784 := by decide +kernel

theorem sign_189 : finalTest 10 189
    7243479553894123358759796765475464922 8953822006594365466587581 := by decide +kernel

theorem sign_18799 : finalTest 100 18799
    7259673967867094939182545616713106465 8955294653776064502400130 := by decide +kernel

theorem sign_18800 : finalTest 100 18800
    7259525452255453052804996015078342737 8955294657869719331632850 := by decide +kernel

theorem sign_18801 : finalTest 100 18801
    7259376947054182883682922869734535534 8955294660625177346825935 := by decide +kernel

theorem sign_18802 : finalTest 100 18802
    7259228452261949377616580600464157148 8955294662042834776105668 := by decide +kernel

theorem sign_18803 : finalTest 100 18803
    7259079967877417731081198906861638837 8955294662123087742596304 := by decide +kernel

theorem sign_18804 : finalTest 100 18804
    7258931493899253391165626544251245019 8955294660866332264449311 := by decide +kernel

theorem sign_1880000 : finalTest 1000 1880000
    7259538294618041843931645247576269433 8955309360491201923767398 := by decide +kernel

theorem sign_1880001 : finalTest 1000 1880001
    7259536809483900246443473983910787677 8955309360519945566639984 := by decide +kernel

theorem sign_1880002 : finalTest 1000 1880002
    7259535324350799741656354808203276579 8955309360548555379803784 := by decide +kernel

theorem sign_1880214 : finalTest 1000 1880214
    7259220499637133361583057799170821602 8955309363592866810319366 := by decide +kernel

theorem sign_1880215 : finalTest 1000 1880215
    7259219014725755173385900152913904194 8955309363592979926282439 := by decide +kernel

theorem sign_1880216 : finalTest 1000 1880216
    7259217529815417792193205736936650819 8955309363592959297324643 := by decide +kernel

end Lobe.Fixed.Curvature
end
