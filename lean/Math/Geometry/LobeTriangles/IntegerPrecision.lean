module

public import Math.Geometry.LobeTriangles.TerminalBrackets

/-!
# Contact and ratio enclosures to 25 decimal places

For each row, k and k + 1 are consecutive dyadic numerators at
denominator 2^123. The final two inequalities are strict. The first
25 decimal places of each ratio are determined without a rounding tie.
-/

@[expose] public section
noncomputable section
namespace Lobe.Fixed.Curvature
open Set Real Filter
open scoped Topology

open IntegerOpt

def enclosed (a n k p : ℕ) : Prop :=
  point (step a) (n*step a) ∈ Ioo ((k:ℝ)/2^123) ((k+1:ℝ)/2^123) ∧
  (p:ℝ)/10^25 < value a n ∧ value a n < (p+1:ℝ)/10^25

theorem precision_187 : enclosed 10 187
    7273121069265503080134082598179928607 8953810230683146258921268 :=
  endpoints (by norm_num) (by norm_num [step]) sign_187

theorem precision_188 : enclosed 10 188
    7258248542142909438106838933283040626 8953822758327290102570784 :=
  endpoints (by norm_num) (by norm_num [step]) sign_188

theorem precision_189 : enclosed 10 189
    7243479553894123358759796765475464922 8953822006594365466587581 :=
  endpoints (by norm_num) (by norm_num [step]) sign_189

theorem precision_18799 : enclosed 100 18799
    7259673967867094939182545616713106465 8955294653776064502400130 :=
  endpoints (by norm_num) (by norm_num [step]) sign_18799

theorem precision_18800 : enclosed 100 18800
    7259525452255453052804996015078342737 8955294657869719331632850 :=
  endpoints (by norm_num) (by norm_num [step]) sign_18800

theorem precision_18801 : enclosed 100 18801
    7259376947054182883682922869734535534 8955294660625177346825935 :=
  endpoints (by norm_num) (by norm_num [step]) sign_18801

theorem precision_18802 : enclosed 100 18802
    7259228452261949377616580600464157148 8955294662042834776105668 :=
  endpoints (by norm_num) (by norm_num [step]) sign_18802

theorem precision_18803 : enclosed 100 18803
    7259079967877417731081198906861638837 8955294662123087742596304 :=
  endpoints (by norm_num) (by norm_num [step]) sign_18803

theorem precision_18804 : enclosed 100 18804
    7258931493899253391165626544251245019 8955294660866332264449311 :=
  endpoints (by norm_num) (by norm_num [step]) sign_18804

theorem precision_1880000 : enclosed 1000 1880000
    7259538294618041843931645247576269433 8955309360491201923767398 :=
  endpoints (by norm_num) (by norm_num [step]) sign_1880000

theorem precision_1880001 : enclosed 1000 1880001
    7259536809483900246443473983910787677 8955309360519945566639984 :=
  endpoints (by norm_num) (by norm_num [step]) sign_1880001

theorem precision_1880002 : enclosed 1000 1880002
    7259535324350799741656354808203276579 8955309360548555379803784 :=
  endpoints (by norm_num) (by norm_num [step]) sign_1880002

theorem precision_1880214 : enclosed 1000 1880214
    7259220499637133361583057799170821602 8955309363592866810319366 :=
  endpoints (by norm_num) (by norm_num [step]) sign_1880214

theorem precision_1880215 : enclosed 1000 1880215
    7259219014725755173385900152913904194 8955309363592979926282439 :=
  endpoints (by norm_num) (by norm_num [step]) sign_1880215

theorem precision_1880216 : enclosed 1000 1880216
    7259217529815417792193205736936650819 8955309363592959297324643 :=
  endpoints (by norm_num) (by norm_num [step]) sign_1880216

end Lobe.Fixed.Curvature
end
