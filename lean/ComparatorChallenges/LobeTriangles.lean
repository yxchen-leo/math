module

public import Mathlib

/-! Independent statements. Each placeholder marks one target. See NOTICE for credits. -/

@[expose] public section
noncomputable section
namespace LobeTrianglesClaim

open Set Polynomial MeasureTheory Filter
open scoped Topology Polynomial Interval

def band (L U : ℝ) (f g : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc L U ∧ p.2 ∈ Icc (f p.1) (g p.1)}

def lobe (P : ℝ[X]) (L U : ℝ) :=
  band L U (fun x => min 0 (P.eval x)) (fun x => max 0 (P.eval x))

def triangle (l u a d : ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ z ∈ Icc l u, ∃ t ∈ Icc (0:ℝ) 1, p = ((1-t)*z+t*a,t*d)}

def ratios : Set ℝ :=
  {r | ∃ (P : ℝ[X]) (L U l u a d : ℝ), P.Splits ∧
    P.eval L = 0 ∧ P.eval U = 0 ∧ (∀ x ∈ Ioo L U, P.eval x ≠ 0) ∧
    l < u ∧ d ≠ 0 ∧ triangle l u a d ⊆ lobe P L U ∧
    r = volume.real (triangle l u a d) / volume.real (lobe P L U)}

def region (A : ℝ) (n : ℕ) :=
  band (-1) 1 (fun _ => 0) (fun x => (-1:ℝ)^(n-1)*(x^2-1)*((x/A)^2-1)^n)

def family (A : ℝ) : Set ℝ :=
  {r | ∃ (n : ℕ) (l u a d : ℝ), 0 < n ∧ l < u ∧ d ≠ 0 ∧
    triangle l u a d ⊆ region A n ∧
    r = volume.real (triangle l u a d) / volume.real (region A n)}

def gaussian (d x : ℝ) := (1-x^2)*Real.exp (-d*x^2)

def slice (A : ℝ) (n : ℕ) : Set ℝ :=
  {r | ∃ (l u a d : ℝ), l < u ∧ d ≠ 0 ∧ triangle l u a d ⊆ region A n ∧
    r = volume.real (triangle l u a d) / volume.real (region A n)}

def optimum (A : ℝ) (n : ℕ) : Prop :=
  0 < n ∧ sSup (slice A n) = sSup (family A) ∧
  ∀ k : ℕ, 0 < k → k ≠ n → sSup (slice A k) < sSup (slice A n)

def atTwenty (A : ℝ) (n : ℕ) (p : ℝ) : Prop :=
  p/10^20 < sSup (slice A n) ∧ sSup (slice A n) < (p+1)/10^20

def moment (j : ℕ) (d : ℝ) := ∫ x in (-1:ℝ)..1, x^(2*j) * Real.exp (-d*x^2)
def q (d : ℝ) := moment 2 d / moment 1 d
def psi (d : ℝ) := 1 + q d + 2*(d*q d)*(1-q d) - Real.exp (d*q d)
def peakRatio (d : ℝ) :=
  sSup {r | ∃ z : ℝ × ℝ, (z.1 ∈ Icc (0:ℝ) 1 ∧ z.2 ∈ Icc (0:ℝ) 1 ∧
    ∀ v ∈ Icc (0:ℝ) 1, v*z.2 ≤ gaussian d ((1-v)*z.1)) ∧
    r = z.1*z.2/(∫ x in (-1:ℝ)..1, gaussian d x)}

namespace Catalogue
-- Definitions from Left to Solve, mo-441947. Credit to strickvl.
noncomputable def shoulder (w s : ℝ) : ℝ := if 0 < w then max 0 (1 - s / w) else 0

noncomputable def ratios : Set ℝ :=
  {r | ∃ (p : ℝ[X]) (a L U : ℝ), p.Splits ∧ a ∈ Icc (-1 : ℝ) 1 ∧ L ≤ -1 ∧ 1 ≤ U ∧
    p.eval L = 0 ∧ p.eval U = 0 ∧ (∀ x ∈ Ioo L U, 0 < p.eval x) ∧ 1 ≤ p.eval a ∧
    (∀ s ∈ Icc 0 (a-L), shoulder (a+1) s ≤ p.eval (a-s)) ∧
    (∀ s ∈ Icc 0 (U-a), shoulder (1-a) s ≤ p.eval (a+s)) ∧
    r = 1 / (∫ x in L..U, p.eval x)}

noncomputable def family (A : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (1 - x^2) * (1 - (x/A)^2)^n

noncomputable def familyRatios (A : ℝ) : Set ℝ :=
  {r | ∃ (n : ℕ) (l u a h : ℝ), 0 < n ∧ -1 ≤ l ∧ l < u ∧ u ≤ 1 ∧ a ∈ Icc l u ∧ 0 < h ∧
    (∀ t ∈ Icc (0 : ℝ) 1, t*h ≤ family A n ((1-t)*l+t*a)) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, t*h ≤ family A n ((1-t)*u+t*a)) ∧
    r = ((u-l)*h/2)/(∫ x in (-1:ℝ)..1, family A n x)}

def FullStatement : Prop := sSup ratios < 1 ∧
    Tendsto (fun A => sSup (familyRatios A)) atTop (𝓝 (sSup ratios))

end Catalogue

def atTwentyFive (A : ℝ) (n p : ℕ) : Prop :=
  (p:ℝ)/10^25 < sSup (slice A n) ∧ sSup (slice A n) < (p+1:ℝ)/10^25

def realProfile (b d x : ℝ) :=
  (1-x^2)*Real.exp (-d * (-Real.log (1-b*x^2)/b))

def logOptimum (b d : ℝ) :=
  Real.log (sSup {r | ∃ z : ℝ × ℝ, (z.1 ∈ Icc (0:ℝ) 1 ∧ z.2 ∈ Icc (0:ℝ) 1 ∧
    ∀ v ∈ Icc (0:ℝ) 1, v*z.2 ≤ realProfile b d ((1-v)*z.1)) ∧
    r = z.1*z.2}) - Real.log (∫ x in (-1:ℝ)..1, realProfile b d x)

theorem value :
    ∃ (d t w : ℝ), d ∈ Icc (1.88 : ℝ) 1.89 ∧ 0 < t ∧ t < w ∧ w < 1 ∧
      gaussian d t = 1 - t/w ∧
      1/(w-t) = 2*t/(1-t^2) + 2*d*t ∧
      (w-t)*t = (∫ x in (-1:ℝ)..1, x^2 * gaussian d x) / (∫ x in (-1:ℝ)..1, gaussian d x) ∧
      (∀ x : ℝ, 0 ≤ x → 1-x/w ≤ gaussian d x) ∧
      sSup ratios = w / (∫ x in (-1:ℝ)..1, gaussian d x) := by
  sorry

theorem digits :
    (895530951209085040898990814777983:ℝ) / 10^33 < sSup ratios ∧
    sSup ratios < (895530951209085040898990814777984:ℝ) / 10^33 := by
  sorry

theorem not_attained : sSup ratios ∉ ratios := by
  sorry

theorem fixed {A : ℝ} (hA : 1 < A) :
    ∃ (n : ℕ) (w h : ℝ), 0 < n ∧ n ≤ 2000 * ⌈100000*A^4⌉₊ ∧ 0 < w ∧ 0 < h ∧
      triangle (-w) w 0 h ⊆ region A n ∧
      IsGreatest (family A) (volume.real (triangle (-w) w 0 h) / volume.real (region A n)) := by
  sorry

theorem limit :
    (∀ A : ℝ, 1 < A → sSup (family A) < sSup ratios) ∧
    Tendsto (fun A => sSup (family A)) atTop (𝓝 (sSup ratios)) := by
  sorry

theorem digits48 :
    (895530951209085040898990814777983917584743713411:ℝ)/10^48 < sSup ratios ∧
    sSup ratios < 895530951209085040898990814777983917584743713412/10^48 := by
  sorry

theorem rounding : (0.8955305:ℝ) < sSup ratios ∧ sSup ratios < 0.89553105 := by
  sorry

theorem range : ratios = Ioo (0:ℝ) (sSup ratios) := by
  sorry

theorem range_fixed {A : ℝ} (hA : 1 < A) : family A = Ioc (0:ℝ) (sSup (family A)) := by
  sorry

theorem range_slice {A : ℝ} {n : ℕ} (hA : 1 < A) (hn : 0 < n) :
    slice A n = Ioc (0:ℝ) (sSup (slice A n)) := by
  sorry

theorem eventual {r : ℝ} (hr : r ∈ ratios) : ∀ᶠ A : ℝ in atTop, r ∈ family A := by
  sorry

theorem normalized : ratios = Catalogue.ratios := by
  sorry

theorem normalized_family {A : ℝ} (hA : 1 < A) : family A = Catalogue.familyRatios A := by
  sorry

theorem transfer (h : sSup ratios < 1 ∧
    Tendsto (fun A => sSup (family A)) atTop (𝓝 (sSup ratios))) : Catalogue.FullStatement := by
  sorry

theorem catalogue : Catalogue.FullStatement := by
  sorry

theorem root : ∃! d : ℝ, 0 ≤ d ∧ psi d = 0 := by
  sorry

theorem location {d : ℝ} (hd : 0 ≤ d) (he : psi d = 0) :
    18802149351978898185943815421326964133899805092904192603789/10^58 < d ∧ d < 18802149351978898185943815421326964133899805092904192603790/10^58 ∧
    6826536966976753862368653462451264724177109612672835120/10^55 < Real.sqrt (q d) ∧
    Real.sqrt (q d) < 6826536966976753862368653462451264724177109612672835121/10^55 := by
  sorry

theorem contact {d : ℝ} (h : Real.log 2 < d) :
    ∃! u : ℝ, u ∈ Ioo (0:ℝ) 1 ∧ 1 + u + 2*d*u*(1-u) - Real.exp (d*u) = 0 := by
  sorry

theorem small {d : ℝ} (hd : 0 ≤ d) (h : d ≤ Real.log 2) :
    peakRatio d = 1 / (∫ x in (-1:ℝ)..1, gaussian d x) := by
  sorry

theorem shape {d : ℝ} (hd : 0 ≤ d) (h : psi d = 0) :
    ContinuousOn peakRatio (Ici (0:ℝ)) ∧ StrictMonoOn peakRatio (Icc 0 d) ∧
    StrictAntiOn peakRatio (Ici d) ∧ peakRatio d = sSup ratios := by
  sorry

theorem uniform {A : ℝ} {n : ℕ} (hA : 1 < A) (hn : 0 < n) :
    let b := 1-1/A^2
    let d := (n:ℝ)/A^2
    Real.sqrt b * peakRatio (d/b) ≤ sSup (slice A n) ∧
    sSup (slice A n) ≤ peakRatio d / Real.sqrt b := by
  sorry

theorem profile_limit {ι : Type*} {l : Filter ι} {A : ι → ℝ} {n : ι → ℕ}
    {d : ℝ} (hA : Tendsto A l atTop) (hn : ∀ᶠ k in l, 0 < n k) (hd : 0 ≤ d)
    (h : Tendsto (fun k => (n k : ℝ)/(A k)^2) l (𝓝 d)) :
    Tendsto (fun k => sSup (slice (A k) (n k))) l (𝓝 (peakRatio d)) := by
  sorry

theorem near {ι : Type*} {l : Filter ι} {A R : ι → ℝ} {n : ι → ℕ} {d : ℝ}
    (hd : 0 ≤ d) (he : psi d = 0) (hA : Tendsto A l atTop)
    (h : ∀ᶠ k in l, 0 < n k ∧ R k ∈ slice (A k) (n k))
    (hr : Tendsto R l (𝓝 (sSup ratios))) :
    Tendsto (fun k => (n k : ℝ)/(A k)^2) l (𝓝 d) := by
  sorry

theorem exponents {ι : Type*} {l : Filter ι} {A : ι → ℝ} {n : ι → ℕ} {d : ℝ}
    (hd : 0 ≤ d) (he : psi d = 0) (hA : Tendsto A l atTop) (hn : ∀ᶠ k in l, 0 < n k) :
    Tendsto (fun k => sSup (family (A k))-sSup (slice (A k) (n k))) l (𝓝 0) ↔
    Tendsto (fun k => (n k : ℝ)/(A k)^2) l (𝓝 d) := by
  sorry

theorem optimal10 : optimum 10 188 := by
  sorry

theorem optimal100 : optimum 100 18803 := by
  sorry

theorem optimal1000 : optimum 1000 1880215 := by
  sorry

theorem row188 :
    atTwenty 10 187 89538102306831462589 ∧
    atTwenty 10 188 89538227583272901025 ∧
    atTwenty 10 189 89538220065943654665 := by
  sorry

theorem row18800 :
    atTwenty 100 18799 89552946537760645024 ∧
    atTwenty 100 18800 89552946578697193316 ∧
    atTwenty 100 18801 89552946606251773468 := by
  sorry

theorem row18803 :
    atTwenty 100 18802 89552946620428347761 ∧
    atTwenty 100 18803 89552946621230877425 ∧
    atTwenty 100 18804 89552946608663322644 := by
  sorry

theorem row1880001 :
    atTwenty 1000 1880000 89553093604912019237 ∧
    atTwenty 1000 1880001 89553093605199455666 ∧
    atTwenty 1000 1880002 89553093605485553798 := by
  sorry

theorem row1880215 :
    atTwenty 1000 1880214 89553093635928668103 ∧
    atTwenty 1000 1880215 89553093635929799262 ∧
    atTwenty 1000 1880216 89553093635929592973 := by
  sorry

theorem gaussianDerivative {d : ℝ} (hd : Real.log 2 < d) :
    DifferentiableAt ℝ peakRatio d ∧
    (0 < deriv peakRatio d ↔ 0 < psi d) ∧
    (deriv peakRatio d = 0 ↔ psi d = 0) ∧
    (deriv peakRatio d < 0 ↔ psi d < 0) := by
  sorry

theorem gaussianBounds :
    peakRatio 1 < 880942/1000000 ∧ peakRatio 4 < 889315/1000000 ∧
    peakRatio (7/4) < 895407/1000000 ∧ peakRatio 2 < 895446/1000000 := by
  sorry

theorem trialBounds {n : ℕ} (hn : n ∈ Icc 101 399) (he : n ≠ 188) :
    sSup (slice 10 n) < 895382200659438/10^15 := by
  sorry

theorem curvatureBound {b d : ℝ} (hb : b ∈ Ioc (0:ℝ) (1/10000)) (hd : d ∈ Icc (7/4:ℝ) 2) :
    DifferentiableAt ℝ (logOptimum b) d ∧
    DifferentiableAt ℝ (deriv (logOptimum b)) d ∧
    deriv (deriv (logOptimum b)) d ≤ -(9526/1000000) := by
  sorry

theorem strictConcavity {b : ℝ} (hb : b ∈ Ioc (0:ℝ) (1/10000)) :
    StrictConcaveOn ℝ (Icc (7/4:ℝ) 2) (logOptimum b) := by
  sorry

theorem digits25_188 :
    atTwentyFive 10 187 8953810230683146258921268 ∧
    atTwentyFive 10 188 8953822758327290102570784 ∧
    atTwentyFive 10 189 8953822006594365466587581 := by
  sorry

theorem digits25_18800 :
    atTwentyFive 100 18799 8955294653776064502400130 ∧
    atTwentyFive 100 18800 8955294657869719331632850 ∧
    atTwentyFive 100 18801 8955294660625177346825935 := by
  sorry

theorem digits25_18803 :
    atTwentyFive 100 18802 8955294662042834776105668 ∧
    atTwentyFive 100 18803 8955294662123087742596304 ∧
    atTwentyFive 100 18804 8955294660866332264449311 := by
  sorry

theorem digits25_1880001 :
    atTwentyFive 1000 1880000 8955309360491201923767398 ∧
    atTwentyFive 1000 1880001 8955309360519945566639984 ∧
    atTwentyFive 1000 1880002 8955309360548555379803784 := by
  sorry

theorem digits25_1880215 :
    atTwentyFive 1000 1880214 8955309363592866810319366 ∧
    atTwentyFive 1000 1880215 8955309363592979926282439 ∧
    atTwentyFive 1000 1880216 8955309363592959297324643 := by
  sorry

end LobeTrianglesClaim
end
