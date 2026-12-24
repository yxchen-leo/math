module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Analysis.DyadicSeries.DyJet

/-!
# Checking one Hermite interval

The test returns a Boolean. Its proof below translates every true
result into a strict enclosure on the full closed interval.
-/

@[expose] public section
noncomputable section
open Real Filter Finset Topology MeasureTheory
namespace MO94143.Dyadic.Correction

variable {x y : ℝ} {s k : ℕ}

open Bounds

def endpoint (a : V) :=
  let s := jetRun a 19
  (s.total-6-a.logCenter/V.ln2, s.slope - 1/(a*V.ln2))

theorem endpoint_values {a : V} (ha : 1 ≤ a.v) :
    (endpoint a).1.v = H a.v ∧ (endpoint a).2.v = deriv H a.v := by
  obtain ⟨_,_,ht,hs⟩ := jet_run a (i:=19) le_rfl
  simp only [endpoint,V.sub_v,V.div_v,V.one_v,V.mul_v,V.ln2_v,V.logCenter_v ha,ht,hs,
    H_deriv (zero_lt_one.trans_le ha),and_true]
  rw [show (6:V).v = 6 by change (↑(6:ℕ):ℝ) = 6;norm_num]
  rfl

def widthError (a b : V) := 55*(b-a)^4+pad

theorem width_error (a b : V) : (widthError a b).v = margin a.v b.v := by
  rw [widthError,V.add_v,V.mul_v,V.pow_v,V.sub_v,pad_eq,V.nat_v,margin]
  push_cast
  rfl

def withinBox (l h z : V) : Bool := l.below z && z.below h

theorem within_box {l h z : V} (ok : withinBox l h z) :
    z.v ∈ Set.Icc l.v h.v := by
  rw [withinBox,Bool.and_eq_true] at ok
  exact ⟨V.le_of ok.1,V.le_of ok.2⟩

def coefficientTest (l u a b : V) : Bool :=
  let r := widthError a b
  let ok := withinBox (l+r) (u-r)
  let s := endpoint a
  let t := endpoint b
  ok s.1 && ok (s.1+(b-a)*s.2/3) && ok (t.1-(b-a)*t.2/3) && ok t.1

theorem coefficient_test {a b l u : V}
    (ha : 1 ≤ a.v) (hb : b.v ≤ 2) (hab : a.v < b.v)
    (ok : coefficientTest l u a b) (hx : x ∈ Set.Icc a.v b.v) :
    l.v < F x ∧ F x < u.v := by
  simp only [coefficientTest,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨p,q⟩,r⟩,s⟩ := ok
  have h₀ := within_box p
  have h₁ := within_box q
  have h₂ := within_box r
  have h₃ := within_box s
  obtain ⟨hs,hd⟩ := endpoint_values ha
  obtain ⟨ht,he⟩ := endpoint_values (ha.trans hab.le)
  have h3 : (3:V).v = 3 := by change (↑(3:ℕ):ℝ) = 3;norm_num
  simp only [hs,ht,hd,he,V.add_v,V.sub_v,V.mul_v,V.div_v,h3,width_error] at h₀ h₁ h₂ h₃
  simpa only [add_sub_cancel_right,sub_add_cancel] using
    interpolation_test ha hb hab h₀ h₁ h₂ h₃ hx

def leftEnd := dec 62949466975834344088
def rightEnd := dec 62951249321033706247

end MO94143.Dyadic.Correction
