module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Analysis.DyadicSeries.DySegment

/-!
# Certified finite computation of the first correction

The bounds on B supply a unit interval at the starting point.
The fixed-point arithmetic of ProfileDigits encloses all subsequent
updates, including the Taylor remainder in the starting exponential.
-/

@[expose] public section
noncomputable section
open Real Filter Finset Topology MeasureTheory
namespace MO94143.Dyadic.Correction

variable {x y : ℝ} {s k : ℕ}

open Bounds

structure State where
  y : V
  e : V
  b : V
  z : V

def advance (s : State) : State :=
  ⟨s.y+s.y,s.e*s.e,1+(1-s.e)*s.b,
    (1-s.e)*s.z + (s.y*s.y*s.e)*(1/2:V)*s.b⟩

def run (u t : V) : ℕ → State
  | 0 => ⟨u,(-u).smallExp,1+u*t,0⟩
  | i+1 => advance (run u t i)

theorem run_valid (u t : V) (hu : 0 < u.v) (hb : B u.v = 1+u.v*t.v) (i : ℕ) :
    let s := run u t i
    s.y.v = grow u.v i ∧ s.e.v = exp (-grow u.v i) ∧
    s.b.v = B (grow u.v i) ∧ s.z.v = segment u.v i := by
  induction i with
  | zero =>
    simp only [run,grow,pow_zero,one_mul,segment,V.zero_v,V.smallExp_v,V.neg_v,
      V.mul_v,V.add_v,V.one_v,hb,and_self]
  | succ i ih =>
    obtain ⟨hy,he,hβ,hz⟩ := ih
    rw [run]
    simp only [advance,V.add_v,V.mul_v,V.sub_v,V.div_v,V.one_v,hy,he,hβ,hz,
      grow_succ,segment,doubling (grow_pos hu i).le]
    refine ⟨by ring,?_,?_,?_⟩
    · rw [← Real.exp_add]
      congr 1
      ring
    · trivial
    · unfold moment
      rw [show (2:V).v = 2 by change ((2:ℕ):ℝ) = 2;norm_num]
      ring

theorem run_same (u : V) {t v : V} (h : Same t v) (i : ℕ) :
    let s := run u t i
    let a := run u v i
    Same s.y a.y ∧ Same s.e a.e ∧ Same s.b a.b ∧ Same s.z a.z := by
  induction i with
  | zero => exact ⟨.refl _,.refl _,(Same.refl _).add ((Same.refl _).mul h),.refl _⟩
  | succ i ih =>
    obtain ⟨hy,he,hb,hz⟩ := ih
    have hf := (Same.refl (1:V)).sub he
    exact ⟨hy.add hy,he.mul he,(Same.refl _).add (hf.mul hb),
      (hf.mul hz).add ((((hy.mul hy).mul he).mul (.refl _)).mul hb)⟩

def box (u l h : V) (i : ℕ) : Bool :=
  let z := (run u unknown i).z
  l.lt z && z.lt h

theorem box_valid {u l h : V} {i : ℕ} (hu : 0 < u.v) (ok : box u l h i) :
    l.v < segment u.v i ∧ segment u.v i < h.v := by
  obtain ⟨hp,hq⟩ := B_bounds hu.le
  have ht : |B u.v-1| ≤ u.v := abs_le.mpr ⟨by linarith,by linarith⟩
  obtain ⟨t,h₁,h₂⟩ := normalized_error ht
  let v := V.ball t h₁
  have hs : Same v unknown := ball_same _ _
  have hb : B u.v = 1+u.v*v.v := by rw [show v.v = t from rfl];linarith
  have he := (run_valid u v hu hb i).2.2.2
  have hz := (run_same u hs i).2.2.2
  rw [box, Bool.and_eq_true] at ok
  rw [← he]
  exact ⟨V.lt_of (((Same.refl l).lt hz).trans ok.1),V.lt_of ((hz.lt (.refl h)).trans ok.2)⟩

end MO94143.Dyadic.Correction
