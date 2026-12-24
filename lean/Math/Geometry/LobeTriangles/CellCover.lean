module

public import Math.Geometry.LobeTriangles.CurvatureChecks
public import Math.Geometry.LobeTriangles.LobeBounds

/-!
# From the exact tests to a cover of the closed interval

The witness in row i gives two dyadic bounds for the positive
root. The integer counter also checks that all 128 consecutive
cells occur and that the last right endpoint is two.
-/

@[expose] public section
noncomputable section
namespace Lobe.Fixed.Curvature
open Set Real Filter
open scoped Topology

variable {b d u x : ℝ}
variable {a c l r : ℝ}
open Lobe.Dual

def cap (a c l r : ℝ) :=
  (r/beta)^2*oddsBound a l*(1+oddsBound a l)-mixedBound a l^2/spatialBound a c l r -
    raw (c/beta) 4 false/raw a 0 false +
    (raw a 2 false/(beta*raw (c/beta) 0 false))^2

structure Checked (a c l r : ℝ) : Prop extends Cell a c l r where
  posMixed : 0 < mixedBound a l
  posSpatial : 0 < spatialBound a c l r
  bound : cap a c l r ≤ -(9526/1000000)

theorem values (a c l r : V) (h : checkBounds a c l r) :
    1 < (1+l.v+2*a.v*l.v*(1-l.v))*exp (-(c.v/beta)*l.v) ∧
    (1+r.v+2*c.v*r.v*(1-r.v)/beta)*exp (-a.v*r.v) < 1 ∧
    0 < mixedBound a.v l.v ∧ 0 < spatialBound a.v c.v l.v r.v ∧
    cap a.v c.v l.v r.v ≤ -(9526/1000000) := by
  simp only [checkBounds,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,he⟩ := h
  have hs := And.intro (sub_pos.mp (V.pos_spec ha)) (And.intro (V.lt_of hb)
    (And.intro (V.pos_spec hc) (And.intro (V.pos_spec hd) (V.le_of he))))
  simpa only [cap,mixedBound,spatialBound,oddsBound,beta,leftTest,rightTest,mixedV,spatialV,
    capV,oddsV,betaV,V.add_v,V.mul_v,V.div_v,V.sub_v,V.neg_v,V.exp_v,V.pow_v,
    V.one_v,V.v2,V.v4,V.nat_v 9999,V.nat_v 10000,V.nat_v 9526,V.nat_v 1000000,
    Nat.cast_ofNat,gaussian_v] using hs

def edge (i : ℕ) : ℝ := 7/4 + (i:ℝ)/512
def node (j : ℕ) : ℝ := (j:ℝ)/131072

theorem cell_valid {i j k : ℕ} (hi : i < 128) (h : checkCell i j k) :
    Checked (edge i) (edge (i+1)) (node j) (node k) := by
  simp only [checkCell,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hj,hjk,hk⟩,hs⟩ := h
  have he := values _ _ _ _ hs
  have e₁ (p : ℕ) : (edgeV p).v = edge p := by norm_num [edgeV,edge,V.nat_v 7,V.nat_v 512]
  have e₂ (p : ℕ) : (nodeV p).v = node p := by norm_num [nodeV,node,V.nat_v 131072]
  simp only [e₁,e₂] at he
  obtain ⟨ha,hb,hc,hd,ht⟩ := he
  refine ⟨⟨?_,?_,?_,?_,?_,?_,ha,hb⟩,hc,hd,ht⟩
  · unfold edge
    exact le_add_of_nonneg_right (by positivity)
  · simp only [edge,Nat.cast_add,Nat.cast_one]
    linarith
  · have ht : (i:ℝ)+1 ≤ 128 := by exact_mod_cast hi
    simp only [edge,Nat.cast_add,Nat.cast_one]
    linarith
  · unfold node
    positivity
  · unfold node
    gcongr
  · exact (div_lt_one (by norm_num : (0:ℝ)<131072)).mpr (by exact_mod_cast hk)

theorem covered_list {i : ℕ} {xs : List (ℕ × ℕ)} (hs : checkSeries i xs) :
    i + xs.length = 128 ∧
    ∀ d ∈ Icc (edge i) (edge 128), edge i < edge 128 → ∃ a c l r, Checked a c l r ∧ d ∈ Icc a c := by
  induction xs generalizing i with
  | nil =>
    simp only [checkSeries,decide_eq_true_eq] at hs
    subst i
    simp
  | cons p xs ih =>
    obtain ⟨j,k⟩ := p
    simp only [checkSeries,Bool.and_eq_true] at hs
    obtain ⟨hn,hc⟩ := ih hs.2
    refine ⟨by simp only [List.length_cons];omega,?_⟩
    intro d hd _
    rcases le_or_gt d (edge (i+1)) with he|he
    · exact ⟨_,_,_,_,cell_valid (by omega) hs.1,hd.1,he⟩
    exact hc d ⟨he.le,hd.2⟩ (he.trans_le hd.2)

theorem covered (hd : d ∈ Icc (7/4:ℝ) 2) :
    ∃ a c l r, Checked a c l r ∧ d ∈ Icc a c := by
  apply (covered_list all_tests).2
  · norm_num [edge] at hd ⊢
    exact hd
  norm_num [edge]

end Lobe.Fixed.Curvature
end
