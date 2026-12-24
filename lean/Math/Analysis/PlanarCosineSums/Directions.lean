module

public import Mathlib

-- Reorganized for Lean 4.35.0. See NOTICE for sources and credits.

@[expose] public section

/-!
# The hexagonal unit-frequency cosine sum

Source: https://mathoverflow.net/questions/209236
Credit: @strickvl

The weakest well-defined interpretation of the minimum for an almost
periodic sum is its infimum. The proposed maximizer itself attains it.
Signed weights and phases in [0,π) give all possible phase choices.
-/

namespace OMA.S_mo_209236

noncomputable def wave {N : ℕ} (a θ φ : Fin N → ℝ) (x : ℝ × ℝ) : ℝ :=
  ∑ i, a i * Real.cos (Real.cos (θ i)*x.1 + Real.sin (θ i)*x.2 + φ i)

noncomputable def bottom {N : ℕ} (a θ φ : Fin N → ℝ) : ℝ :=
  sInf (Set.range (wave a θ φ))

noncomputable def hex (x : ℝ × ℝ) : ℝ :=
  (Real.cos x.1 + Real.cos (x.1/2+Real.sqrt 3*x.2/2) +
    Real.cos (-x.1/2+Real.sqrt 3*x.2/2))/Real.sqrt 3

end OMA.S_mo_209236

/-
MathOverflow 209236, asked by Daniel Soudry. Proof by yxchen-leo with OpenAI Codex.
See the mathematical argument in Left to Solve notes 2592487, 2592529 and 2592559.
Thanks to strickvl for the statement, the through-five result and the lattice observation,
to brennanmceachran for the moment strategy in note 2499054 and to SirMacke for earlier cases.
The finite averaging here also relates to the independent work of alan008 on the first step.

Normalize by multiplying by 2/sqrt(3). Pointwise strict inequality above -1
forces a large cubic and fourth moment contribution. The contribution of every
six-direction orbit is small relative to its mass. Both estimates are uniform in the
number of frequencies. All numerical comparisons below use exact rational arithmetic.
-/


-- 1. Unit vectors, rotations and uniqueness of a chord from its nonzero midpoint.
noncomputable section
namespace HexWave
open Real Set Filter Finset
open scoped Topology

abbrev Plane := ℝ × ℝ

def dot (u v : Plane) : ℝ := u.1 * v.1 + u.2 * v.2

def rot (u : Plane) : Plane :=
  ((-u.1 - √3*u.2)/2, (√3*u.1-u.2)/2)

def perp (u : Plane) : Plane := (-u.2,u.1)

def ch (u z : Plane) : ℂ := Complex.exp (↑(dot u z) * Complex.I)

def orbit (u : Plane) : Finset Plane :=
  {u,rot u,rot (rot u),-u,-rot u,-rot (rot u)}

lemma rt_sq : (√3)^2 = 3 := Real.sq_sqrt (by norm_num)
lemma rt_lo : 173205/100000 < √3 := by nlinarith [rt_sq, sqrt_nonneg 3]
lemma rt_hi : √3 < 173206/100000 := by nlinarith [rt_sq]

lemma dot_sym (u v : Plane) : dot u v = dot v u := by unfold dot; ring
lemma dot_add (u v w : Plane) : dot u (v+w) = dot u v + dot u w := by
  simp only [dot,Prod.fst_add,Prod.snd_add]
  ring
lemma add_dot (u v w : Plane) : dot (u+v) w = dot u w + dot v w := by
  rw [dot_sym, dot_add,dot_sym w u,dot_sym w v]
lemma dot_smul (u v : Plane) (r : ℝ) : dot u (r • v) = r*dot u v := by
  simp [dot]; ring
lemma smul_dot (u v : Plane) (r : ℝ) : dot (r • u) v = r*dot u v := by
  rw [dot_sym,dot_smul,dot_sym v u]
@[simp] lemma dot_neg (u v : Plane) : dot u (-v) = -dot u v := by simp [dot]; ring
@[simp] lemma neg_dot (u v : Plane) : dot (-u) v = -dot u v := by simp [dot]; ring
@[simp] lemma dot_zero (u : Plane) : dot u 0 = 0 := by simp [dot]
@[simp] lemma zero_dot (u : Plane) : dot 0 u = 0 := by simp [dot]
lemma dot_nn (u : Plane) : 0 ≤ dot u u := by unfold dot; nlinarith
lemma dot_eq (u : Plane) (h : dot u u = 0) : u = 0 := by
  unfold dot at h
  ext <;> simp <;> nlinarith
lemma dot_unit {u : Plane} (hu : dot u u = 1) : u ≠ 0 := by
  rintro rfl
  simp at hu

@[simp] lemma rot_neg (u : Plane) : rot (-u) = -rot u := by
  ext <;> simp [rot] <;> ring

@[simp] lemma rot_dot (u v : Plane) : dot (rot u) (rot v) = dot u v := by
  simp only [dot,rot]
  linear_combination ((u.1*v.1+u.2*v.2)/4)*rt_sq

lemma dot_rot (u : Plane) : dot u (rot u) = -dot u u / 2 := by
  simp only [dot,rot]; ring
lemma rot2 (u : Plane) : rot (rot u) = -u - rot u := by
  ext <;> simp [rot]
  · linear_combination -(u.1/4)*rt_sq
  · linear_combination -(u.2/4)*rt_sq

@[simp] lemma rot3 (u : Plane) : rot (rot (rot u)) = u := by
  rw [rot2 (rot u),rot2 u]
  abel

lemma rot_total (u : Plane) : u + rot u + rot (rot u) = 0 := by
  rw [rot2]
  abel

lemma dot_rot2 (u : Plane) : dot u (rot (rot u)) = -dot u u / 2 := by
  rw [← rot_dot,rot3,dot_sym,dot_rot]

lemma rot_inj : Function.Injective rot := by
  intro a b h
  simpa using congrArg (fun w => rot (rot w)) h

lemma dot_lagrange (a b : Plane) :
    dot a b ^ 2 + dot a (perp b) ^ 2 = dot a a * dot b b := by
  simp only [dot,perp]
  ring

lemma dot_sq_le (a b : Plane) : dot a b ^ 2 ≤ dot a a * dot b b :=
  (le_add_of_nonneg_right (sq_nonneg _)).trans_eq (dot_lagrange a b)

lemma dot_bridge (a b c : Plane) :
    dot a b * dot a c + dot a (perp b) * dot a (perp c) = dot a a * dot b c := by
  simp only [dot,perp]; ring

lemma perp_sq (a b : Plane) :
    dot a (perp b) ^ 2 = dot a a * dot b b - dot a b ^ 2 :=
  by linarith only [dot_lagrange a b]

lemma unit_antipodal {u v : Plane} (hu : dot u u = 1) (hv : dot v v = 1)
    (h : dot u v = -1) : u = -v := by
  exact eq_neg_of_add_eq_zero_left (dot_eq _ (by
    rw [add_dot,dot_add,dot_add,dot_sym v u,hu,hv,h]; norm_num))

lemma chord {a b c d : Plane} (ha : dot a a = 1) (hb : dot b b = 1)
    (hc : dot c c = 1) (hd : dot d d = 1)
    (hne : a+b ≠ 0) (h : a+b=c+d) : a = c ∨ a = d := by
  let w := a+b
  have hw : dot w w ≠ 0 := fun e => hne (dot_eq _ e)
  have ha' : 2*dot w a = dot w w := by
    unfold w
    rw [dot_add,add_dot,add_dot,ha,hb,dot_sym b a]
    ring
  have hc' : 2*dot w c = dot w w := by
    unfold w
    rw [h,dot_add,add_dot,add_dot,hc,hd,dot_sym d c]
    ring
  have hd' : 2*dot w d = dot w w := by
    unfold w
    rw [h,dot_add,add_dot,add_dot,hc,hd,dot_sym d c]
    ring
  have hper : dot w (perp c) + dot w (perp d) = 0 := by
    unfold w
    rw [h]; simp only [dot,perp,Prod.fst_add,Prod.snd_add]; ring
  have inj : ∀ z : Plane, dot z z = 1 → 2*dot w z = dot w w →
      dot w (perp a) = dot w (perp z) → a=z := by
    intro z hz hz' he
    have e := dot_bridge w a z
    have e' : dot w a = dot w z := by linarith
    rw [he,e'] at e
    have h1 : dot a z = 1 := by
      apply mul_left_cancel₀ hw
      linarith only [e,dot_lagrange w z,congrArg (fun r : ℝ => dot w w * r) hz]
    apply sub_eq_zero.mp
    apply dot_eq
    rw [sub_eq_add_neg,add_dot,dot_add,dot_add,dot_neg,neg_dot,neg_dot,dot_neg,
      dot_sym z a,ha,hz,h1]; norm_num
  have e1 : dot w a = dot w c := by linarith
  have es : dot w (perp a)^2 = dot w (perp c)^2 := by
    rw [perp_sq,perp_sq,ha,hc,e1]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp es with e|e
  · exact Or.inl (inj _ hc hc' e)
  · exact Or.inr (inj _ hd hd' (by linarith))

@[simp] lemma ch_zero (v : Plane) : ch v 0 = 1 := by simp [ch]
@[simp] lemma zero_ch (v : Plane) : ch 0 v = 1 := by simp [ch]
lemma ch_add (u x y : Plane) : ch u (x+y) = ch u x * ch u y := by
  simp [ch,dot_add,add_mul,Complex.exp_add]
lemma add_ch (u v x : Plane) : ch (u+v) x = ch u x * ch v x := by
  simp [ch,add_dot,add_mul,Complex.exp_add]
lemma ch_re (u v : Plane) : (ch u v).re = Real.cos (dot u v) := by
  simp [ch,Complex.exp_ofReal_mul_I_re]
lemma ch_im (u v : Plane) : (ch u v).im = Real.sin (dot u v) := by
  simp [ch,Complex.exp_ofReal_mul_I_im]
lemma neg_ch (u v : Plane) : ch (-u) v = star (ch u v) := by
  apply Complex.ext <;> simp [ch_re,ch_im]
lemma ch_neg (u v : Plane) : ch u (-v) = star (ch u v) := by
  apply Complex.ext <;> simp [ch_re,ch_im]
lemma ch_norm (u v : Plane) : ‖ch u v‖ = 1 := by
  simp [ch]
lemma ch_neg_add (u v : Plane) : ch u v + ch u (-v) = ↑(2*Real.cos (dot u v)) := by
  apply Complex.ext <;> simp only [Complex.add_re,Complex.add_im,ch_re,ch_im,dot_neg,Real.cos_neg,Real.sin_neg,Complex.ofReal_re,Complex.ofReal_im] <;> ring

end HexWave
end
