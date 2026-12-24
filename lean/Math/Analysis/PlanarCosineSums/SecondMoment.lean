module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Analysis.PlanarCosineSums.Optimum
public import Math.Library.Analysis.RectMean

-- Reorganized for Lean 4.35.0. See NOTICE for sources and credits.

@[expose] public section

/-!
# Sharp spatial second moment of a nonnegative monochromatic plane wave

Local verification of the second-moment corollary in the draft accompanying
MO 209236. The box means are actual normalized integrals. No assumption of
a common period is used. The lower-envelope theorem is imported from the
original proof. This module and RectMean were prepared with OpenAI Codex (GPT-6).
-/
noncomputable section
namespace SquareWave
open Real Finset Filter HexWave OMA.S_mo_209236
open RectMean
open scoped Topology

variable {N : ℕ} (a θ φ : Fin N → ℝ)

lemma term_zero (i : Fin N) :
    Has (fun z => a i * ray (vec (θ i)) (φ i) z) 0 := by
  have he : vec (θ i) ≠ 0 := by
    intro eq
    have e := vec_unit (θ i)
    rw [eq] at e
    simp [dot] at e
  simpa only [mul_zero] using (plain he (φ i)).scale (a i)

theorem mean_wave : Has (wave a θ φ) 0 := by
  have h := RectMean.finite univ (fun i z => a i * ray (vec (θ i)) (φ i) z)
    (fun _ => 0) (fun i _ => term_zero a θ φ i)
  rw [sum_const_zero] at h
  exact h

def mixed (i j : Fin N) (z : Point) : ℝ :=
  (a i * ray (vec (θ i)) (φ i) z) * (a j * ray (vec (θ j)) (φ j) z)

lemma orthogonal (hi : Function.Injective θ) (ht : ∀ i, θ i ∈ Set.Ico 0 π) (i j : Fin N) :
    Has (mixed a θ φ i j) (if i = j then a i ^ 2/2 else 0) := by
  have inj := vec_inj hi ht
  have he : vec (θ i) = vec (θ j) ↔ i = j := inj.eq_iff
  have h := (RectMean.pair (vec_neg ht i j) (φ i) (φ j)
    (fun e => congrArg φ (he.mp e))).scale (a i * a j)
  rw [show a i * a j * (if vec (θ i) = vec (θ j) then (1:ℝ)/2 else 0) =
       (if i = j then a i ^ 2/2 else 0) by
        by_cases hij : i = j
        · subst j; simp; ring
        · simp [he,hij]] at h
  apply h.congr
  intro z
  unfold mixed
  ring

theorem mean_square (hi : Function.Injective θ) (ht : ∀ i, θ i ∈ Set.Ico 0 π)
    (ha : ∑ i, a i^2 = 1) : Has (fun z => wave a θ φ z ^ 2) (1/2) := by
  have one (i : Fin N) :
      Has (fun z => ∑ j, mixed a θ φ i j z) (a i^2/2) := by
    simpa only [sum_ite_eq,mem_univ,ite_true] using
      RectMean.finite univ (mixed a θ φ i) (fun j => if i=j then a i^2/2 else 0)
        (fun j _ => orthogonal a θ φ hi ht i j)
  have h := RectMean.finite univ (fun i z => ∑ j, mixed a θ φ i j z)
    (fun i => a i^2/2) (fun i _ => one i)
  rw [← sum_div,ha] at h
  apply h.congr
  intro z
  rw [sq,wave,sum_mul_sum]
  rfl

def shifted (b r : ℝ) (z : Point) := b+r*wave a θ φ z

theorem moments (hi : Function.Injective θ) (ht : ∀ i, θ i ∈ Set.Ico 0 π)
    (ha : ∑ i, a i^2 = 1) (b r : ℝ) :
    Has (shifted a θ φ b r) b ∧ Has (fun z => shifted a θ φ b r z ^ 2) (b^2+r^2/2) := by
  have m := mean_wave a θ φ
  constructor
  · have e := (cst b).add (m.scale r)
    rw [mul_zero,add_zero] at e
    exact e
  have h := ((cst (b^2)).add (m.scale (2*b*r))).add ((mean_square a θ φ hi ht ha).scale (r^2))
  rw [show b^2+2*b*r*0+r^2*(1/2) = b^2+r^2/2 by ring] at h
  apply h.congr
  intro z
  unfold shifted
  ring

lemma shift_lower (b r : ℝ) (hr : 0 ≤ r)
    (h : ∀ z, 0 ≤ shifted a θ φ b r z)
    (hb : bottom a θ φ ≤ -√3/2) : r*(√3/2) ≤ b := by
  by_cases hh : r = 0
  · simpa [shifted,hh] using h 0
  have hp := hr.lt_of_ne (Ne.symm hh)
  have hInf : -b/r ≤ bottom a θ φ := by
    apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨z,rfl⟩
    apply (div_le_iff₀ hp).mpr
    have hn := h z
    unfold shifted at hn
    linarith
  have hn := (div_le_iff₀ hp).mp (hInf.trans hb)
  linarith

lemma scalar_bound (b r : ℝ) (hr : 0 ≤ r) (hb : r*(√3/2) ≤ b) :
    b^2+r^2/2 ≤ (5/3)*b^2 := by
  have he := pow_le_pow_left₀ (by positivity : 0 ≤ r*(√3/2)) hb 2
  rw [mul_pow,div_pow,Real.sq_sqrt (by norm_num)] at he
  linarith

/-- Both limits are spatial averages over [-T,T]^2, divided by (2T)^2. -/
theorem sharp_bound (hi : Function.Injective θ) (ht : ∀ i, θ i ∈ Set.Ico 0 π)
    (ha : ∑ i, a i ^ 2 = 1) (b r : ℝ) (hr : 0 ≤ r) (h : ∀ z, 0 ≤ shifted a θ φ b r z) :
    Tendsto (mean (shifted a θ φ b r)) atTop (𝓝 b) ∧
    Tendsto (mean (fun z => shifted a θ φ b r z ^ 2)) atTop (𝓝 (b^2+r^2/2)) ∧
    b^2+r^2/2 ≤ (5/3)*b^2 := by
  obtain ⟨e1,e2⟩ := moments a θ φ hi ht ha b r
  exact ⟨e1.2,e2.2,scalar_bound b r hr
    (shift_lower a θ φ b r hr h (HexWave.bottom_bound a θ φ hi ht ha))⟩

/-- Conversely the sharp shifted inequality implies the lower-envelope estimate. -/
theorem recover (h :
    ∀ b : ℝ, (∀ z, 0 ≤ shifted a θ φ b 1 z) → b^2+1/2 ≤ (5/3)*b^2) :
    bottom a θ φ ≤ -√3/2 := by
  have bb := wave_bddBelow a θ φ
  have h0 : bottom a θ φ ≤ 0 := by
    by_contra! hp
    have hbad := h 0 (fun z => by
      have he : bottom a θ φ ≤ wave a θ φ z := csInf_le bb (Set.mem_range_self z)
      unfold shifted; linarith)
    norm_num at hbad
  have h1 := h (-bottom a θ φ) (fun z => by
    have he : bottom a θ φ ≤ wave a θ φ z := csInf_le bb (Set.mem_range_self z)
    unfold shifted; linarith)
  by_contra! hc
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),
    mul_pos (show 0 < bottom a θ φ+√3/2 by linarith)
      (show 0 < √3/2-bottom a θ φ by linarith [show 0 < √(3:ℝ) by positivity])]

open HexWave.Example

/-- An explicit nonconstant extremizer of positive spatial mean. -/
theorem equality :
    (∀ z, 0 ≤ √3/2+hex z) ∧
    Tendsto (mean (fun z => √3/2+hex z)) atTop (𝓝 (√3/2)) ∧
    Tendsto (mean (fun z => (√3/2+hex z)^2)) atTop (𝓝 ((5/3)*(√3/2)^2)) := by
  have h := moments (@weight (0+3)) angle (fun _ => 0)
    (angle_mono _).injective angles (norm_eq 0) (√3/2) 1
  have eq : shifted (@weight (0+3)) angle (fun _ => 0) (√3/2) 1 =
      fun z => √3/2+hex z := by
    funext z
    simp only [shifted,wave_eq,one_mul]
  rw [eq,show (√(3:ℝ)/2)^2+1^2/2=(5/3)*(√3/2)^2 by
      rw [div_pow,Real.sq_sqrt (by norm_num)];norm_num] at h
  exact ⟨fun z => by linarith [hex_low z],h.1.2,h.2.2⟩

end SquareWave
end
