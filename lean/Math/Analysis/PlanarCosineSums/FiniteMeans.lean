module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Analysis.PlanarCosineSums.Directions

-- Reorganized for Lean 4.35.0. See NOTICE for sources and credits.

@[expose] public section

-- 2. Positive averages that annihilate a prescribed finite list of characters.
noncomputable section
namespace HexWave
open Real Set Filter Finset
open scoped Topology

structure Mean (H : AddSubgroup Plane) where
  L : (Plane → ℂ) →ₗ[ℂ] ℂ
  one : L (fun _ => 1) = 1
  pos : ∀ f, (∀ z ∈ H, 0 < (f z).re) → 0 < (L f).re
  cong : ∀ f g, (∀ z ∈ H, f z = g z) → L f = L g

def Bad (H : AddSubgroup Plane) (u : Plane) : Prop :=
  ∃ z ∈ H, Real.cos (dot u z) ≠ 1

def ExactOn {H : AddSubgroup Plane} (m : Mean H) (s : Finset Plane) : Prop :=
  ∀ u ∈ s, Bad H u → m.L (ch u) = 0

lemma Mean.cst {H : AddSubgroup Plane} (m : Mean H) (c : ℂ) :
    m.L (fun _ => c) = c := by
  have h := m.L.map_smul c (fun _ => (1:ℂ))
  rw [m.one,smul_eq_mul,mul_one] at h
  simpa only [Pi.smul_def, smul_eq_mul,mul_one] using h

lemma Mean.scale {H : AddSubgroup Plane} (m : Mean H) (c : ℂ) (f : Plane → ℂ) :
    m.L (fun z => c*f z) = c*m.L f := m.L.map_smul c f

lemma Mean.sum {H : AddSubgroup Plane} (m : Mean H) {I : Type} (s : Finset I)
    (f : I → Plane → ℂ) :
    m.L (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, m.L (f i) := by
  rw [← map_sum]
  congr 1
  funext z
  simp only [Finset.sum_apply]

lemma Mean.nn {H : AddSubgroup Plane} (m : Mean H) (f : Plane → ℂ)
    (h : ∀ z ∈ H, 0 ≤ (f z).re) : 0 ≤ (m.L f).re := by
  by_contra! ht
  let c : ℂ := ↑(-(m.L f).re)
  have h' := m.pos (f + fun _ => c) (by
    intro z hz
    simpa [c] using add_pos_of_nonneg_of_pos (h z hz) (neg_pos.mpr ht))
  rw [map_add,m.cst] at h'
  simp [c] at h'

lemma nonpos_char {H : AddSubgroup Plane} {u : Plane} (h : Bad H u) :
    ∃ z ∈ H, Real.cos (dot u z) ≤ 0 := by
  obtain ⟨z,hz,hn⟩ := h
  have d : 0 < 1 - Real.cos (dot u z) := sub_pos.mpr (lt_of_le_of_ne (cos_le_one _) hn)
  by_contra! hp
  have step (n : ℕ) : ∃ w ∈ H, (n+1:ℝ)*(1-Real.cos (dot u z)) ≤ 1-Real.cos (dot u w) := by
    induction n with
    | zero => exact ⟨z,hz,by simp⟩
    | succ n ih =>
      obtain ⟨w,hw,hw'⟩ := ih
      refine ⟨w+w,H.add_mem hw hw,?_⟩
      rw [dot_add,← two_mul,cos_two_mul,Nat.cast_succ]
      have hn' := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) d.le
      have he := mul_nonneg (hp w hw).le (sub_nonneg.mpr (cos_le_one (dot u w)))
      linarith only [hw',hn',he]
  obtain ⟨k,hk⟩ := exists_nat_gt (1/(1-Real.cos (dot u z)))
  obtain ⟨w,hw,h1⟩ := step k
  have h2 := (div_lt_iff₀ d).mp hk
  linarith only [h1,h2,d,hp w hw]

def shiftedMean {H : AddSubgroup Plane} (m : Mean H) (s : Plane) :
    (Plane → ℂ) →ₗ[ℂ] ℂ where
  toFun f := m.L (fun z => f (z+s))
  map_add' f g := m.L.map_add (fun z => f (z+s)) (fun z => g (z+s))
  map_smul' k f := m.L.map_smul k (fun z => f (z+s))

lemma shiftedMean_ch {H : AddSubgroup Plane} (m : Mean H) (s u : Plane) :
    shiftedMean m s (ch u) = ch u s * m.L (ch u) := by
  change m.L (fun z => ch u (z+s)) = _
  simp_rw [ch_add, mul_comm _ (ch u s)]
  exact m.scale _ _

def filterMean {H : AddSubgroup Plane} (m : Mean H) (s : Plane) (hs : s ∈ H)
    (r : ℝ) (hr : 0 ≤ r) : Mean H where
  L := ((↑(2+r):ℂ)⁻¹) • (shiftedMean m s + shiftedMean m (-s) + (r:ℂ) • m.L)
  one := by
    simp only [LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul]
    change (↑(2+r):ℂ)⁻¹ * (m.L (fun _ => 1) + m.L (fun _ => 1) + ↑r*m.L (fun _ => 1)) = 1
    rw [m.one,mul_one,one_add_one_eq_two]
    have he : (2:ℂ) + ↑r = ↑(2+r:ℝ) := by push_cast; rfl
    rw [he]
    exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (show 2+r ≠ 0 by linarith))
  pos f h := by
    have a := m.pos (fun z => f (z+s)) (fun z hz => h _ (H.add_mem hz hs))
    have b := m.pos (fun z => f (z+ -s)) (fun z hz => h _ (H.add_mem hz (H.neg_mem hs)))
    have c := m.pos f h
    simp only [LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul, ← Complex.ofReal_inv,
      Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,Complex.add_re,zero_mul,sub_zero]
    exact mul_pos (by positivity : 0 < (2+r)⁻¹) (add_pos_of_pos_of_nonneg (add_pos a b) (mul_nonneg hr c.le))
  cong f g h := by
    have h1 (v : Plane) (hv : v ∈ H) : shiftedMean m v f = shiftedMean m v g :=
      m.cong (fun z => f (z+v)) (fun z => g (z+v)) (fun z hz => h _ (H.add_mem hz hv))
    simp only [LinearMap.smul_apply, LinearMap.add_apply,h1 s hs,h1 (-s) (H.neg_mem hs),
      m.cong f g h]

lemma mean_exists (H : AddSubgroup Plane) (s : Finset Plane) :
    ∃ m : Mean H, ExactOn m s := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    let m : Mean H := {
      L := LinearMap.proj 0
      one := rfl
      pos := fun f h => h _ H.zero_mem
      cong := fun f g e => e _ H.zero_mem
    }
    exact ⟨m, by simp [ExactOn]⟩
  | @insert u s _ ih =>
    obtain ⟨m,h⟩ := ih
    by_cases hu : Bad H u
    · obtain ⟨v,hv,hc⟩ := nonpos_char hu
      refine ⟨filterMean m v hv (-2*cos (dot u v)) (by linarith), ?_⟩
      intro w hw hb
      simp only [filterMean, LinearMap.smul_apply,LinearMap.add_apply,smul_eq_mul,shiftedMean_ch]
      rcases mem_insert.mp hw with rfl|hw
      · rw [← add_mul,ch_neg_add]
        push_cast
        ring
      · rw [h _ hw hb]
        ring
    refine ⟨m,?_⟩
    intro w hw hb
    rcases mem_insert.mp hw with rfl|hw
    · exact (hu hb).elim
    exact h _ hw hb

end HexWave
end
