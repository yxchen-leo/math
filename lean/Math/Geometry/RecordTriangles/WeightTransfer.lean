module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.WeightGrowth

/-!
# Comparison under replacement

The two factors being exchanged can have common prime factors with the
fixed part. The equality only needs the inserted factor to be nonsplit
and coprime to the additional multiplier v.
-/

@[expose] public section
namespace LatticeTriangles.Weight
open Finset
open ArithmeticFunction
open scoped ArithmeticFunction.sigma

set_option autoImplicit false

open LatticeDivisors

variable {A : ℕ → ℝ} {b x n s u k v : ℕ}

theorem reciprocal_step (hx : 0 < x) (hs : 0 < s) :
    reciprocal (s*x) / reciprocal x = (mass (s*x) / mass x) / s := by
  have := mass_pos hx
  rw [reciprocal,reciprocal,Nat.cast_mul]
  field_simp

theorem step_ratio (ha : AreaBounds A) (hx : 0 < x) (hv : 0 < v) (hs : 0 < s) :
    W A (s*(x*v)) / W A (x*v) ≤ (mass (s*x) / mass x) / s ∧
    (splitPart s = 1 → s.Coprime v →
      W A (s*(x*v)) / W A (x*v) = (mass (s*x) / mass x) / s) := by
  have hxv := mul_pos hx hv
  have h := (growth ha hxv (mul_pos hs hxv) (dvd_mul_left _ _)).2
  rw [Nat.mul_div_cancel _ hxv,reciprocal_step hxv hs] at h
  have r := ratio_mul hx hv hs
  constructor
  · exact h.1.trans (div_le_div_of_nonneg_right r.1 (by positivity))
  · intro h₁ h₂
    rw [h.2 h₁,r.2 h₂]

theorem exchange (ha : AreaBounds A) (hx : 0 < x) (hv : 0 < v)
    (hs : 0 < s) (hu : 0 < u) (hk : 0 < k) (hd : u ∣ k)
    (he : splitPart u = 1) (hc : u.Coprime v) :
    W A (s*(x*v)) * mass (u*x) * s ≤ W A (k*(x*v)) * mass (s*x) * u := by
  have hw := W_pos ha (mul_pos hx hv)
  have hm := mass_pos hx
  have hl := (step_ratio ha hx hv hs).1
  have hr := (step_ratio ha hx hv hu).2 he hc
  have hk' := (growth ha (mul_pos hu (mul_pos hx hv)) (mul_pos hk (mul_pos hx hv))
    (mul_dvd_mul hd (dvd_refl (x*v)))).1
  rw [one_le_div (W_pos ha (mul_pos hu (mul_pos hx hv)))] at hk'
  have hp : 0 < (mass (u*x) / mass x) / u := by
    have := mass_pos (mul_pos hu hx)
    positivity
  have hq : 0 < (mass (s*x) / mass x) / s := by
    have := mass_pos (mul_pos hs hx)
    positivity
  have h : W A (s*(x*v)) / W A (x*v) * ((mass (u*x) / mass x) / u) ≤
      W A (k*(x*v)) / W A (x*v) * ((mass (s*x) / mass x) / s) := by
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_right hl hp.le
      _ = W A (u*(x*v)) / W A (x*v) * ((mass (s*x) / mass x) / s) := by rw [hr,mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hk' hw.le) hq.le
  field_simp at h
  linarith only [h]

theorem nonsplit_choices (hu : u ∈ ([2,3,4,6,8,16] : List ℕ)) : 0 < u ∧ splitPart u = 1 := by
  have h (e : ℕ) : splitPart (2^e) = 1 := by
    simp [(at_power Nat.prime_two e).1]
  have h₂ : splitPart 2 = 1 := by simpa using h 1
  have h₃ : splitPart 3 = 1 := by norm_num [(at_prime Nat.prime_three).1]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide,h₂⟩
  · exact ⟨by decide,h₃⟩
  · exact ⟨by decide,h 2⟩
  · exact ⟨by decide,by
      change splitPart (2*3) = 1
      rw [split_mul (by decide) (by decide),h₂,h₃,mul_one]⟩
  · exact ⟨by decide,h 3⟩
  · exact ⟨by decide,h 4⟩

noncomputable def mainWeight (A : ℕ → ℝ) (z : ℝ) (n : ℕ) : ℝ := W A (2*n) / z

theorem S_eq (x : ℕ) : (S x : ℝ) = mass (2*x) := by rw [S,mass_sum,Nat.cast_sum]

/-- The entire replacement inequality of the third reduction input. -/
theorem replacement (ha : AreaBounds A) {z : ℝ} (hz : 0 < z)
    (hb : 0 < b) (hs : 0 < s) (hv : 0 < v) (hk : 0 < k)
    (hu : u ∈ ([2,3,4,6,8,16] : List ℕ)) (hd : u ∣ k) (hc : u.Coprime (b*s*v)) :
    mainWeight A z (b*s*v) * S (b*u) * s ≤ mainWeight A z (b*k*v) * S (b*s) * u := by
  obtain ⟨hu',he⟩ := nonsplit_choices hu
  have h := exchange ha (show 0 < 2*b by omega) hv hs hu' hk hd he hc.coprime_mul_left_right
  rw [mainWeight,mainWeight,S_eq,S_eq,show 2*(b*s*v) = s*(2*b*v) by ring,
    show 2*(b*k*v) = k*(2*b*v) by ring,show 2*(b*u) = u*(2*b) by ring,
    show 2*(b*s) = s*(2*b) by ring]
  field_simp
  linarith only [h]

end LatticeTriangles.Weight
