module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.RangeSpec
public import Math.Geometry.RecordTriangles.AssembleRecords

@[expose] public section
namespace OMA.R_oeis_a372916_R1_H2_R1

lemma scale_gain (b s v u k A B x y : ℝ)
    (hs : 0 ≤ s) (hu : 0 < u) (hB : 0 < B) (hx : 0 ≤ x)
    (hcost : 53*s*u*B ≤ 50*k^2*A) (hcomp : x*A*s ≤ y*B*u) :
    53*(b*s*v)^2*x ≤ 50*(b*k*v)^2*y := by
  have key : 53*s^2*x ≤ 50*k^2*y := by
    apply le_of_mul_le_mul_right _ (mul_pos hB hu)
    calc
      53*s^2*x*(B*u) = (53*s*u*B)*(x*s) := by ring
      _ ≤ (50*k^2*A)*(x*s) := mul_le_mul_of_nonneg_right hcost (mul_nonneg hx hs)
      _ = (x*A*s)*(50*k^2) := by ring
      _ ≤ (y*B*u)*(50*k^2) := mul_le_mul_of_nonneg_right hcomp (by positivity)
      _ = 50*k^2*y*(B*u) := by ring
  calc
    53*(b*s*v)^2*x = 53*s^2*x*(b*v)^2 := by ring
    _ ≤ 50*k^2*y*(b*v)^2 := mul_le_mul_of_nonneg_right key (sq_nonneg (b*v))
    _ = 50*(b*k*v)^2*y := by ring

lemma compare_counts (n m x y t r : ℝ)
    (hn : 0 < n) (hm : m ≤ n) (hn' : 5000000 ≤ n)
    (hx : 9/10 ≤ x)
    (h₁ : |2*t - n^2*x| ≤ (max 5000000 n)^2/40)
    (h₂ : |2*r - m^2*y| ≤ (max 5000000 m)^2/40)
    (hgain : 53*n^2*x ≤ 50*m^2*y) : t < r := by
  have hsq : (max 5000000 m)^2 ≤ n^2 := by
    have hmax := max_le hn' hm
    have hnon : (0 : ℝ) ≤ max 5000000 m := by
      exact le_trans (by norm_num : (0 : ℝ) ≤ 5000000) (le_max_left _ _)
    nlinarith
  rw [max_eq_right hn'] at h₁
  nlinarith only [(abs_le.mp h₁).2, (abs_le.mp h₂).1, hgain, hsq,
    mul_le_mul_of_nonneg_left hx (sq_nonneg n), sq_pos_of_pos hn]

open A372916Box (rayCount)
open LatticeDivisors (S)

theorem finite_strict (h₁ : H1) (h₂ : H2)
    (n : ℕ) (hn : 106 ≤ n) (h : n ≤ 5000000) (hd : ¬ 6 ∣ n) : Earlier n := by
  obtain ⟨m,hm,hmn,hm6,hc,hU⟩ := h₂ n hn h hd
  have hT := (h₁ n (by omega)).1
  have hM := (h₁ m hm).2 hc
  exact ⟨m, Nat.lt_of_lt_of_le (Nat.succ_pos 2) hm, hmn, hm6, by omega⟩

theorem asymptotic_strict (h₃ : H3) (h₄ : H4)
    (n : ℕ) (h : 5000000 ≤ n) (hd : ¬ 6 ∣ n) : Earlier n := by
  obtain ⟨w,he,hcomp⟩ := h₃
  obtain ⟨b,s,v,u,k,hbs,hb,hs,hv,hk,hks,hu,huk,hun,hdiv,hS,hcost⟩ := h₄ n h hd
  have hu0 : 0 < u := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    omega
  have hm : 3 ≤ b*k*v := by
    have hp : 0 < b*k*v := by positivity
    omega
  have hmn : b*k*v < n := by
    rw [hbs]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hks hb) hv
  obtain ⟨hw,hnerr⟩ := he n (by omega)
  have hmerr := (he _ hm).2
  rw [hbs] at hun
  have comp := hcomp b s v u k hb hs hv hk hu huk hun
  have gain : 53*(n:ℝ)^2 * w n ≤ 50*((b*k*v:ℕ):ℝ)^2 * w (b*k*v) := by
    rw [hbs] at hw ⊢
    push_cast
    refine scale_gain b s v u k (S (b*u)) (S (b*s)) _ _ (by positivity)
      (by exact_mod_cast hu0) (by exact_mod_cast hS) (by linarith) ?_ comp
    exact_mod_cast hcost
  have ht : (rayCount n : ℝ) < ↑(rayCount (b*k*v)) :=
    compare_counts n (b*k*v : ℕ) _ _ (rayCount n) (rayCount (b*k*v)) (by positivity)
      (by exact_mod_cast hmn.le) (by exact_mod_cast h) hw hnerr hmerr gain
  have ht' : rayCount n < rayCount (b*k*v) := by exact_mod_cast ht
  exact ⟨b*k*v, Nat.lt_of_lt_of_le (Nat.succ_pos 2) hm, hmn, hdiv, ht'⟩

theorem strict (h₁ : H1) (h₂ : H2) (h₃ : H3) (h₄ : H4)
    (n : ℕ) (hn : 106 ≤ n) (hd : ¬ 6 ∣ n) : Earlier n :=
  (le_total n 5000000).elim
    (fun h => finite_strict h₁ h₂ n hn h hd)
    (fun h => asymptotic_strict h₃ h₄ n h hd)

theorem weaken (h : ∀ n, 106 ≤ n → ¬ 6 ∣ n → Earlier n) : OMA.R_oeis_a372916_R1.H2 :=
  fun n hn hd =>
    match h n hn hd with
    | ⟨_, _, hm, ⟨k, hmk⟩, ht⟩ => ⟨k, hmk ▸ hm, hmk ▸ ht.le⟩

theorem main (h₁ : H1) (h₂ : H2) (h₃ : H3) (h₄ : H4) : OMA.R_oeis_a372916_R1.H2 :=
  weaken (strict h₁ h₂ h₃ h₄)

end OMA.R_oeis_a372916_R1_H2_R1
