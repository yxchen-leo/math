module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.InformationTheory.SmoothGrouping.Development

/-!
# An alphabet of bounded size at zero error and block size one

Further estimates for smooth Rényi grouping.
-/

@[expose] public section
noncomputable section
open Finset Filter Topology
namespace EntropyGrouping

variable {B n : ℕ} {d : ℝ}

/-- At zero error the retained vector equals the original vector,
including positions with zero mass. -/
theorem smooth_no_error {ι : Type*} [Fintype ι] [LinearOrder ι]
    {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (ho : Antitone p) (hm : ∑ i, p i = 1) :
    smooth d 1 p = (∑ i, p i ^ (1/d))^d := by
  have he : (∑ i, retain univ p 1 i) = ∑ i, p i := by
    rw [sum_retain _ hp ho, hm]
    norm_num
  have hc : ∀ i, retain univ p 1 i = p i := fun i =>
    (sum_eq_sum_iff_of_le (fun j _ => (retain_bounds univ hp 1 j).2)).mp he i (mem_univ i)
  simp only [smooth,hc]

theorem no_error_sandwich (hd : 1 < d) {p : Fin n → ℝ}
    (hp : ∀ i, 0 ≤ p i) (ho : Antitone p) (hm : ∑ i, p i = 1) :
    0 < smooth d 1 p ∧ smooth d 1 p ≤ (n:ℝ)^(d-1) := by
  have hd0 := zero_lt_one.trans hd
  rw [smooth_no_error hp ho hm]
  let f (i : Fin n) := p i ^ (1/d)
  have hf (i) : 0 ≤ f i := Real.rpow_nonneg (hp i) _
  have eq (i) : f i ^ d = p i := by
    unfold f
    rw [one_div,Real.rpow_inv_rpow (hp i) hd0.ne']
  constructor
  · have h : 0 < ∑ i, f i := by
      apply lt_of_le_of_ne (sum_nonneg fun i _ => hf i)
      intro h
      have he := (sum_eq_zero_iff_of_nonneg (fun i _ => hf i)).mp h.symm
      have hz (i) : p i = 0 := by
        rw [← eq i, he i (mem_univ i), Real.zero_rpow hd0.ne']
      simp [hz] at hm
    exact Real.rpow_pos_of_pos h _
  · have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg univ hd.le (fun i _ => hf i)
    simp only [eq,card_univ,Fintype.card_fin,hm,mul_one] at h
    exact h

/-- Values of the ratio for blocks of length one. A shorter alphabet is allowed.
Here grouping is the identity, so the numerator is simply F(p) − 1. -/
def singletonValues (N : ℕ) (d : ℝ) : Set ℝ :=
  {v | ∃ n : ℕ, 0 < n ∧ n ≤ N ∧ ∃ p : Fin n → ℝ,
    (∀ i, 0 ≤ p i) ∧ Antitone p ∧ (∑ i, p i) = 1 ∧
    v = (smooth d 1 p - 1) / smooth d 1 p}

/-- End of Section 3. The maximum is achieved by the uniform source on
the whole alphabet. The argument includes the endpoint N = 1. -/
theorem singleton_max (hn : 0 < n) (hd : 1 < d) :
    IsGreatest (singletonValues n d) (1 - (n:ℝ)^(1-d)) := by
  have nn : 0 < (n:ℝ) := by exact_mod_cast hn
  have hd0 := zero_lt_one.trans hd
  have hc : (n:ℝ)^(1-d) = 1 / (n:ℝ)^(d-1) := by
    rw [show 1-d = -(d-1) by ring,Real.rpow_neg nn.le,one_div]
  have hm (x : ℝ) (h : 0 < x) : (x-1)/x = 1-1/x := by rw [sub_div,div_self h.ne']
  rw [hc]
  constructor
  · let p : Fin n → ℝ := fun _ => (n:ℝ)⁻¹
    have hp (i) : 0 ≤ p i := (inv_nonneg.mpr nn.le)
    have ho : Antitone p := antitone_const
    have hs : ∑ i, p i = 1 := by
      simp only [p,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_inv_cancel₀ nn.ne']
    refine ⟨n,hn,le_rfl,p,hp,ho,hs,?_⟩
    have he : smooth d 1 p = (n:ℝ)^(d-1) := by
      rw [smooth_no_error hp ho hs]
      simp only [p,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      rw [Real.mul_rpow nn.le (Real.rpow_nonneg (inv_nonneg.mpr nn.le) _),one_div,
        Real.rpow_inv_rpow (inv_nonneg.mpr nn.le) hd0.ne',Real.rpow_sub nn,Real.rpow_one,div_eq_mul_inv]
    rw [he,hm _ (Real.rpow_pos_of_pos nn _)]
  · rintro _ ⟨m,_,hmn,p,hp,ho,hs,rfl⟩
    obtain ⟨hpos,hub⟩ := no_error_sandwich hd hp ho hs
    rw [hm _ hpos]
    apply sub_le_sub_left
    exact one_div_le_one_div_of_le hpos (hub.trans
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hmn) (sub_nonneg.mpr hd.le)))

end EntropyGrouping
