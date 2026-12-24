module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.RegularTotal
public import Math.Geometry.RecordTriangles.MissingLabel
public import Math.Geometry.RecordTriangles.LatticeCorrection

/-!
# Divisibility of uncharged frames

A Gaussian multiple is uncharged precisely when the original frame is.
Reduction at a specified norm therefore has no extra geometric constraint
on these frames.
-/

@[expose] public section
namespace LatticeTriangles.Marks
open Finset Weight Inversion
open scoped Classical
set_option autoImplicit false
variable {d f n : ℕ} {r : Frame} {a : GI} {F G : Finset Frame}

theorem quotient_pos (hd : 0 < d) (hf : f ∣ d) : 0 < d / f :=
  Nat.div_pos (Nat.le_of_dvd hd hf) (Nat.pos_of_dvd_of_pos hf hd)

theorem normal_scale (hd : 0 < d) (ha : N a ∣ d) :
    Normal d (scaleBy a r).1 (scaleBy a r).2 ↔ Normal (d/N a) r.1 r.2 := by
  have hp : (0:ℤ) < N a := by exact_mod_cast Nat.pos_of_dvd_of_pos ha hd
  have he : (d:ℤ) = (N a:ℤ)*↑(d/N a) := by rw [← Nat.cast_mul,Nat.mul_div_cancel' ha]
  change index (scaleBy a r) = d ∧ 0 ≤ inner (scaleBy a r).1 (scaleBy a r).2 ∧
    inner (scaleBy a r).1 (scaleBy a r).2 < size (stretch a r.1) ↔ _
  rw [scale_index,scale_inner,stretch_size,he,mul_right_inj' hp.ne',
    mul_nonneg_iff_of_pos_left hp,mul_lt_mul_iff_right₀ hp]
  rfl

theorem charge_scale (ha : 0 < N a) :
    charged (tag (scaleBy a r)) ↔ charged (tag r) := by
  rw [scale_tag]
  simp only [charged,scaleLabel,mul_le_mul_iff_right₀ ha,mul_lt_mul_iff_right₀ ha]

theorem free_iff (hd : 0 < d) :
    r ∈ freeFrames d ↔ Normal d r.1 r.2 ∧ ¬charged (tag r) := mem_free hd

theorem free_scale (hd : 0 < d) (ha : N a ∣ d) :
    scaleBy a r ∈ freeFrames d ↔ r ∈ freeFrames (d/N a) := by
  rw [free_iff hd,free_iff (quotient_pos hd ha),normal_scale hd ha,
    charge_scale (Nat.pos_of_dvd_of_pos ha hd)]

theorem free_preimage (hd : 0 < d) :
    PreimageFamily d (freeFrames d) (fun f => freeFrames (d/f)) := by
  intro f hf r
  have h := hf.trans (split_dvd hd)
  constructor
  · intro hr
    obtain ⟨a,ha⟩ := shell_of_dvd hd hf
    exact ⟨a,ha,(free_scale hd (ha.symm ▸ h)).mpr (by rw [ha];exact hr)⟩
  · rintro ⟨a,rfl,hr⟩
    exact (free_scale hd h).mp hr

theorem count_multiples (ha : 0 < N a) (h : ∀ r, scaleBy a r ∈ F ↔ r ∈ G) :
    (F.filter (Divides a)).card = G.card := by
  have he : F.filter (Divides a) = G.image (scaleBy a) := by
    ext r
    rw [mem_filter,mem_image,divides_iff]
    constructor
    · rintro ⟨hr,s,rfl⟩
      exact ⟨s,(h s).mp hr,rfl⟩
    · rintro ⟨s,hs,rfl⟩
      exact ⟨(h s).mpr hs,s,rfl⟩
  rw [he,card_image_of_injOn (scale_inj (N_pos.mp ha)).injOn]

theorem weighted_reduced (hd : 0 < d) (hu : ∀ r ∈ F, index r = d)
    {V : ℕ → Finset Frame} (hv : PreimageFamily d F V) :
    ((F.image tag).card:ℝ) = ∑ f ∈ (splitPart d).divisors, ((V f).filter Regular).card / (4:ℝ) := by
  rw [← sum_div,← Nat.cast_sum,count_reduced hd hu hv,Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem free_regular (hd : 0 < d) :
    (((freeFrames d).filter Regular).card:ℝ) / 4 = signedSum d := by
  rw [signedSum,convolution]
  simp only [convolution]
  apply regular_weight hd (fun _ h => ((free_iff hd).mp h).1.1)
  intro u hu v hv h₁ h₂
  have ha : N (twist u v) ∣ d := by
    rw [twist_norm h₁ h₂]
    exact Nat.mul_dvd_of_dvd_div (Nat.dvd_of_mem_divisors hu) (Nat.dvd_of_mem_divisors hv)
  rw [count_multiples (Nat.pos_of_dvd_of_pos ha hd) (fun _ => free_scale hd ha),
    free_count (quotient_pos hd ha),Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sum,
    divisorMass_apply,mass_sum,twist_norm h₁ h₂,Nat.div_div_eq_div_mul]
  ring

theorem free_formula (hd : 0 < d) :
    ((freeLabels d).card:ℝ) = splitPart d * mass (core d) := by
  have he := weighted_total (fun _ => 1) hd
  rw [restrict_sum _ _ hd,weightedSum] at he
  simp only [mul_one,one_mul,totient_total] at he
  rw [freeLabels,weighted_reduced hd (fun _ h => ((free_iff hd).mp h).1.1) (free_preimage hd),
    mul_comm,← he]
  exact sum_congr rfl fun _ hf =>
    free_regular (quotient_pos hd ((Nat.dvd_of_mem_divisors hf).trans (split_dvd hd)))

theorem free_correction (hn : 0 < n) :
    (freeLabels (2*n)).card = OMA.R_oeis_a372916_R1_H2_R1.H n := by
  have he := (free_formula (by omega : 0 < 2*n)).trans (H_formula hn).2.symm
  exact_mod_cast he

end LatticeTriangles.Marks
end
