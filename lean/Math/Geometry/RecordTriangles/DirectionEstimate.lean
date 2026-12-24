module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.RigidDirections

/-!
# Direction estimate and its equality case
-/

@[expose] public section
namespace LatticeTriangles.Marks
open Finset Weight OMA.R_oeis_a372916_R1_H2_R1
open scoped Classical
set_option autoImplicit false
variable {n : ℕ} {F : Finset Frame}

def Rigid (F : Finset Frame) : Prop := ∀ r ∈ F, ∀ s ∈ F, tag r = tag s → Rotates r s

theorem label_bounds (hn : ∀ r ∈ F, index r ≠ 0)
    (hu : ∀ a : GI, N a = 1 → ∀ r ∈ F, scaleBy a r ∈ F) :
    4 * (F.image tag).card ≤ F.card ∧ (Rigid F → F.card ≤ 4 * (F.image tag).card) := by
  have h (l : Label) (hl : l ∈ F.image tag) :
      4 ≤ (F.filter fun r => tag r = l).card ∧
        (Rigid F → (F.filter fun r => tag r = l).card ≤ 4) := by
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hl
    rw [← card_rotations (hn r hr)]
    constructor
    · apply card_le_card
      intro s hs
      have he := mem_rotations.mp hs
      refine mem_filter.mpr ⟨?_,(rotation_tag he).symm⟩
      obtain ⟨a,ha,rfl⟩ := he
      exact hu a ha _ hr
    · intro hc
      apply card_le_card
      intro s hs
      obtain ⟨hs,he⟩ := mem_filter.mp hs
      exact mem_rotations.mpr (hc _ hr _ hs he.symm)
  have e : 4 * (F.image tag).card = ∑ _ ∈ F.image tag, (4:ℕ) := by
    rw [sum_const,smul_eq_mul,mul_comm]
  rw [e,card_eq_sum_card_image tag F]
  exact ⟨sum_le_sum fun l hl => (h l hl).1,fun hc => sum_le_sum fun l hl => (h l hl).2 hc⟩

theorem split_selected (hn : 0 < n) (hc : clean (n/D n)) :
    splitPart (2*n) = D n := by
  obtain ⟨hd,hp⟩ := selection n
  have h : splitPart (D n) = D n := by
    rcases hp with he|he
    · rw [he];simp [splitPart]
    · obtain ⟨h₁,h₂⟩ := chosen_prime he
      rw [(at_prime h₁).1,ite_eq_left h₂]
  have he := split_mul (Nat.pos_of_dvd_of_pos hd hn) (quotient_pos hn hd)
  rw [Nat.mul_div_cancel' hd,h,(split_one (quotient_pos hn hd)).mp hc,mul_one] at he
  rw [split_mul (by decide) hn,(at_prime Nat.prime_two).1,he]
  norm_num

theorem bound_by_polygon (hn : 0 < n) :
    (labels n).card ≤ U n ∧ (clean (n/D n) → U n ≤ (labels n).card) := by
  obtain ⟨hd,hp⟩ := selection n
  rcases hp with he|he
  · have h := label_bounds (F := marked n) (fun _ => marked_ne hn)
      (fun _ ha _ hr => (unit_marked hn ha).mpr hr)
    have hi : (marked n).image tag = labels n := rfl
    rw [hi,marked_card hn] at h
    rw [U,ite_eq_left he,Nat.sub_zero]
    refine ⟨by omega,fun hc => ?_⟩
    have h' := h.2 (fun _ hr _ hs => no_split_pair hn ((split_selected hn hc).trans he) hr hs)
    omega
  · have hf := hd.trans (dvd_mul_left n 2)
    have h := label_bounds (F := keep n (divisorAxis (D n)))
      (fun _ hr => marked_ne hn (mem_keep.mp hr).1)
      (fun _ ha _ hr => unit_keep hn ha hr)
    rw [keep_image hn he,keep_count hn he hf] at h
    rw [U,ite_eq_right (chosen_prime he).1.ne_one]
    refine ⟨by omega,fun hc => ?_⟩
    have h' := h.2 (fun _ hr _ hs => rigid_keep hn he (split_selected hn hc) hr hs)
    omega

theorem direction_estimate : DirectionEstimate := by
  intro n hn
  have he := exact_label_count hn
  rw [free_correction (by omega : 0 < n)] at he
  obtain ⟨hu,hl⟩ := bound_by_polygon (by omega : 0 < n)
  exact ⟨by omega,fun hc => by have := hl hc; omega⟩

end LatticeTriangles.Marks

namespace LatticeTriangles
open OMA.S_oeis_a372916

theorem records_of_sieve (hs : PreciseSieve) : RecordConjectures :=
  records_of_directions Marks.direction_estimate hs

end LatticeTriangles
end
