module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.UniqueReduction

/-!
# Four Gaussian orientations for each reduced representative
-/

@[expose] public section
namespace LatticeTriangles.Marks
open Finset Weight Inversion Squares
open scoped Classical
set_option autoImplicit false
variable {a : GI} {r s : Frame} {d f : ℕ}

theorem shell_iff {v : Vec} : v ∈ shells f ↔ N (num v) = f := by
  rw [mem_shells,← Int.ofNat_inj,N_cast,size_num]
  rfl

theorem shell_of_dvd (hd : 0 < d) (hf : f ∣ splitPart d) : ∃ a, N a = f := by
  obtain ⟨v,h⟩ := split_shells f
  rw [split_of_dvd hf hd] at h
  exact ⟨_,shell_iff.mp h⟩

theorem shell_four : (shells 1).card = 4 := by decide

noncomputable def rotations (r : Frame) := (shells 1).image fun v => scaleBy (num v) r

theorem mem_rotations : s ∈ rotations r ↔ Rotates r s := by
  rw [rotations,mem_image]
  constructor
  · rintro ⟨v,hv,he⟩
    exact ⟨_,shell_iff.mp hv,he.symm⟩
  · rintro ⟨a,ha,rfl⟩
    exact ⟨xy a,shell_iff.mpr ha,rfl⟩

theorem card_rotations (hi : index r ≠ 0) : (rotations r).card = 4 := by
  rw [rotations,card_image_of_injOn (fun _ _ _ _ h => num_inj (scalar_inj hi h)),shell_four]

def PreimageFamily (d : ℕ) (U : Finset Frame) (V : ℕ → Finset Frame) : Prop :=
  ∀ f, f ∣ splitPart d → ∀ r, r ∈ V f ↔ ∃ a, N a = f ∧ scaleBy a r ∈ U

abbrev Mark := Σ _ : ℕ, Frame
noncomputable def reduced (d : ℕ) (V : ℕ → Finset Frame) : Finset Mark :=
  (splitPart d).divisors.sigma (fun f => (V f).filter Regular)
def printLabel (x : Mark) := scaleLabel x.1 (tag x.2)

variable {V : ℕ → Finset Frame} {U : Finset Frame} {x : Mark}

theorem mem_reduced (hd : 0 < d) (hv : PreimageFamily d U V) :
    x ∈ reduced d V ↔ x.1 ∣ splitPart d ∧ Regular x.2 ∧
      ∃ a, N a = x.1 ∧ scaleBy a x.2 ∈ U := by
  simp only [reduced,mem_sigma,Nat.mem_divisors,mem_filter]
  constructor
  · rintro ⟨⟨h,_⟩,hx,hr⟩
    exact ⟨h,hr,(hv _ h _).mp hx⟩
  · rintro ⟨h,hr,he⟩
    exact ⟨⟨h,(split_pos hd).ne'⟩,(hv _ h _).mpr he,hr⟩

theorem reduction_image (hd : 0 < d) (hu : ∀ r ∈ U, index r = d)
    (hv : PreimageFamily d U V) :
    (reduced d V).image printLabel = U.image tag := by
  ext l
  rw [mem_image,mem_image]
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨_,_,a,ha,h⟩ := (mem_reduced hd hv).mp hx
    exact ⟨_,h,by rw [scale_tag,ha]; rfl⟩
  · rintro ⟨r,hr,rfl⟩
    obtain ⟨a,s,rfl,hc,hs⟩ := reduce_split hd (hu _ hr)
    have hf := (split_quotient hd (divides_index (divides_self a s) (hu _ hr)) hc).1
    exact ⟨⟨N a,s⟩,(mem_reduced hd hv).mpr ⟨hf,hs,a,rfl,hr⟩,(scale_tag _ _).symm⟩

theorem rotation_in_preimage (hd : 0 < d) (hv : PreimageFamily d U V)
    (hx : (⟨f,r⟩:Mark) ∈ reduced d V) (hs : Rotates r s) :
    (⟨f,s⟩:Mark) ∈ reduced d V ∧ printLabel ⟨f,s⟩ = printLabel ⟨f,r⟩ := by
  refine ⟨?_,congrArg (scaleLabel f) (rotation_tag hs).symm⟩
  obtain ⟨hf,hr,b,hb,h⟩ := (mem_reduced hd hv).mp hx
  obtain ⟨a,ha,rfl⟩ := hs
  refine (mem_reduced hd hv).mpr ⟨hf,regular_unit hr ha,b*star a,?_,?_⟩
  · rw [N_mul,N_star,ha,mul_one]
    exact hb
  · change scaleBy (b*star a) (scaleBy a r) ∈ U
    rw [scale_mul,mul_assoc,mul_comm (star a),unit_inverse ha,mul_one]
    exact h

theorem reduced_fiber (hd : 0 < d) (hu : ∀ r ∈ U, index r = d)
    (hv : PreimageFamily d U V) (hx : (⟨f,r⟩:Mark) ∈ reduced d V) :
    ((reduced d V).filter fun y => printLabel y = printLabel ⟨f,r⟩).card = 4 := by
  obtain ⟨hf,hr,a,ha,h⟩ := (mem_reduced hd hv).mp hx
  have hi : index (scaleBy a r) = d := hu _ h
  have hn : index (scaleBy a r) ≠ 0 := by rw [hi]; omega
  have hn' := hn
  rw [scale_index] at hn'
  change N a = f at ha
  have h₁ := (split_unit (Nat.pos_of_dvd_of_pos hf (split_pos hd))).mpr (split_of_dvd hf hd)
  have e : ((reduced d V).filter fun y => printLabel y = printLabel ⟨f,r⟩) =
      (rotations r).image (fun s => (⟨f,s⟩:Mark)) := by
    ext ⟨g,s⟩
    rw [mem_filter,mem_image]
    constructor
    · rintro ⟨hy,he⟩
      obtain ⟨hg,hs,b,hb,h'⟩ := (mem_reduced hd hv).mp hy
      change N b = g at hb
      have h₂ := (split_unit (Nat.pos_of_dvd_of_pos hg (split_pos hd))).mpr (split_of_dvd hg hd)
      obtain ⟨heq,hs'⟩ := unique_regular hr hs (by rw [ha]; exact h₁)
        (by rw [hb]; exact h₂) (hi.trans (hu _ h').symm) hn
        (by rw [scale_tag,scale_tag,ha,hb]; exact he.symm)
      rw [ha,hb] at heq
      exact ⟨s,mem_rotations.mpr hs',congrArg (fun v => (⟨v,s⟩:Mark)) heq⟩
    · rintro ⟨t,ht,hst⟩
      rw [← hst]
      exact rotation_in_preimage hd hv hx (mem_rotations.mp ht)
  rw [e,card_image_of_injOn,card_rotations (right_ne_zero_of_mul hn')]
  intro s _ t _ hst
  exact eq_of_heq (Sigma.mk.inj hst).2

theorem count_reduced (hd : 0 < d) (hu : ∀ r ∈ U, index r = d)
    (hv : PreimageFamily d U V) :
    ∑ f ∈ (splitPart d).divisors, ((V f).filter Regular).card =
      4 * (U.image tag).card := by
  have e := card_eq_sum_card_image printLabel (reduced d V)
  have h (l : Label) (hl : l ∈ (reduced d V).image printLabel) :
      ((reduced d V).filter fun x => printLabel x = l).card = 4 := by
    obtain ⟨⟨f,r⟩,hx,rfl⟩ := mem_image.mp hl
    exact reduced_fiber hd hu hv hx
  rw [sum_congr rfl h,sum_const,smul_eq_mul,mul_comm,reduction_image hd hu hv,
    reduced,card_sigma] at e
  exact e

end LatticeTriangles.Marks
end
