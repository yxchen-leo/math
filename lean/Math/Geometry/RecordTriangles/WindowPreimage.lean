module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.GaussianWindow

/-!
# Inverse images of the grid window
-/

@[expose] public section
namespace LatticeTriangles.Marks
open Finset Primitive Real Weight Squares
open scoped Classical
set_option autoImplicit false
variable {a b : GI} {d n f : ℕ} {r : Frame}

noncomputable def window (n f : ℕ) := lifted n f 1 (phase 1) (2*n/f)
def marked (n : ℕ) := embedded (2*n) (square n)

theorem normal_ne (hd : 0 < d) (hr : Normal d r.1 r.2) : r.1 ≠ 0 :=
  left_ne (by rw [hr.1]; omega : det r.1 r.2 ≠ 0)

theorem mem_marked (hn : 0 < n) :
    r ∈ marked n ↔ Marks.box n r.1 ∧ Normal (2*n) r.1 r.2 := by
  have hd : 0 < 2*n := by omega
  rw [marked,mem_embedded hd,mem_square]
  exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨normal_ne hd h.2,h.1⟩,h.2⟩⟩

theorem mem_lifted (hn : 0 < n) (hf : f ∣ splitPart (2*n)) (hb : N b ∣ 2*n/f) :
    r ∈ lifted n f (N b) (phase b) (2*n/f/N b) ↔
      ∃ a, N a = f ∧ scaleBy a (scaleBy b r) ∈ marked n := by
  have hd : 0 < 2*n := by omega
  have h₁ := hf.trans (split_dvd hd)
  have h₂ := quotient_pos hd h₁
  have h₃ := quotient_pos h₂ hb
  have h₄ := Nat.pos_of_dvd_of_pos h₁ hd
  have h₅ := Nat.pos_of_dvd_of_pos hb h₂
  have hs : (frames f).Nonempty := by
    simpa only [split_of_dvd hf hd] using frames_nonempty f
  have hm (a : GI) (ha : N a = f) :
      scaleBy a (scaleBy b r) ∈ marked n ↔
      Marks.box n (stretch (a*b) r.1) ∧ Normal (2*n/f/N b) r.1 r.2 := by
    rw [mem_marked hn,normal_scale hd (ha.symm ▸ h₁),ha,normal_scale h₂ hb,scale_mul]
    rfl
  rw [lifted,mem_embedded h₃,mem_nonzero (valid (turn_nonempty hs _)),
    rotated_box h₄ hs h₅]
  constructor
  · rintro ⟨⟨_,a,ha,h⟩,hr⟩
    exact ⟨a,ha,(hm a ha).mpr ⟨h,hr⟩⟩
  · rintro ⟨a,ha,h⟩
    obtain ⟨hx,hr⟩ := (hm a ha).mp h
    exact ⟨⟨normal_ne h₃ hr,a,ha,hx⟩,hr⟩

theorem window_preimage (hn : 0 < n) : PreimageFamily (2*n) (marked n) (window n) := by
  intro f hf r
  have he : N 1 = 1 := N_unit.mpr isUnit_one
  simpa only [window,he,Nat.div_one,scale_one] using
    (mem_lifted (r := r) hn hf (show N 1 ∣ 2*n/f by rw [he];exact one_dvd _))

theorem window_index (hn : 0 < n) (hf : f ∣ splitPart (2*n)) (hr : r ∈ window n f) :
    index r = ↑(2*n/f) := by
  have hd := quotient_pos (by omega : 0 < 2*n) (hf.trans (split_dvd (by omega)))
  exact ((mem_embedded hd _).mp hr).2.1

theorem window_scale (hn : 0 < n) (hf : f ∣ splitPart (2*n)) (hb : N b ∣ 2*n/f) :
    scaleBy b r ∈ window n f ↔ r ∈ lifted n f (N b) (phase b) (2*n/f/N b) := by
  rw [mem_lifted hn hf hb,window_preimage hn f hf]

theorem window_multiples (hn : 0 < n) (hf : f ∣ splitPart (2*n)) (hb : N b ∣ 2*n/f) :
    (((window n f).filter (Divides b)).card:ℝ) / 4 =
      ∑ g ∈ (2*n/f/N b).divisors, markedBlock n f (N b) g (phase b) := by
  have hd := quotient_pos (by omega : 0 < 2*n) (hf.trans (split_dvd (by omega)))
  rw [count_multiples (Nat.pos_of_dvd_of_pos hb hd) (fun _ => window_scale hn hf hb),
    lifted_count hf hn _ _ (quotient_pos hd hb)]

end LatticeTriangles.Marks
end
