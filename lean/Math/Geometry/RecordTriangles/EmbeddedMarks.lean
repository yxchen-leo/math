module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.Partners
public import Math.Geometry.RecordTriangles.FrameGrid

/-!
# Embedded marks and their oriented labels

For each fitting vector the partner count is its content when that
content divides the index. Distinct integral embeddings with the same
ordered Gram matrix contribute only once to the label count.
-/

@[expose] public section
namespace LatticeTriangles.Marks
open Finset
open scoped Classical
set_option autoImplicit false
variable {d n : ℕ} {p : Vec × Vec} {l : Label} {v : Vec}

abbrev Frame := Vec × Vec

def tag (p : Frame) : Label := key p.1 p.2

def embedded (d : ℕ) (U : Finset Vec) : Finset Frame :=
  U.biUnion fun x => (partners d x).image (Prod.mk x)

theorem mem_embedded (hd : 0 < d) (U : Finset Vec) :
    p ∈ embedded d U ↔ p.1 ∈ U ∧ Normal d p.1 p.2 := by
  rcases p with ⟨x,y⟩
  simp [embedded,mem_partners hd]

theorem embedded_sum {U : Finset Vec} (hu : ∀ v ∈ U, v ≠ 0) (d : ℕ) :
    (embedded d U).card = ∑ x ∈ U, if content x ∣ d then content x else 0 := by
  rw [embedded,card_biUnion]
  · refine sum_congr rfl ?_
    intro v hv
    rw [card_image_of_injective _ (fun x y h => (Prod.mk.inj h).2),partners_card (hu v hv)]
  · intro v _ w _ hne
    rw [Function.onFun,disjoint_left]
    intro x hv hw
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    obtain ⟨j,_,he⟩ := mem_image.mp hw
    exact hne (Prod.mk.inj he).1.symm

theorem embedded_by_content {U : Finset Vec} (hu : ∀ v ∈ U, v ≠ 0) (hd : 0 < d) :
    (embedded d U).card =
      ∑ g ∈ d.divisors, g * (U.filter fun v => content v = g).card := by
  have h (v : Vec) : (∑ g ∈ d.divisors, if content v = g then g else 0) =
      if content v ∣ d then content v else 0 := by
    simp [Nat.mem_divisors,hd.ne',eq_comm]
  rw [embedded_sum hu]
  simp_rw [← h]
  rw [sum_comm]
  apply sum_congr rfl
  intro g hg
  rw [← sum_filter,sum_const,smul_eq_mul,mul_comm]

def square (n : ℕ) : Finset Vec :=
  ((Icc (-(n:ℤ)) n) ×ˢ (Icc (-(n:ℤ)) n)).erase 0

theorem mem_square : v ∈ square n ↔ v ≠ 0 ∧ box n v := by
  rw [square,mem_erase,mem_product,mem_Icc,mem_Icc,box,abs_le,abs_le]

def labels (n : ℕ) : Finset Label :=
  (embedded (2*n) (square n)).image tag

theorem mem_labels (hn : 0 < n) :
    l ∈ labels n ↔ Available n l := by
  rw [labels,mem_image]
  constructor
  · rintro ⟨⟨x,y⟩,h,rfl⟩
    obtain ⟨hx,hh⟩ := (mem_embedded (by omega : 0 < 2*n) _).mp h
    exact ⟨x,y,hh,(mem_square.mp hx).2,rfl⟩
  · rintro ⟨x,y,h,hb,rfl⟩
    have hx : x ≠ 0 := left_ne (show det x y ≠ 0 by rw [h.1]; omega)
    exact ⟨(x,y),(mem_embedded (by omega : 0 < 2*n) _).mpr
      ⟨mem_square.mpr ⟨hx,hb⟩,h⟩,rfl⟩

noncomputable def defects (n : ℕ) : Finset Label :=
  (labels n).filter fun l => ¬ charged l

theorem charged_labels (hn : 0 < n) :
    (labels n).filter charged = orientedLabels n := by
  ext l
  rw [mem_filter,mem_labels hn,edge_classification hn]

theorem split_labels (hn : 0 < n) :
    (labels n).card = oriented n + (defects n).card := by
  rw [← card_orientedLabels,← charged_labels hn,defects,card_filter_add_card_filter_not]

end LatticeTriangles.Marks
end
