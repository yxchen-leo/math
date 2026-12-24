module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.ReducedPairs
public import Mathlib.Tactic.IntervalCases

/-!
# The single missing label

A reduced partner of squared length two or four forces the leading
vector into the square. A unit partner instead gives one explicit
long label. All points of that label lie outside the square.
-/

@[expose] public section
namespace LatticeTriangles.Marks
open Finset
open scoped Classical
set_option autoImplicit false
variable {n : ℕ} {x y z : Vec} {l : Label}

theorem small_fits (hn : 3 ≤ n) (h : Reduced (2*n) x z)
    (hz : size z = 2 ∨ size z = 4) : box n x := by
  rcases z with ⟨a,b⟩
  have ha : -2 ≤ a ∧ a ≤ 2 := by
    simp only [size] at hz
    rcases hz with hz|hz <;> constructor <;> by_contra! h' <;> nlinarith [sq_nonneg b]
  have hb : -2 ≤ b ∧ b ≤ 2 := by
    simp only [size] at hz
    rcases hz with hz|hz <;> constructor <;> by_contra! h' <;> nlinarith [sq_nonneg a]
  obtain ⟨hd,hr,_,h₂⟩ := h
  obtain ⟨ha,ha'⟩ := ha
  obtain ⟨hb,hb'⟩ := hb
  rw [box,abs_le,abs_le]
  interval_cases a <;> interval_cases b <;>
    norm_num [size] at hz <;> simp [size,inner,det] at hd hr h₂ <;> omega

def missing (n : ℕ) : Label := ((2*n)^2,1,(2*n)^2+1)

theorem unfit_key (hn : 3 ≤ n) (h : Normal (2*n) x y)
    (hc : ¬ charged (key x y)) (hb : ¬ box n x) : key x y = missing n := by
  have hr := near_reduced h hc
  have hu : size (near x y) = 1 :=
    (long_partner hn hr hb).resolve_right (fun hh => hb (small_fits hn hr hh))
  obtain ⟨_,h₁,_,h₂⟩ := hr
  have hi : inner x (near x y) = 0 := by omega
  have he : near x y = y := by
    unfold near at hi ⊢
    split
    · rfl
    · rw [ite_eq_right (by assumption),inner_sub] at hi
      have := h.2.2
      omega
  rw [he] at hi hu
  have hs := size_gram x y
  rw [hi,hu,h.1,mul_one,zero_pow (by decide : 2 ≠ 0),zero_add] at hs
  have hc₁ := cast_len x
  have hc₂ := cast_len y
  have hc₃ := cast_len (x-y)
  rw [size_sub,hi,hu] at hc₃
  unfold key missing
  simp only [Prod.mk.injEq]
  have hp : len x = (2*n)^2 := by exact_mod_cast hc₁.trans hs
  omega

theorem missing_mem (hn : 3 ≤ n) :
    missing n ∈ (freeFrames (2*n)).image tag := by
  let v : Vec := ((2*n:ℕ),0)
  let w : Vec := (0,1)
  have e : key v w = missing n := by
    simp [key,len,v,w,missing,Int.natAbs_mul]
  refine mem_image.mpr ⟨(v,w),(mem_free (by omega)).mpr ⟨?_,?_⟩,e⟩
  · simp only [v,w,Normal,det,inner,size]
    simp
    positivity
  · rw [e]
    simp [charged,missing]

theorem missing_not_mem (hn : 3 ≤ n) : missing n ∉ labels n := by
  intro h
  obtain ⟨x,y,_,hb,he⟩ := (mem_labels (by omega)).mp h
  have hx : x.1.natAbs ≤ n := by have := abs_le.mp hb.1; omega
  have hy : x.2.natAbs ≤ n := by have := abs_le.mp hb.2; omega
  have hs : len x = (2*n)^2 := congrArg Prod.fst he
  have ht : len x ≤ n^2+n^2 := Nat.add_le_add
    (Nat.pow_le_pow_left hx 2) (Nat.pow_le_pow_left hy 2)
  nlinarith

theorem missing_insert (hn : 3 ≤ n) :
    (freeFrames (2*n)).image tag = insert (missing n) (defects n) := by
  ext l
  rw [mem_insert,defects,mem_filter,mem_labels (by omega : 0 < n)]
  constructor
  · rintro hl
    obtain ⟨⟨x,y⟩,h,rfl⟩ := mem_image.mp hl
    obtain ⟨h,hc⟩ := (mem_free (by omega)).mp h
    by_cases hb : box n x
    · exact Or.inr ⟨⟨x,y,h,hb,rfl⟩,hc⟩
    · exact Or.inl (unfit_key hn h hc hb)
  · rintro (rfl|⟨⟨x,y,h,_,rfl⟩,hc⟩)
    · exact missing_mem hn
    · exact mem_image.mpr ⟨(x,y),(mem_free (by omega)).mpr ⟨h,hc⟩,rfl⟩

noncomputable def freeLabels (d : ℕ) : Finset Label := (freeFrames d).image tag

theorem exact_label_count (hn : 3 ≤ n) :
    (labels n).card + 1 = oriented n + (freeLabels (2*n)).card := by
  have h : missing n ∉ defects n :=
    fun hm => missing_not_mem hn (mem_filter.mp hm).1
  rw [split_labels (by omega : 0 < n),freeLabels,missing_insert hn,
    card_insert_of_notMem h,add_assoc]

end LatticeTriangles.Marks
end
