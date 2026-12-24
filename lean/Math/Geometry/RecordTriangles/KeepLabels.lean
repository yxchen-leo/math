module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.ConjugateSquares

/-!
# Removing one endpoint of each pair of conjugate embeddings

Replacing a factor by its conjugate strictly decreases divisibility by
the chosen Gaussian prime in the first vector. Thus no label disappears.
-/

@[expose] public section
namespace LatticeTriangles.Marks
open Finset OMA.R_oeis_a372916_R1_H2_R1
open scoped Classical
set_option autoImplicit false
variable {d n p : ℕ} {r s t : Frame} {a b : GI}

def Removable (n : ℕ) (a : GI) (r : Frame) : Prop :=
  ∃ t, r = scaleBy a t ∧ scaleBy (star a) t ∈ marked n

noncomputable def keep (n : ℕ) (a : GI) : Finset Frame :=
  (marked n).filter (fun r => ¬ Removable n a r)

theorem mem_keep : r ∈ keep n a ↔ r ∈ marked n ∧ ¬ Removable n a r := mem_filter

theorem marked_ne (hn : 0 < n) (h : r ∈ marked n) : index r ≠ 0 := by
  have hi : index r = ↑(2*n) := ((mem_marked hn).mp h).2.1
  rw [hi]
  omega

theorem removable_count (hn : 0 < n) (hp : Chosen p) (hf : p ∣ 2*n) :
    ((marked n).filter (Removable n (divisorAxis p))).card = 4 * C p n := by
  have he : (marked n).filter (Removable n (divisorAxis p)) =
      (directed p n).image (scaleBy (divisorAxis p)) := by
    ext r
    rw [mem_filter,mem_image]
    constructor
    · rintro ⟨hr,t,rfl,h⟩
      exact ⟨t,(in_overlap hn hp hf).mpr ⟨hr,h⟩,rfl⟩
    · rintro ⟨t,ht,rfl⟩
      obtain ⟨h,h'⟩ := (in_overlap hn hp hf).mp ht
      exact ⟨h,t,rfl,h'⟩
  have ha := N_pos.mp (show 0 < N (divisorAxis p) by rw [axis_norm hp];exact (chosen_prime hp).1.pos)
  rw [he,card_image_of_injective _ (scale_inj ha),directed_card hn hf]

theorem keep_count (hn : 0 < n) (hp : Chosen p) (hf : p ∣ 2*n) :
    (keep n (divisorAxis p)).card = 4 * (C 1 n - C p n) := by
  have he := card_filter_add_card_filter_not (s := marked n) (Removable n (divisorAxis p))
  rw [removable_count hn hp hf,marked_card hn] at he
  rw [keep,mul_tsub]
  omega

theorem unit_keep (hn : 0 < n) (hb : N b = 1) (hr : r ∈ keep n a) :
    scaleBy b r ∈ keep n a := by
  obtain ⟨hm,hd⟩ := mem_keep.mp hr
  refine mem_keep.mpr ⟨(unit_marked hn hb).mpr hm,?_⟩
  rintro ⟨t,he,ht⟩
  have hb' := (N_star b).trans hb
  apply hd
  refine ⟨scaleBy (star b) t,?_,?_⟩
  · rw [scale_mul,mul_comm a,← scale_mul,← he,scale_mul,mul_comm,unit_inverse hb,scale_one]
  · rw [scale_mul,mul_comm,← scale_mul]
    exact (unit_marked hn hb').mpr ht

theorem norm_pow (a : GI) (k : ℕ) : N (a^k) = N a ^ k := by
  induction k with
  | zero => rw [pow_zero,pow_zero,N_unit.mpr isUnit_one]
  | succ k ih => rw [pow_succ,N_mul,ih,pow_succ]

theorem terminate (ha : 1 < N a) (hb : b ≠ 0) : ¬ a^(N b) ∣ b := by
  intro h
  have ht := N_dvd h
  rw [norm_pow] at ht
  exact (not_lt_of_ge (Nat.le_of_dvd (N_pos.mpr hb) ht)) (Nat.lt_pow_self ha)

theorem keep_label (hc : IsCoprime a (star a)) (hr : r ∈ marked n)
    (k : ℕ) (hk : ¬ a^k ∣ num r.1) :
    ∃ s ∈ keep n a, tag s = tag r := by
  induction k generalizing r with
  | zero =>
    rw [pow_zero] at hk
    exact (hk (one_dvd _)).elim
  | succ k ih =>
    by_cases he : Removable n a r
    · obtain ⟨t,rfl,ht⟩ := he
      have hd : ¬a^k ∣ num (scaleBy (star a) t).1 := by
        intro hh
        have h' := (show IsCoprime (a^k) (star a) from hc.pow_left).dvd_of_dvd_mul_left
          (show a^k ∣ star a * num t.1 from hh)
        apply hk
        rw [pow_succ']
        exact mul_dvd_mul_left a h'
      obtain ⟨s,hs,he⟩ := ih ht hd
      exact ⟨s,hs,by rw [he,scale_tag,scale_tag,N_star]⟩
    · exact ⟨r,mem_keep.mpr ⟨hr,he⟩,rfl⟩

theorem keep_image (hn : 0 < n) (hp : Chosen p) :
    (keep n (divisorAxis p)).image tag = labels n := by
  have ha := axis_norm hp
  obtain ⟨h₁,h₂⟩ := chosen_prime hp
  ext l
  change _ ↔ l ∈ (marked n).image tag
  rw [mem_image,mem_image]
  constructor
  · rintro ⟨r,hr,rfl⟩
    exact ⟨r,(mem_keep.mp hr).1,rfl⟩
  · rintro ⟨r,hr,rfl⟩
    exact keep_label (coprime_conjugate h₁ h₂ ha) hr _
      (terminate (by rw [ha];exact h₁.one_lt) (num_left_ne (marked_ne hn hr)))

end LatticeTriangles.Marks
end
