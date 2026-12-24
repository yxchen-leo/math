module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.DirectionBounds

/-!
# Upper bounds for the divisor sums in the sieve
-/

@[expose] public section
namespace LatticeTriangles.Sieve
open Finset ArithmeticFunction OMA.R_oeis_a372916_R1_H2_R1
set_option autoImplicit false
variable {a b d k n p : ℕ}

def mass (n : ℕ) := ∑ d ∈ n.divisors, d

def timesPair (z : ℕ × ℕ) := z.1*z.2

theorem all_products (ha : 0 < a) (hb : 0 < b) :
    (a*b).divisors = (a.divisors ×ˢ b.divisors).image timesPair := by
  ext d
  rw [Nat.mem_divisors,mem_image]
  constructor
  · intro h
    obtain ⟨x,y,hx,hy,he⟩ := exists_dvd_and_dvd_of_dvd_mul h.1
    exact ⟨(x,y),mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hx,ha.ne'⟩,
      Nat.mem_divisors.mpr ⟨hy,hb.ne'⟩⟩,he.symm⟩
  · rintro ⟨⟨x,y⟩,hz,rfl⟩
    obtain ⟨hx,hy⟩ := mem_product.mp hz
    exact ⟨mul_dvd_mul (Nat.dvd_of_mem_divisors hx) (Nat.dvd_of_mem_divisors hy),
      (mul_pos ha hb).ne'⟩

theorem mass_mul_le (ha : 0 < a) (hb : 0 < b) : mass (a*b) ≤ mass a * mass b := by
  rw [mass,all_products ha hb]
  refine le_trans (sum_image_le_of_nonneg (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _)) ?_
  simp only [sum_product,timesPair,mass,sum_mul,mul_sum]
  rw [sum_comm]

theorem count_mul_le (ha : 0 < a) (hb : 0 < b) :
    (a*b).divisors.card ≤ a.divisors.card*b.divisors.card := by
  rw [all_products ha hb,← card_product]
  exact card_image_le

theorem mass_prime (hp : p.Prime) : mass p = p+1 := by
  rw [mass,hp.divisors,sum_pair hp.ne_one.symm,add_comm]

theorem count_prime (hp : p.Prime) : p.divisors.card = 2 := by
  rw [hp.divisors,card_pair hp.ne_one.symm]

theorem H_le (n : ℕ) : H n ≤ mass (2*n) := by
  unfold H mass
  conv => rhs;rw [← Nat.sum_div_divisors (2*n) (fun x => x)]
  exact sum_le_sum_of_subset (filter_subset _ _)

theorem divisors_square (hn : 0 < n) : (n^2).divisors.card ≤ 2*n := by
  let T := Icc 1 n
  have sub : (n^2).divisors ⊆ T ∪ T.image (fun x => n^2/x) := by
    intro d hd
    have hd' := Nat.pos_of_mem_divisors hd
    have hf := Nat.dvd_of_mem_divisors hd
    apply mem_union.mpr
    rcases le_or_gt d n with h|h
    · exact Or.inl (mem_Icc.mpr ⟨hd',h⟩)
    · have hl := Marks.quotient_pos (pow_pos hn 2) hf
      have hu : n^2/d ≤ n := by
        apply Nat.div_le_of_le_mul
        rw [pow_two]
        exact Nat.mul_le_mul_right _ h.le
      exact Or.inr (mem_image.mpr ⟨n^2/d,mem_Icc.mpr ⟨hl,hu⟩,Nat.div_div_self hf (by positivity)⟩)
  have he : T.card = n := by rw [show T = Icc 1 n from rfl,Nat.card_Icc,Nat.add_sub_cancel]
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    ((Nat.add_le_add_left card_image_le _).trans_eq (by rw [he,two_mul])))

theorem square_piece (hn : n ≤ 5000000) (d : ℕ) :
    2000 * (d * J 1 (n/d)) ≤ 630 * n * (2*n/d) + 3000*n := by
  have h := square_envelope ((Nat.div_le_self n d).trans hn)
  have hl := Nat.mul_div_le n d
  have ht : 2*(n/d) ≤ 2*n/d := Nat.mul_div_le_mul_div_assoc 2 n d
  calc
    _ = 2*d*(1000*J 1 (n/d)) := by ring
    _ ≤ 2*d*(630*(n/d)*(n/d)+1500*(n/d)) := Nat.mul_le_mul_left _ h
    _ = 630*(d*(n/d))*(2*(n/d))+3000*(d*(n/d)) := by ring
    _ ≤ _ := by gcongr

theorem square_bound (hn : n ≤ 5000000) :
    2000 * C 1 n ≤ 630 * n * mass (2*n) + 3000*n*(2*n).divisors.card := by
  rw [C,Nat.div_one,mul_sum]
  refine le_trans (sum_le_sum fun d _ => square_piece hn d) ?_
  rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,mul_comm _ (3000*n)]
  have h := Nat.sum_div_divisors (2*n) id
  simp only [id_eq] at h
  rw [h,mass]

end LatticeTriangles.Sieve
end
