module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Geometry.RecordTriangles.GaussianPrimes

/-!
# Conjugate prime factors and the reduced ratio
-/

@[expose] public section
namespace LatticeTriangles.Marks
set_option autoImplicit false
variable {p : ℕ} {a b : GI}

theorem norm_coords (a : GI) : N a = a.re.natAbs^2 + a.im.natAbs^2 := by
  exact N_len (xy a)

theorem not_conjugate (hp : p.Prime) (hs : p % 4 = 1) (he : N a = p) :
    ¬ a ∣ star a := by
  intro h
  have ht := N_dvd (dvd_add (dvd_refl a) h)
  rw [he,norm_coords] at ht
  have ha : (a + star a).re = 2*a.re := by simp [two_mul]
  have hb : (a + star a).im = 0 := by simp
  rw [ha,hb,Int.natAbs_mul,Int.natAbs_zero,zero_pow (by decide : 2 ≠ 0),add_zero] at ht
  have hu := hp.dvd_of_dvd_pow ht
  have hm := (hp.dvd_mul.mp hu).resolve_left (by
    change ¬p∣2
    intro h'
    have := Nat.le_of_dvd (by decide : 0 < 2) h'
    have := hp.two_le
    omega)
  rw [norm_coords] at he
  have hz : a.re.natAbs = 0 := by
    by_contra hh
    have hl := Nat.le_of_dvd (Nat.pos_of_ne_zero hh) hm
    nlinarith [hp.two_le]
  rw [hz,zero_pow (by decide : 2 ≠ 0),zero_add] at he
  have hh := hp.dvd_of_dvd_pow (show p ∣ a.im.natAbs ^ 2 by rw [he])
  have hl := Nat.le_of_dvd (show 0 < a.im.natAbs by
    by_contra! h'
    rw [show a.im.natAbs = 0 by omega] at he
    have := hp.two_le
    norm_num at he
    omega) hh
  nlinarith [hp.two_le]

theorem coprime_conjugate (hp : p.Prime) (hs : p % 4 = 1) (he : N a = p) :
    IsCoprime a (star a) :=
  (prime_of_N (he.symm ▸ hp)).coprime_iff_not_dvd.mpr (not_conjugate hp hs he)

theorem reduced_ratio (ha : a ≠ 0) (b : GI) :
    ∃ g x y : GI, g ≠ 0 ∧ a = g*x ∧ b = g*y ∧ IsCoprime x y := by
  obtain ⟨x,hx⟩ := EuclideanDomain.gcd_dvd_left a b
  obtain ⟨y,hy⟩ := EuclideanDomain.gcd_dvd_right a b
  let g := EuclideanDomain.gcd a b
  have hg : g ≠ 0 := fun h => ha (hx.trans (by change g*x = 0; rw [h,zero_mul]))
  refine ⟨g,x,y,hg,hx,hy,EuclideanDomain.gcdA a b,EuclideanDomain.gcdB a b,?_⟩
  apply mul_left_cancel₀ hg
  calc
    _ = g*x*EuclideanDomain.gcdA a b + g*y*EuclideanDomain.gcdB a b := by ring
    _ = _ := by rw [← show a = g*x from hx,← show b = g*y from hy,mul_one]
                exact (EuclideanDomain.gcd_eq_gcd_ab a b).symm

variable {r s : Frame}

theorem num_left_ne (hi : index r ≠ 0) : num r.1 ≠ 0 := by
  rw [← num_zero,num_inj.ne_iff]
  exact left_ne hi

theorem common_scale (hi : index r ≠ 0) (he : num r.1 * num s.2 = num s.1 * num r.2) :
    ∃ t a b, r = scaleBy a t ∧ s = scaleBy b t ∧ IsCoprime a b := by
  obtain ⟨g,x,y,hg,hx,hy,hc⟩ := reduced_ratio (num_left_ne hi) (num s.1)
  rw [hx,hy,mul_assoc,mul_assoc] at he
  have h := mul_left_cancel₀ hg he
  obtain ⟨v,hv⟩ := hc.dvd_of_dvd_mul_left (show x ∣ y * num r.2 by
    rw [← h]; exact dvd_mul_right _ _)
  have hn : x ≠ 0 := fun hz => num_left_ne hi (hx.trans (by rw [hz,mul_zero]))
  have hw : num s.2 = y*v := by
    apply mul_left_cancel₀ hn
    rw [h,hv]
    ring
  rw [mul_comm] at hx hy
  exact ⟨(xy g,xy v),x,y,Prod.ext (num_inj hx) (num_inj hv),
    Prod.ext (num_inj hy) (num_inj hw),hc⟩

theorem scalar_inj (hi : index r ≠ 0) : Function.Injective (fun a => scaleBy a r) := by
  intro a b he
  exact mul_right_cancel₀ (num_left_ne hi) (congrArg (num ∘ Prod.fst) he)

end LatticeTriangles.Marks
end
