module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Combinatorics.DyadicFourCycles.CycleLower
public import Math.External.OAI.NumberTheory.Transcendence.Tensor.Robust.Spec
public import Math.External.OAI.NumberTheory.Transcendence.Tensor.Price.Sums
public import Math.External.OAI.NumberTheory.Transcendence.Tensor.Price.Width

@[expose] public section
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Tensor.Diagonal
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open ArithmeticProofFramework Filter
noncomputable section
namespace CycleComparison.Diamond

/-- The four terminals in their cyclic order, on the two coordinate axes. -/
def a : Plane := !₂[1,0]
def b : Plane := !₂[0,1]
def c : Plane := !₂[-1,0]
def d : Plane := !₂[0,-1]

abbrev X := (Fin 2 × Fin 2) × (Fin 2 × Fin 2)
abbrev I (n : ℕ) := Fin n → X
abbrev L := (Layout.wire a c (Fin 2)).prod (Layout.wire b d (Fin 2))
abbrev Y : X → ℂ := tmul (wire (Fin 2) ℂ) (wire (Fin 2) ℂ)

lemma metric : dist a b = Real.sqrt 2 ∧ dist b c = Real.sqrt 2 ∧
    dist c d = Real.sqrt 2 ∧ dist d a = Real.sqrt 2 ∧
    dist a c = 2 ∧ dist b d = 2 ∧ dist a 0 = 1 ∧
    dist b 0 = 1 ∧ dist c 0 = 1 ∧ dist d 0 = 1 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals rw [EuclideanSpace.dist_eq]
  all_goals apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
  all_goals norm_num [a,b,c,d,Fin.sum_univ_two,Real.dist_eq,Real.sq_sqrt]

theorem target : IsTarget L Y 4 := by
  obtain ⟨_,_,_,_,h,k,_⟩ := metric
  have one : bits (Fin 2) = 1 := by norm_num [bits_eq]
  have ht := (IsTarget.wire a c (Fin 2)).prod (IsTarget.wire b d (Fin 2))
  rw [h,k,one, mul_one, show (2+2:ℝ) = 4 by norm_num] at ht
  exact ht

lemma width (n : ℕ) : Width (L.pow n).supp (2 * Real.sqrt 2) := by
  obtain ⟨u,v,w,z,_⟩ := metric
  have hw := width_quad a b c d
  rw [u,v,w,z,show (Real.sqrt 2 + Real.sqrt 2 + Real.sqrt 2 + Real.sqrt 2)/2 =
    2 * Real.sqrt 2 by ring] at hw
  apply hw.subset
  refine (L.supp_pow n).trans ?_
  rintro s ⟨x,y,h⟩
  by_contra hnot
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at hnot
  exact h ⟨⟨fun e => (hnot.1 e).elim, fun e => (hnot.2.2.1 e).elim⟩,
    ⟨fun e => (hnot.2.1 e).elim, fun e => (hnot.2.2.2 e).elim⟩⟩

variable {n : ℕ}
def enc (n : ℕ) : (Fin n → Fin 2) ≃ Label n :=
  Fintype.equivOfCardEq (by simp [Label])

def x0 (x : I n) : Label n := enc n fun i => (x i).1.1
def x1 (x : I n) : Label n := enc n fun i => (x i).2.1
def x2 (x : I n) : Label n := enc n fun i => (x i).1.2
def x3 (x : I n) : Label n := enc n fun i => (x i).2.2

lemma at0 : (L.pow n).At a x0 :=
  fun _ _ h => congrArg (enc n) (funext fun i => (h i).1.1 rfl)
lemma at1 : (L.pow n).At b x1 :=
  fun _ _ h => congrArg (enc n) (funext fun i => (h i).2.1 rfl)
lemma at2 : (L.pow n).At c x2 :=
  fun _ _ h => congrArg (enc n) (funext fun i => (h i).1.2 rfl)
lemma at3 : (L.pow n).At d x3 :=
  fun _ _ h => congrArg (enc n) (funext fun i => (h i).2.2 rfl)

lemma bitsLabel (n : ℕ) : bits (Label n) = n := by
  have one : bits (Fin 2) = 1 := by norm_num [bits_eq]
  rw [← bits_congr (enc n), bits_fun, one, mul_one, Nat.card_fin]

lemma cardI (n : ℕ) : (Fintype.card (I n) : ℝ) = 2^(4*n) := by
  simp only [I,X,Fintype.card_fun,Fintype.card_fin,Fintype.card_prod,Nat.cast_pow,
    Nat.cast_mul,Nat.cast_ofNat,pow_mul]
  norm_num

/-- The four complete external labels determine the input to the power. -/
lemma labels_inj : Function.Injective
    (fun x : I n => ((x0 x,x1 x),(x2 x,x3 x))) := by
  intro x y h
  simp only [Prod.mk.injEq,x0,x1,x2,x3,Equiv.apply_eq_iff_eq] at h
  funext i
  exact Prod.ext (Prod.ext (congrFun h.1.1 i) (congrFun h.2.1 i))
    (Prod.ext (congrFun h.1.2 i) (congrFun h.2.2 i))

/-- Sending all four legs to the common midpoint costs precisely the target price. -/
lemma any_price (T : I n → ℂ) : TP (L.pow n) T (4*n) := by
  obtain ⟨_,_,_,_,_,_,u,v,w,z⟩ := metric
  have h := (((at0.band_send 0).prod (at1.band_send 0)).prod
      ((at2.band_send 0).prod (at3.band_send 0))).tp_any labels_inj T
  rw [u,v,w,z,bitsLabel] at h
  exact h.mono (by linarith)

lemma Y_eq (x : I n) : tpow Y n x =
    Complex.ofReal (if x0 x = x2 x ∧ x1 x = x3 x then 1 else 0) := by
  simp only [tpow_apply,Y,tmul_apply,wire,x0,x1,x2,x3,Equiv.apply_eq_iff_eq,funext_iff]
  split
  · next h =>
      rw [Complex.ofReal_one]
      exact Finset.prod_eq_one fun i _ => by rw [ite_eq_left (h.1 i), ite_eq_left (h.2 i), one_mul]
  · next h =>
      change _ = (0:ℂ)
      rcases not_and_or.mp h with h|h
      · obtain ⟨i,hi⟩ := not_forall.mp h
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [ite_eq_right hi, zero_mul])
      · obtain ⟨i,hi⟩ := not_forall.mp h
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [ite_eq_right hi, mul_zero])

end CycleComparison.Diamond
end
