module

public import Math.Analysis.SkewHilbert.SignRows

/-! # Transport of the checked integer divisions to the Toeplitz form -/

@[expose] public section
noncomputable section
namespace HilbertEdge.FiniteSigns
open Matrix Complex
open scoped ComplexConjugate

variable {n D L : ℕ}

theorem embed_mix (e : ℤ) (b v w : G) :
    embed (mix e b v w) = (e:ℂ)*embed v - embed b * conj (embed w) := by
  simp only [mix, embed,Int.cast_mul,Int.cast_sub,Int.cast_add,map_add,map_mul,
    map_intCast,conj_I]
  linear_combination - (b.2:ℂ)*w.2 * I_sq

theorem embed_next (e : ℤ) (b : G) :
    ((nextMinor e b:ℤ):ℂ) = (e:ℂ)*e - embed b * conj (embed b) := by
  simp only [nextMinor,embed,Int.cast_mul,Int.cast_sub,map_add,map_mul,map_intCast,conj_I]
  linear_combination - (b.2:ℂ)*b.2 * I_sq

theorem vector_step {d e : ℤ} {b : G} {l : List G} (hl : l.length = n)
    (hv : (combine e b l).all (exactAt d) = true) :
    (d:ℂ) • vector ((combine e b l).map (quot d)) (n+1) =
      (e:ℂ) • vector ((0,0)::l) (n+1) -
        embed b • mirror (vector ((0,0)::l) (n+1)) := by
  funext i
  let u : List G := (0,0)::l
  have hu : u.length = n+1 := by simp [u,hl]
  have hw : (l.reverse ++ [(0,0)]).length = n+1 := by simp [hl]
  have hn : (combine e b l).length = n+1 := by simp [combine,hl]
  have ht : i.val < (combine e b l).length := by rw [hn]; exact i.isLt
  have hz := (List.all_eq_true.mp hv) (combine e b l)[i.val] (List.getElem_mem ht)
  have eq : (d:ℂ)*embed (quot d (digit (combine e b l) i.val)) =
      embed (digit (combine e b l) i.val) := by
    let z := (combine e b l)[i.val]
    have h1 : z.1 = d*(quot d z).1 ∧ z.2 = d*(quot d z).2 := by
      simpa only [exactAt,Bool.and_eq_true,beq_iff_eq] using hz
    have he : (d:ℂ)*(quot d z).1 = z.1 := by exact_mod_cast h1.1.symm
    have hf : (d:ℂ)*(quot d z).2 = z.2 := by exact_mod_cast h1.2.symm
    rw [digit,List.getElem?_eq_getElem ht]
    change (d:ℂ) * embed (quot d z) = embed z
    rw [embed,embed,mul_add,← mul_assoc,he,hf]
  have du : i.val < u.length := by rw [hu]; exact i.isLt
  have dw : i.val < (l.reverse ++ [(0,0)]).length := by rw [hw];exact i.isLt
  have elem : digit (combine e b l) i.val =
      mix e b (digit u i.val) (digit u i.rev.val) := by
    rw [← zrev u hu i]
    have hrev : u.reverse = l.reverse ++ [(0,0)] := by simp [u]
    rw [hrev]
    unfold digit
    change (List.zipWith (mix e b) u (l.reverse ++ [(0,0)]))[i.val]?.getD (0,0) = _
    rw [List.getElem?_zipWith,List.getElem?_eq_getElem du,List.getElem?_eq_getElem dw]
    rfl
  have dg : digit ((combine e b l).map (quot d)) i.val =
      quot d (digit (combine e b l) i.val) := by
    simp only [digit,List.getElem?_map,List.getElem?_eq_getElem ht]
    rfl
  simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul,mirror,vector]
  rw [dg,eq,elem,embed_mix]

end HilbertEdge.FiniteSigns
end
