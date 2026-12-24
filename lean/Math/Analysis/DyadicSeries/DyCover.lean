module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.Analysis.DyadicSeries.DyEnclose

/-!
# The 173 Hermite intervals

The subdivision below uses exactly the bisections of the integer
calculation in Section 5. Its shape suffices to describe all the
endpoints. Lean checks the entire cover using its own rounding rules.
-/

@[expose] public section
noncomputable section
open Real Filter Finset Topology MeasureTheory
namespace MO94143.Dyadic.Correction

variable {x y : ℝ} {s k : ℕ}

open Bounds

inductive Partition
  | terminal
  | pair (left right : Partition)

open _root_.MO94143.Dyadic.Correction.Partition

def leaves : Partition → ℕ
  | terminal => 1
  | pair l r => leaves l + leaves r

def depth : Partition → ℕ
  | terminal => 0
  | pair l r => max (depth l) (depth r)+1

def accept : Partition → V → V → Bool
  | terminal, a, b => coefficientTest leftEnd rightEnd a b
  | pair l r, a, b =>
    let m := (a+b)/2
    accept l a m && accept r m b

theorem accept_sound (t : Partition) {a b : V}
    (ha : 1 ≤ a.v) (hb : b.v ≤ 2) (hab : a.v < b.v)
    (h : accept t a b) (hx : x ∈ Set.Icc a.v b.v) :
    leftEnd.v < F x ∧ F x < rightEnd.v := by
  induction t generalizing a b with
  | terminal => exact coefficient_test ha hb hab h hx
  | pair l r hl hr =>
    rw [accept,Bool.and_eq_true] at h
    let m := (a+b)/2
    have hm : m.v = (a.v+b.v)/2 := by
      rw [show m = (a+b)/2 by rfl,V.div_v,V.add_v,
        show (2:V).v = 2 by change (↑(2:ℕ):ℝ)=2;norm_num]
    have h₀ : a.v < m.v := by linarith only [hab,hm]
    have h₁ : m.v < b.v := by linarith only [hab,hm]
    rcases le_total x m.v with hx'|hx'
    · exact hl ha (h₁.le.trans hb) h₀ h.1 ⟨hx.1,hx'⟩
    · exact hr (ha.trans h₀.le) hb h₁ h.2 ⟨hx',hx.2⟩

def subdivision : Partition :=
  (pair (pair (pair (pair (pair (pair terminal terminal) (pair terminal (pair terminal terminal))) (pair
    (pair (pair terminal terminal) (pair terminal terminal)) (pair (pair terminal terminal) (pair terminal terminal))))
    (pair (pair (pair (pair (pair terminal terminal) (pair terminal terminal)) (pair (pair terminal terminal)
    (pair terminal (pair terminal terminal)))) (pair (pair (pair (pair (pair terminal terminal) (pair (pair
    terminal (pair terminal (pair terminal (pair terminal terminal)))) (pair (pair (pair (pair (pair (pair
    (pair (pair terminal (pair (pair (pair (pair terminal (pair terminal (pair (pair terminal (pair (pair
    terminal terminal) terminal)) terminal))) terminal) terminal) terminal)) terminal) terminal) terminal) terminal) terminal) terminal)
    terminal))) (pair (pair terminal terminal) terminal)) (pair (pair terminal terminal) terminal)) (pair (pair terminal
    terminal) (pair terminal terminal)))) (pair (pair (pair terminal terminal) (pair terminal terminal)) (pair (pair
    terminal terminal) (pair terminal terminal))))) (pair (pair (pair (pair (pair terminal terminal) (pair terminal
    terminal)) (pair terminal terminal)) (pair (pair terminal terminal) (pair terminal terminal))) (pair (pair (pair
    terminal terminal) (pair terminal terminal)) (pair (pair terminal terminal) (pair terminal (pair terminal terminal))))))
    (pair (pair (pair (pair (pair (pair terminal terminal) (pair terminal terminal)) (pair (pair terminal
    terminal) (pair terminal terminal))) (pair (pair (pair terminal terminal) (pair terminal terminal)) (pair (pair
    (pair terminal terminal) (pair terminal terminal)) (pair (pair terminal terminal) (pair terminal terminal))))) (pair
    (pair (pair (pair (pair terminal (pair terminal terminal)) (pair (pair terminal terminal) (pair (pair terminal
    terminal) (pair (pair terminal (pair (pair terminal (pair (pair terminal (pair terminal (pair (pair terminal
    (pair terminal (pair (pair (pair (pair (pair (pair (pair terminal terminal) terminal) terminal) terminal)
    terminal) terminal) terminal))) terminal))) terminal)) terminal)) (pair terminal terminal))))) (pair (pair (pair (pair
    terminal terminal) terminal) (pair terminal terminal)) (pair (pair terminal terminal) terminal))) (pair (pair (pair
    terminal terminal) (pair terminal terminal)) (pair (pair terminal terminal) terminal))) (pair (pair (pair terminal
    terminal) (pair terminal terminal)) (pair (pair terminal terminal) (pair terminal terminal))))) (pair (pair (pair
    (pair (pair terminal terminal) (pair terminal terminal)) (pair (pair terminal terminal) (pair terminal terminal)))
    (pair (pair terminal terminal) (pair terminal terminal))) (pair (pair (pair terminal terminal) (pair terminal
    terminal)) (pair (pair terminal terminal) (pair terminal terminal))))))

set_option maxRecDepth 16000 in
theorem subdivision_size : leaves subdivision = 173 ∧ depth subdivision = 27 := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem subdivision_ok : accept subdivision 1 2 := by decide +kernel

theorem hermite_range (hx : x ∈ Set.Icc (1:ℝ) 2) :
    62949466975834344088/10^20 < F x ∧ F x < 62951249321033706247/10^20 := by
  have h : (2:V).v = 2 := by change (↑(2:ℕ):ℝ)=2;norm_num
  have h' := accept_sound subdivision (a:=1) (b:=2) (by rw [V.one_v]) (by rw [h])
    (by rw [V.one_v,h];norm_num) subdivision_ok (x:=x) (by rw [V.one_v,h];exact hx)
  norm_num only [leftEnd,rightEnd,dec_val,Nat.cast_ofNat] at h' ⊢
  exact h'
end MO94143.Dyadic.Correction
