module

-- Math collection. Rebased project imports. See notices/sources.json.
public import Math.NumberTheory.OEISA279609.Indexed
public import Math.NumberTheory.OEISA279609.TableAudit

/-!
Reconstruct the input list from the proved ordering of prime layers,
then evaluate the mathematical sequence at these inputs. No values from the
published data table are assumed in the proof of the mathematical sequence.

Index 0 is the first CA integer. The displayed OEIS labels start at 2.
-/
@[expose] public section
namespace IndexAudit
open A279609Converse A279609Enumeration A279609StepProof A279609Trace
open A279609Finite A279609Product A279609Numbers HarmonicAudit
open OMA.S_oeis_a279609
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

theorem advance {i x y : ℕ} (hi : c i = x) (h : Next x y) : c (i+1) = y := by
  have hx : x < c (i+1) := hi ▸ increasing (Nat.lt_succ_self i)
  obtain ⟨j,hj⟩ := onto h.2.1
  have hxy : c i < c j := by rw [hi,hj];exact h.2.2.1
  have u : c (i+1) ≤ y := hj ▸ increasing.monotone (Nat.succ_le_of_lt (increasing.lt_iff_lt.mp hxy))
  exact u.eq_or_lt.resolve_right (fun hlt => h.2.2.2 _ hx hlt (member _))

def reads (j : ℕ) : List ℕ → Prop
  | [] => True
  | x::xs => c j = x ∧ reads (j+1) xs
def entries (j : ℕ) : ℕ → List ℤ
  | 0 => []
  | m+1 => a j :: entries (j+1) m
def products (u : ℕ) : List ℕ → List ℕ
  | [] => [u]
  | p::ps => u :: products (u*p) ps

theorem firstProducts (ps tail : List ℕ) {u j : ℕ} {t : ℝ} (hj : c j = u)
    (hu : Reached u t) (ho : Ordered u t (ps ++ tail)) (hs : Steps u (ps ++ tail)) :
    reads j (products u ps) := by
  induction ps generalizing u j t with
  | nil => exact ⟨hj,True.intro⟩
  | cons p ps ih =>
    rw [List.cons_append] at ho hs
    have step := advance_reached maximizers hu ho hs
    exact ⟨hj,ih (advance hj step.1) step.2 ho.2 hs.2.2⟩

theorem calcList (xs : List ℕ) {j : ℕ} (h : reads j xs) :
    entries j xs.length = xs.map F := by
  induction xs generalizing j with
  | nil => rfl
  | cons x xs ih =>
    rw [reads] at h
    rw [List.length_cons, entries, List.map_cons, a_eq,h.1,ih h.2]

def inputs : List ℕ :=
  [2,6,12,60,120,360,2520,5040,55440,720720,1441440,4324320,21621600,367567200,
   6983776800,160626866400,321253732800,9316358251200,288807105787200,
   2021649740510400,6064949221531200,224403121196654400]

theorem actualInputs : reads 0 inputs := by
  let ps : List ℕ := [3,2,5,2,3,7,2,11,13,2,3,5,17,19,23,2,29,31,7,3,37]
  have hu := start_two maximizers (below order steps)
  have ho := order
  have hs := steps
  rw [show multipliers = ps ++ multipliers.drop 21 from rfl] at ho hs
  exact firstProducts ps _ start hu ho hs

theorem rank14 : c 13 = 367567200 := by
  have t := actualInputs
  exact t.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem termAt14 : a 13 = 81053642 := by rw [a_eq,rank14,term14]

theorem first22 :
    entries 0 22 =
    [0,0,0,2,6,34,207,492,9051,143828,306310,963859,5155084,81053642,
     1334916535,29106963160,58655170483,1817552074193,56466291676347,
     376943534112429,1144452310131356,41803530162253946] := by
  obtain ⟨a1,a2,a3,a4,a5,a6⟩ := initial_floors
  have t := calcList inputs actualInputs
  simp only [inputs,List.map_cons,List.map_nil,a1,a2,a3,a4,a5,a6,
    term7,term8,term9,term10,term11,term12,term13,term14,term15,term16,term17,term18,
    term19,term20,term21,term22] at t
  exact t

theorem entries_get (j m i : ℕ) (hi : i < m) :
    ((entries j m)[i]?).getD 0 = a (j + i) := by
  induction m generalizing i j with
  | zero => omega
  | succ m ih =>
    cases i with
    | zero => simp [entries]
    | succ i =>
      rw [entries, List.getElem?_cons_succ, ih (j+1) i (by omega)]
      exact congrArg a (by omega)

end
end IndexAudit

#print axioms IndexAudit.actualInputs
#print axioms IndexAudit.rank14
#print axioms IndexAudit.termAt14
#print axioms IndexAudit.first22
#print axioms IndexAudit.entries_get
