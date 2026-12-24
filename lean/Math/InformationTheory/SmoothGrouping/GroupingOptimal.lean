module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.InformationTheory.SmoothGrouping.GroupingEntropy

@[expose] public section
open Finset
namespace EntropyGrouping
variable {B : ℕ} {ρ ε c : ℝ}

theorem entropy_iff_smooth (hr : 0 < ρ) (he : 0 ≤ ε) (he' : ε < 1) :
    EntropyWorks B ρ ε c ↔ SmoothWorks B (1+ρ) (1-ε) c := by
  unfold EntropyWorks SmoothWorks
  refine forall_congr' fun n => forall_congr' fun _ => forall_congr' fun p =>
    forall_congr' fun hp => forall_congr' fun ho => forall_congr' fun hm => ?_
  have hm' : (∑ i, rows p i) = 1 := (sum_cells p).trans hm
  have hp' (i) : 0 ≤ rows p i := sum_nonneg (fun j _ => hp _)
  rw [exponentiate_entropy hr hp' (rows_antitone ho) hm' he he',
    exponentiate_entropy hr hp ho hm he he']

theorem entropy_least (hB : 0 < B) (hr : 0 < ρ) (he : 0 ≤ ε) (he' : ε < 1) :
    IsLeast {c : ℝ | EntropyWorks B ρ ε c} (constantOf (1+ρ) (factor B (1+ρ))) := by
  have same : {c : ℝ | EntropyWorks B ρ ε c} = {c : ℝ | SmoothWorks B (1+ρ) (1-ε) c} := by
    ext c
    exact entropy_iff_smooth hr he he'
  rw [same]
  exact smooth_least_coefficient hB (by linarith) (by linarith) (by linarith)

end EntropyGrouping
