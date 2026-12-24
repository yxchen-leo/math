module

public import Math.Analysis.SkewHilbert.SignRecursion

/-! # Exact sign tests for order 64 -/
@[expose] public section
namespace HilbertEdge.FiniteSigns

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem below64 :
    test 63 1847292006410659792986502500000000
      5556754830973326938218067890260177 false = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem above64 :
    test 63 7389168025642639171946010000000000
      22227019324632224555436535478235309 true = true := by
  decide +kernel

end HilbertEdge.FiniteSigns
