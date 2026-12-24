module

public import Math.Analysis.SkewHilbert.SignRecursion

/-! # Exact sign tests for order 8 -/
@[expose] public section
namespace HilbertEdge.FiniteSigns

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem below8 :
    test 7 210000000000
      494401607007 false = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem above8 :
    test 7 52500000000
      123600401757 true = true := by
  decide +kernel

end HilbertEdge.FiniteSigns
