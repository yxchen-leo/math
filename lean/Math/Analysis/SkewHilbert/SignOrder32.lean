module

public import Math.Analysis.SkewHilbert.SignRecursion

/-! # Exact sign tests for order 32 -/
@[expose] public section
namespace HilbertEdge.FiniteSigns

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem below32 :
    test 31 7220177644680000000
      20908466053745929659 false = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem above32 :
    test 31 1805044411170000000000
      5227116513616986855867 true = true := by
  decide +kernel

end HilbertEdge.FiniteSigns
