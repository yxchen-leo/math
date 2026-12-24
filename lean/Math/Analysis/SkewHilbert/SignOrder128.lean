module

public import Math.Analysis.SkewHilbert.SignRecursion

/-! # Exact sign tests for order 128 -/
@[expose] public section
namespace HilbertEdge.FiniteSigns

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem below128 :
    test 127 417304877843669111856367162638757391954339771501533500000000
      1281040455022228158913278016552876982192460327842974949733711 false = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem above128 :
    test 127 8346097556873382237127343252775147839086795430030670000000000
      25620809101279172933952898554770273969126721340768178537677287 true = true := by
  decide +kernel

end HilbertEdge.FiniteSigns
