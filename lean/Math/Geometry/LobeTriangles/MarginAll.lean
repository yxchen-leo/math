module

public import Math.Geometry.LobeTriangles.MarginGroups
public import Math.Geometry.LobeTriangles.MarginFirst
public import Math.Geometry.LobeTriangles.MarginSecond
public import Math.Geometry.LobeTriangles.MarginThird

/-!
# Assembly of all blocks with both endpoint roots and an interior apex

Each kernel computation reads a single previously verified block.
The bound is a strict inequality on the corresponding real values.
-/

@[expose] public section
noncomputable section
namespace Lobe.Dual.Survey.Inventory
open Real

set_option maxRecDepth 10000
set_option maxHeartbeats 800000

private theorem batches_eq : group110 =
    (batch19 ++
     (batch25 ++ (batch31 ++ (batch37 ++ (batch43 ++
     (batch49 ++ (batch55 ++ (batch61 ++ (batch67 ++
     (batch73 ++ (batch79 ++ (batch85 ++ (batch91 ++
     (batch97 ++ (batch103 ++ (batch109 ++ (batch115 ++
     (batch121 ++ (batch127 ++ (batch133 ++ batch139)))))))))))))))))))) := by
  rfl

theorem bounds110 : ∀ a ∈ group110, blockMargins a := by
  rw [batches_eq]
  apply table_sound
  exact
    (append_tests test19
     (append_tests test25
      (append_tests test31
       (append_tests test37
        (append_tests test43
         (append_tests test49
          (append_tests test55
           (append_tests test61
            (append_tests test67
             (append_tests test73
              (append_tests test79
               (append_tests test85
                (append_tests test91
                 (append_tests test97
                  (append_tests test103
                   (append_tests test109
                    (append_tests test115
                     (append_tests test121
                      (append_tests test127
                       (append_tests test133 test139))))))))))))))))))))

end Lobe.Dual.Survey.Inventory
end
