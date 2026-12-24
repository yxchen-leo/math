module

public import Math.Geometry.LobeTriangles.CoverMargins

/-!
# The seven smaller parameter groups

Each kernel computation reads a single previously verified block.
The bound is a strict inequality on the corresponding real values.
-/

@[expose] public section
noncomputable section
namespace Lobe.Dual.Survey.Inventory
open Real

set_option maxRecDepth 10000
set_option maxHeartbeats 80000000

private theorem margin0 : blockTest (collect block0) := by decide +kernel

theorem bounds000 : ∀ a ∈ group000, blockMargins a := by
  apply table_sound
  exact (cons_test margin0 empty_test)

private theorem margin1 : blockTest (collect block1) := by decide +kernel

theorem bounds001 : ∀ a ∈ group001, blockMargins a := by
  apply table_sound
  exact (cons_test margin1 empty_test)

private theorem margin2 : blockTest (collect block2) := by decide +kernel
private theorem margin3 : blockTest (collect block3) := by decide +kernel
private theorem margin4 : blockTest (collect block4) := by decide +kernel
private theorem margin5 : blockTest (collect block5) := by decide +kernel
private theorem margin6 : blockTest (collect block6) := by decide +kernel

theorem bounds100 : ∀ a ∈ group100, blockMargins a := by
  apply table_sound
  exact (cons_test margin2 (cons_test margin3 (cons_test margin4 (cons_test margin5 (cons_test margin6 empty_test)))))

private theorem margin7 : blockTest (collect block7) := by decide +kernel

theorem bounds101 : ∀ a ∈ group101, blockMargins a := by
  apply table_sound
  exact (cons_test margin7 empty_test)

private theorem margin8 : blockTest (collect block8) := by decide +kernel
private theorem margin9 : blockTest (collect block9) := by decide +kernel
private theorem margin10 : blockTest (collect block10) := by decide +kernel
private theorem margin11 : blockTest (collect block11) := by decide +kernel
private theorem margin12 : blockTest (collect block12) := by decide +kernel
private theorem margin13 : blockTest (collect block13) := by decide +kernel
private theorem margin14 : blockTest (collect block14) := by decide +kernel
private theorem margin15 : blockTest (collect block15) := by decide +kernel
private theorem margin16 : blockTest (collect block16) := by decide +kernel
private theorem margin17 : blockTest (collect block17) := by decide +kernel

theorem bounds010 : ∀ a ∈ group010, blockMargins a := by
  apply table_sound
  exact (cons_test margin8 (cons_test margin9 (cons_test margin10 (cons_test margin11 (cons_test margin12 (cons_test margin13 (cons_test margin14 (cons_test margin15 (cons_test margin16 (cons_test margin17 empty_test))))))))))

private theorem margin18 : blockTest (collect block18) := by decide +kernel

theorem bounds011 : ∀ a ∈ group011, blockMargins a := by
  apply table_sound
  exact (cons_test margin18 empty_test)

private theorem margin141 : blockTest (collect block141) := by decide +kernel
private theorem margin142 : blockTest (collect block142) := by decide +kernel

theorem bounds111 : ∀ a ∈ group111, blockMargins a := by
  apply table_sound
  exact (cons_test margin141 (cons_test margin142 empty_test))

end Lobe.Dual.Survey.Inventory
end
