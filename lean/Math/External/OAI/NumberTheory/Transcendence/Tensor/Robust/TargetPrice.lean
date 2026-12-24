module

-- Math collection. Rebased project imports. Retained the source library’s autoImplicit setting in the file. See notices/sources.json.

public import Math.External.OAI.NumberTheory.Transcendence.Tensor.Robust.Spec
import Math.External.OAI.NumberTheory.Transcendence.Tensor.Price.Width

set_option autoImplicit false

/-! Targets trivially have the nominal price, by the price rules. -/

public section
namespace OAI.NumberTheory.Transcendence.Tensor

theorem IsTarget.tp {X : Type} {L : Layout Plane X} {Y : X → ℂ} {w : ℝ}
    (h : IsTarget L Y w) : TP L Y w := by
  induction h with
  | wire => exact tp_wire _ _ _
  | triple => exact tp_triple _ _ _ _
  | prod h₁ h₂ i₁ i₂ =>
    have := h₁.finite
    have := h₂.finite
    exact i₁.tmul i₂
  | pi h ih =>
    have := fun i => (h i).finite
    exact TP.tpi ih
  | reindex h e he hU ih =>
    have := h.finite
    exact (ih.pull (f := e) (fun _ _ _ => (he ..).mp)).congr fun _ => (hU _).symm

end OAI.NumberTheory.Transcendence.Tensor
