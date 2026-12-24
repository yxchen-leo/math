module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.External.OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskPanel
public import Math.External.OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskRouting
public import Math.External.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Final
public import Math.External.OAI.NumberTheory.Transcendence.Tensor.Diagonal.GrammarStep
public import Math.External.OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostSimulate
public import Math.External.OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchFinish
public import Math.External.OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseA
public import Math.External.OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseBOutput
public import Math.External.OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorConstruction
public import Math.External.OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorMeso
public import Math.External.OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorNumeric
public import Math.External.OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorTree

@[expose] public section
/- Assembled with the same dependency chain as OpenAI's
   OAI.NumberTheory.ExtendedRiemannHypothesis.Price.TensorHeight.
   The exported conclusion used here concerns four-terminal tensors only. -/
open OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace CycleComparison

theorem openai_noCrossing : NoCrossing := by
  have panels := @HasPanelCert.assemblyStep HasNames.assemblyStep
  have compression := @PatchImpliesCompression.assemblyStep panels
    HasOpenLift.assemblyStep SparseGenus.assemblyStep HasSeparator.assemblyStep
  have meso := @HasMeso.assemblyStep Graded.Numeric.assemblyStep
  have phaseA := @CompressionImpliesPhaseA.assemblyStep SparseGenus.assemblyStep meso
  exact NoCrossing.assemblyStep Host.assemblyStep CrossingImpliesPatch.assemblyStep
    compression phaseA Recut.assemblyStep

#print axioms openai_noCrossing

end CycleComparison
