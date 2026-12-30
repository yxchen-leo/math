# A periodic flow separated at one time from all differentiable flows

[Read](notes/01.md) · [MO 239470](https://mathoverflow.net/questions/239470) · [Left to Solve](https://lefttosolve.com/p/mo-239470) · [Notes](notes.md)

The suspension of an involution of a topological K3 surface admits a smooth total space. Its half-time map has positive uniform distance from all positive-time maps of jointly C¹ flows, even though the topological section is smoothable.

在闭光滑五维流形上构造周期为 2 的连续流，其半单位时间映射同任意联合 C¹ 流的任意正时间映射均有统一正距离。截面同胚于 K3 曲面。

## Verification

[FlowReturn.lean](FlowReturn.lean) verifies the derivative of a moving integral, the displacement cocycle formula and the metric separation lemma in Lean 4.33.1 and 4.35.0. See [the local check record](materials.json) for the source digest, versions and axioms. The construction, smoothing and gauge theory are written arguments.

完整书面反例。题目的否定答案已有 @bravehon8690 的早期记录。本稿另用可光滑化截面上的单值变换，并加强为单个时刻的分离。Lean 只核验积分公式和度量推论。

