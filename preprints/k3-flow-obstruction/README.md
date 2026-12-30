# A periodic flow separated at one time from all differentiable flows

[Read](notes/01.md) · [MO 239470](https://mathoverflow.net/questions/239470) · [Left to Solve](https://lefttosolve.com/p/mo-239470) · [Notes](notes.md)

The suspension of an involution of a topological K3 surface admits a smooth total space. Its half-time map has positive uniform distance from all positive-time maps of jointly C¹ flows, even though the topological section is smoothable.

在闭光滑五维流形上构造周期为 2 的连续流，其半单位时间映射同任意联合 C¹ 流的任意正时间映射均有统一正距离。截面同胚于 K3 曲面。

## Verification

[Lean proof guide](notes/03.md) · [中文说明](notes/04.md) · [K3Reduction.lean](K3Reduction.lean) · [Verification record](materials.json)

The standalone file proves the return construction, the integral cohomology comparison and the lattice calculations. Its last theorem has two explicit external hypotheses. It was checked separately on Lean 4.33.1 and 4.35.0, with axiom audits of all 118 named theorems. The earlier files are separate snapshots. Compile each independently, since declarations overlap.

完整书面反例。否定答案已有 @bravehon8690 的早期记录。本稿给出截面可光滑化的例子，并加强为单个时刻的分离。Lean 已核验返回微分同胚的直接构造、截面同伦比较、二阶整系数上同调、交叉配对转移和格上的计算。具体对合及其悬挂的光滑化、四维流形族不等式及所需比较定理尚未形式化。最后一条定理为条件反证。
