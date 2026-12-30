# A periodic flow separated at one time from all differentiable flows

[Read](notes/01.md) · [MO 239470](https://mathoverflow.net/questions/239470) · [Left to Solve](https://lefttosolve.com/p/mo-239470) · [Notes](notes.md)

The suspension of an involution of a topological K3 surface admits a smooth total space. Its half-time map has positive uniform distance from all positive-time maps of jointly C¹ flows, even though the topological section is smoothable.

在闭光滑五维流形上构造周期为 2 的连续流，其半单位时间映射同任意联合 C¹ 流的任意正时间映射均有统一正距离。截面同胚于 K3 曲面。

## Verification

[Lean proof guide](notes/02.md) · [PhaseObstruction.lean](PhaseObstruction.lean) · [FlowReturn.lean](FlowReturn.lean) · [Verification record](materials.json)

The written counterexample uses published topology theorems. The first Lean file proves the single-time implication and compares all possible smooth return maps up to homotopy. Its last theorem is conditional on a smooth structure, a bundle principle and an obstruction to smooth realization. The second file verifies three auxiliary formulas in the integral proof.

完整书面反例。否定答案已有 @bravehon8690 的早期记录。本稿给出截面可光滑化的例子，并加强为单个时刻的分离。Lean 已核验悬挂流、单时刻分离的条件定理、纤维同伦等价和返回映射比较。具体四维流形的构造、五维悬挂的光滑结构、光滑纤维丛原理和规范理论障碍仍由书面论证提供。
