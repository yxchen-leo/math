# 单个时间映射与四维截面

[成果范围](README.md) · [Lean 导入入口](../../lean/Math/Progress/Topology/K3FlowObstruction.lean) · [条件反证及完整假设](../../lean/Math/Support/Topology/K3FlowObstruction/CriticalApplication.lean) · [Left to Solve](https://lefttosolve.com/p/mo-239470)

第一篇用外部定理给出书面反例。光滑代表元已在 Lean 中构造。以下各条路线的整题结论仍有未证明的几何输入。

| 阅读顺序 | English | 中文 | 主要内容 |
| --- | --- | --- | --- |
| 1 | [Written counterexample](notes/01.md) | | 取可光滑化的截面，得到单个时刻的分离。 |
| 2 | [Circle phases and fiber comparisons](notes/02.md) | | 相位和纤维比较的早期版本。 |
| 3 | [One time map and the intersection form](notes/03.md) | [返回映射与整系数配对](notes/04.md) | 构造 C¹ 返回映射，传递单值作用与交叉型。 |
| 4 | [Relative spheres and spinors](notes/05.md) | [相对球面与旋量](notes/06.md) | 从有限维零点到 Fredholm 指标和能量界。 |
| 5 | [A smooth representative](notes/07.md) | [光滑截面与光滑返回映射](notes/08.md) | 消除截面和代表元的光滑性缺口。 |
| 6 | [Comparing spin and form traces](notes/09.md) | [旋量和形式的热迹比较](notes/10.md) | 两个指标符号的冲突，以及证明仍需的几何数据。 |
| 7 | [Heat kernels with a moving centre](notes/11.md) | [移动中心的局部热核](notes/12.md) | 正规坐标、核的初值极限、余项与对角系数。 |
| 8 | [One domain and bounded curvature](notes/13.md) | [同一定义域与有界曲率](notes/14.md) | 约化逆的谱配对与临界指数下的能量估计。 |

最新的正定旋量路线与首篇的 K3 对合路线使用不同的截面。两项待证假设详见 [CriticalInput 及其应用](../../lean/Math/Support/Topology/K3FlowObstruction/CriticalApplication.lean)。此前的热核版本见 [HeatInput](../../lean/Math/Support/Topology/K3FlowObstruction/HeatApplication.lean)。
