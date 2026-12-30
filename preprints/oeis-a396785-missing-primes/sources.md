# A396785 的代码和复核方法

## 选择复核范围

[原题](https://oeis.org/A396785) 问集合是否无限。[完整证明](notes/01.md) 还给出最小后继、无遗漏枚举和级数的收敛范围。[边界核对](notes/02.md) 解释题面与原始递推的对应。

| 核对内容 | 文件与适用环境 |
| --- | --- |
| 已合并的无穷性证明 | [平台题面](https://github.com/lefttosolve2/open-math-agents/blob/b2cf4b7c1c159aa7f17e7a892832dfd81b4f7642/statements/oeis-a396785.lean)和[原始提交](https://github.com/lefttosolve2/open-math-agents/blob/b2cf4b7c1c159aa7f17e7a892832dfd81b4f7642/proofs/oeis-a396785.lean)，Lean 4.33.1 |
| 便于单独复算的版本 | [源码包](lean-sources.zip)中的 `MissingPrimes.lean` 和 `Consequences.lean`，Lean 4.33.1 |
| 本库的可导入证明 | [Main.lean](../../lean/Math/NumberTheory/OEISA396785/Main.lean) 和下表各模块，Lean 4.35.0 |
| 有限计算与示例 | [有限检查程序](computation/finite_checks.py) 使用 Python 标准库，[命令行入口](computation/Next.lean) 使用本库已证明的 Lean 函数 |

[PR #416684](https://github.com/lefttosolve2/open-math-agents/pull/416684) 在 2026 年 12 月 30 日合并。[上游检查](https://github.com/lefttosolve2/open-math-agents/actions/runs/52843251759/job/163581976666) 接受的是直接导入题面、以 `OMA.solution` 为目标的无穷性证明。源码包中 `proofs/oeis-a396785.lean` 的 SHA-256 为 `c235e037491e0daed4a03c4992b4810cb257c15ca6968f23f85810e1913e7174`。单独复核该文件需要上游的 `OMAStatements.S_oeis_a396785` 环境。

## 本库的 Lean 4.35.0 证明

本库使用 [Lean 版本文件](../../lean/lean-toolchain) 和 [Lake 锁文件](../../lean/lake-manifest.json) 固定依赖。Mathlib 版本为 `56a005855ea17e0b0958f73ec801ae140b0a1679`。从仓库根目录运行以下命令。

```sh
cd lean
lake build Math.NumberTheory.OEISA396785.Main ComparatorChallenges.OEISA396785
lake env lean --run ../preprints/oeis-a396785-missing-primes/computation/Next.lean 0 17 103 211 499
lake env lean --run ../preprints/oeis-a396785-missing-primes/computation/Next.lean --test 0 1 2 4 13 17 37 103 211 499
cd ..
```

[后继输出](computation/next.txt) 从零开始，依次得到 $17,103,211,499,691$。[成员测试](computation/test.txt) 包括零、一、合数和两种素数。输入可换成任意自然数。搜索最小成员时，对每个候选素数 $p$ 至多计算到 $p(6p-2)$。相邻成员的间距没有给出实用上界。

| 证明部分 | 可导入模块 |
| --- | --- |
| 递推、成员判定和平方界 | [Recurrence](../../lean/Math/NumberTheory/OEISA396785/Recurrence.lean) |
| 剩余类、前驱约束和有限排除 | [Predecessors](../../lean/Math/NumberTheory/OEISA396785/Predecessors.lean) |
| 记录的选择、计数和模数增长 | [Records](../../lean/Math/NumberTheory/OEISA396785/Records.lean) |
| 命中权重上界及无穷性 | [Infinitude](../../lean/Math/NumberTheory/OEISA396785/Infinitude.lean) |
| 最小后继、遍历、奇半素数和倒数和 | [Main](../../lean/Math/NumberTheory/OEISA396785/Main.lean) |
| 约数个数的幂次界 | [DivisorPower](../../lean/Math/Library/NumberTheory/DivisorPower.lean) |
| 等差数列上的素数权重 | [PrimeClassWeights](../../lean/Math/Library/NumberTheory/PrimeClassWeights.lean) |

在另一个 Lean 文件中可以直接使用以下声明。

```lean
import Math.NumberTheory.OEISA396785.Main

#check OEISA396785.member_correct
#check OEISA396785.nextMember_spec
#check OEISA396785.term_all
#print axioms OEISA396785.infinite
#print axioms OEISA396785.enumeration
```

[比较题面](../../lean/ComparatorChallenges/OEISA396785.lean) 单独列出 12 个待比对的命题，按本库约定每个题面留一个 `sorry`。证明模块不导入题面，七个证明文件都没有占位。12 个目标的证明仅依赖 `propext`、`Classical.choice`、`Quot.sound`。复核时可按[验证指南](../../docs/Verification.md)安装 Python 依赖，在根目录运行以下命令。它同时检查 32 条辅助声明。此检查在本地进行。

```sh
python tools/replay.py OEISA396785 --second-kernel
```

[本次复核输出](computation/replay.txt) 记录了比对结果。Lake.Check 核对了 12 个目标和包含这些目标在内的 44 条定理依赖。Lean 默认内核接受了导出的证明，第二个核验器 `con-ron` 在 `--verified` 模式下通过了 67,113 个声明。最后一个数字包含所需的库依赖。

## 独立的 Lean 4.33.1 版本

准备 Lean 4.33.1 与 Mathlib 提交 `0df444a360eaa60ab8c11dca51a86af692955474`，将[源码包](lean-sources.zip)中的两个顶层 Lean 文件放入这个工程的根目录。该版本的定理在 `Chap` 命名空间中。先构建主文件并试算。

```sh
lake env lean -o MissingPrimes.olean MissingPrimes.lean
lake env lean --run MissingPrimes.lean 17 103
```

随后把当前目录加入 Lean 搜索路径，在类 Unix 环境中运行

```sh
lake env sh -c 'LEAN_PATH=".:$LEAN_PATH" lean Consequences.lean'
```

在 PowerShell 中使用以下命令。

```powershell
lake env pwsh -NoProfile -Command '$env:LEAN_PATH = ".;" + $env:LEAN_PATH; lean Consequences.lean; exit $LASTEXITCODE'
```

## 独立复算有限表格

在仓库根目录运行以下命令。

```sh
python preprints/oeis-a396785-missing-primes/computation/finite_checks.py
```

程序先验算较大乘数的有限排除，再枚举较小乘数的前驱。对照[输出](computation/finite_checks.txt)，宽范围的候选数为零，第 17 层只剩 $(9,45,9)$，第 18 层为空。Lean 的证明在内核中独立完成这两次排除，不读取 Python 输出。有限表格只覆盖正文第 4 节。对所有素数的结论还要用第 5 至 10 节的一致估计。

[材料清单](materials.json) 保存了文件大小和哈希值。[来源和许可说明](../../notices/left-to-solve/SOURCE.md) 列出上游文件、作者及本库中的改动。
