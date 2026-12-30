# math · 数学研究

陈彦熹（Chen Yanxi）整理的数学论文、证明与研究笔记。

[成果总表](CONTENTS.md)　·　[专题导读](topics/README.md)　·　[论文与源文件](docs/Manuscripts.md)　·　[研究笔记](docs/Research.md)　·　[Lean 证明](lean/CATALOGUE.md)　·　[English](README.md)

本库以 **65 个专题**组织 **180 条成果记录**，包括 **81 篇论文**和 **805 篇研究笔记**。同一问题可以有早期稿、完整证明、加强结果和后续更正。每条记录都区分题面、已得结论、尚缺的步骤和已核验的范围。条目数不代表解决了同样多的开放问题。

## 选一个问题开始

| 研究问题 | 入口与结论 |
| --- | --- |
| 给定一个从未在 A381466 的除法步中出现的素数，如何找到下一个？ | [A396785 的完整证明](preprints/oeis-a396785-missing-primes/notes/01.md)和[可运行的 Lean 程序](preprints/oeis-a396785-missing-primes/sources.md) |
| 有限极大码能否总重排成前缀码？ | [324 词反例](preprints/commutative-equivalence-maximal-codes/paper.pdf)与[唯一的 88 词极小障碍](preprints/commutative-equivalence-maximal-codes/README.md) |
| Gegenbauer 的 Turán 行列式逐系数非负吗？ | [原题及最优平移常数](topics/gegenbauer-turan/README.md)分别列出两种证明的覆盖范围 |
| Stern 树的增长率能否表示成测度的矩？ | [任意非负非零初值与等差尾列](preprints/stern-diatomic-growth-moments/README.md) |
| 哪些有理数可以成为整三元二次型的表示密度？ | [超过 2/3 时的限制](preprints/ternary-quadratic-density/paper.pdf)及[相关密度问题](topics/quadratic-density/README.md) |
| 固定原点高度后的弹道沉积过程有唯一平稳律吗？ | [每个正整数维数至少有两个](preprints/ballistic-deposition/README.md)，书面论证使用分维数计算 |
| 格点三角形的纪录从哪一项起被 6 整除？ | [两条纪录猜想](preprints/record-lattice-triangles/README.md)均有无条件 Lean 证明，计数从纪录 0 开始 |
| A279609 的单调性与 RH 是什么关系？ | [原命题等价于 RH](preprints/oeis-a279609-rh/README.md)，缩放加强式在第 24 到第 25 项首次下降。RH 仍未解决 |
| 如何计算三价树上的张量谱？ | [树谱与高度](preprints/tree-spectra-and-heights/notes/01.md)按边秩说明四份公式、算例和仍需核验的步骤 |
| 哪些问题还差关键步骤？ | [A006512 的奇偶性障碍](preprints/oeis-a006512-sieve-reductions/README.md)、[卷积论证的更正](preprints/peng-cubic-convolution/README.md)和[完整分类说明](docs/Scope.md) |

15 项成果保留独立仓库，各成果页列出论文副本、固定提交、原始许可和相关版本。[弹道沉积论文](preprints/ballistic-deposition/README.md)和[复算材料](preprints/ballistic-deposition/sources.md)已集中到本库。今后的成果按[专题](topics/README.md)收录，每项成果单独列明证明和核验范围。

[公开贡献](docs/Contributions.md)逐项列出已有 PR 与研究分支。PR、GitHub Release 与 Palomar 版本各自记录。

## 离线检索

在仓库根目录使用 Python 3.11 或更新版本。

```sh
python -m pip install -r tools/requirements.txt
python tools/explore.py
```

打开 `build/index.html`，按题号、PR 编号、研究主题、定理名或关键词检索。目录和正文使用相对路径，需保留仓库结构。外部站点链接需要联网。只读论文可直接从[论文目录](docs/Manuscripts.md)点击 PDF。重排方法见[排版与逐页比对](docs/Editions.md)。

## 核验与复用

中央工程固定 Lean 4.35.0，汇集 16 组证明和 33 个公共模块。4,850 条声明映射中包含 476 个独立对照目标。可单独导入[公共库](lean/Math/Library/README.md)、[论文结果](lean/CATALOGUE.md)和[分步证明](lean/Math/Progress/README.md)。早期独立源码包保持原有版本，另行说明依赖。

```lean
import Math.Analysis.PlanarCosineSums.Main

#check PlanarCosineSumsClaim.pointwise
#check PlanarCosineSumsClaim.attainment
```

[核验命令](docs/Verification.md)介绍本地编译、核对题面和重放证明的方法。[登记指引](docs/Palomar.md)解释每份独立版本的评审范围。Pollock 保留历史稿和原有九项条件说明，没有并入中央工程。

[仓库结构](docs/Structure.md)　·　[新增与修订](docs/Workflow.md)　·　[补充证明](docs/Supplements.md)　·　[导入来源](notices/README.md)　·　[修订史](history.md)

项目软件使用 [Apache-2.0](LICENSE)。论文、图形、上游代码和其他单独授权的文件保留各自的署名及许可，详见 [NOTICE](NOTICE) 和各成果页。
