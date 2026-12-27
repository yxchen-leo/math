# 弹道沉积的九组有限计算

[成果与核验范围](README.md) · [论文 PDF](paper.pdf) · [证明索引](notes/01.md) · [中文说明](notes/02.md) · [来源与署名](credits.md)

从第 1 维到第 1023 维，论文用整数或有理数检验有限不等式。九组程序在本库均已复算通过。[本次输出](computation/records/math-run.txt)与[原版输出](computation/records/reproduction.txt)逐行比对，仅计时字段有变化。第 1024 维起的解析估计见论文第 3 节。随机过程的构造、论证中使用的比较原理和平稳性仍须查阅正文。

## 运行方法

在 `math` 仓库根目录执行以下两条命令。第一条检查文件及已保存的记录，第二条编译程序并实际复算九组不等式。

```sh
python -B preprints/ballistic-deposition/verify.py
python -B preprints/ballistic-deposition/computation/verification/verify_all.py --cc clang
```

使用 64 位系统和 Python 3.10 或更高版本，保留断言。不要启用 `-O` 或 `PYTHONOPTIMIZE`。编译器须支持 C99、有符号 128 位整数、统计尾零的内建函数与 `-ftrapv`。可用 `--cc gcc` 或指定编译器的完整路径。Windows 上使用 Lean 附带的 Clang 时，在第二条命令末尾加 `--lean-bundled`。程序依次运行，临时目录存放可执行文件，部分数组需要数百 MB 内存。

## Checks by dimension

Run the commands above from the root of `math`. Only the Python standard library and a compatible C compiler are needed. To reproduce a single group, append `--only` followed by its name, for example `--only verify_three`. The ranges below are inclusive. Some groups also compute estimates in a lower dimension for the projection argument.

| Paper section | Dimension | Group | What the program checks |
| --- | --- | --- | --- |
| [3](notes/07.md) | 1 | [`line_bounds`](computation/verification/line_bounds.py) | Drift on cyclic representatives and a tilted exponential moment |
| [8](notes/05.md) | 2 | [`verify_two`](computation/verification/verify_two.py) | 14 residue classes, four score levels and projected clock histories |
| [9](notes/04.md) | 3 | [`verify_three`](computation/verification/verify_three.py) | Two lower bounds and 1,796,163 inequalities indexed by state and next direction |
| [8](notes/05.md) | 4 | [`verify_four`](computation/verification/verify_four.py) | Lower bounds in dimensions 3 and 4 and the upper bound in dimension 4 |
| [7](notes/03.md) | 5 | [`cross_edges`](computation/verification/cross_edges.py) | Recurrences and all 1,761 rows of the clock matrix |
| [6](notes/06.md) | 6–7 | [`refined_layers`](computation/verification/refined_layers.py) | Grid bounds and all 157 and 211 rows |
| [5](notes/09.md) | 8–30 | [`three_layers`](computation/verification/three_layers.py) | Three nested sets and lifted positive-vector inequalities |
| [4](notes/10.md) | 31–169 | [`two_layers`](computation/verification/two_layers.py) | 23 lower bounds, independent Python checks at 30 and 31, and 139 strict comparisons |
| [3](notes/07.md) | 170–1023 | [`high_bounds`](computation/verification/high_bounds.py) | 854 rational comparisons |

The [driver](computation/verification/verify_all.py) runs all nine groups. The [source directory](computation/verification/) has 23 files, including the C recurrences and the [shared header](computation/verification/grid_bounds.h). Some upper bounds use floating point to propose vectors. The decisive comparisons use integers or rationals. Different systems can give different trial vectors and timings.

## Execution records

| Run | Record | Scope |
| --- | --- | --- |
| Individual checks | [Group results](computation/records/checked.json) | Source hashes and output for each group |
| Original combined run | [Environment and hashes](computation/records/reproduction.json) · [Output](computation/records/reproduction.txt) | All nine groups in a clean staging directory |
| Combined run in `math` | [Environment and hashes](computation/records/math-run.json) · [Output](computation/records/math-run.txt) | All nine groups using the same 23 source files |

The saved commands in the first two records use the directory names of their original runs. The [offline checker](verify.py) compares the source digests, both complete outputs, the [board posts](provenance/board-proof.txt) and [posting record](provenance/LTS.json). The [inventory](materials.json) lists the files.

## Manuscript and proof scope

The [TeX entry point](tex/main.tex) includes its bibliography. From the repository root run `python tools/papers.py ballistic-deposition` with the [paper build dependencies](../../docs/Editions.md). The [layout record](provenance/layout.json) gives page margins, the PDF digest and external links.

The [target correspondence](formalization.yaml) identifies the finite-box statement and the argument in Section 10.1. The computation covers finite inequalities only. The proof of stationarity and the estimate for all dimensions from 1024 onward are in the manuscript. The full theorem has no Lean proof in this collection.
