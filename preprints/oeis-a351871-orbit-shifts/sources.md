# Positive orbits and arithmetic shifts

[成果与核验范围](README.md) · [总目录](../../CONTENTS.md) · [研究笔记](notes.md)

[文件摘要与归档清单](materials.json)

## 独立 Lean 源码

[下载源文件](lean-sources.zip) · 93 个 Lean 文件 · [各文件的 SHA-256](materials.json)

```text
54a6a9180367ffeef6d744b11a9288dfc97e037f9a45d3638bed025e464ce149  lean-sources.zip
```

请先阅读压缩包内的 `INDEX.txt`。不同阶段的文件可能复用同一模块名，也可能需要不同的工具链。包中保留原始目录和上游声明，合计文件数包含辅助模块和重复版本。各定理的假设以源码为准。

这些独立源码与中央 [Lean 工程](../../lean/) 分开存放。中央工程的编译及重放范围见[核验说明](../../docs/Verification.md)。

源码涉及的外部模块前缀包括 `Mathlib`、`OAI`、`OMAReductions`、`OMAStatements`。所需的具体模块以各文件的 `import` 为准。

## 计算材料

[浏览计算目录](computation/) · 37 个文件

早期程序和数据保留各自的适用范围。清单核对文件内容，未逐一重跑的程序仅作研究记录。若原文依赖外部库、上游项目或未收录的数据，请依照对应版本准备环境。

### 程序

- [`block_cost.py`](computation/block_cost.py)
- [`cycle_exact.py`](computation/cycle_exact.py)
- [`cycle_factors.py`](computation/cycle_factors.py)
- [`cycle_fast.c`](computation/cycle_fast.c)
- [`cycle_mod.c`](computation/cycle_mod.c)
- [`cycle_parts.py`](computation/cycle_parts.py)
- [`cycle_search.c`](computation/cycle_search.c)
- [`cycle_small.c`](computation/cycle_small.c)
- [`cycle_split.c`](computation/cycle_split.c)
- [`cycle_split_wide.c`](computation/cycle_split_wide.c)
- [`cycle_wide.c`](computation/cycle_wide.c)
- [`drift_search.py`](computation/drift_search.py)
- [`low_alphabet.py`](computation/low_alphabet.py)
- [`low_count.py`](computation/low_count.py)
- [`make_quick.py`](computation/make_quick.py)
- [`make_residue.py`](computation/make_residue.py)
- [`make_sieve.py`](computation/make_sieve.py)
- [`min_blocks.py`](computation/min_blocks.py)
- [`minimum.py`](computation/minimum.py)
- [`odd_four.py`](computation/odd_four.py)
- [`odd_window.py`](computation/odd_window.py)
- [`phase_check.py`](computation/phase_check.py)
- [`product_min.py`](computation/product_min.py)
- [`product_rate.py`](computation/product_rate.py)
- [`ray_tree.c`](computation/ray_tree.c)
- [`ray_tree.py`](computation/ray_tree.py)
- [`regular_residue.py`](computation/regular_residue.py)
- [`regular_three.py`](computation/regular_three.py)
- [`sharp_growth.py`](computation/sharp_growth.py)
- [`square.c`](computation/square.c)
- [`square_check.c`](computation/square_check.c)
- [`square_replay.py`](computation/square_replay.py)
- [`word_check.py`](computation/word_check.py)
- [`联合高度/color_check.py`](computation/%E8%81%94%E5%90%88%E9%AB%98%E5%BA%A6/color_check.py)
- [`联合高度/word_pressure.py`](computation/%E8%81%94%E5%90%88%E9%AB%98%E5%BA%A6/word_pressure.py)

### 数据及其他文件

- [`audit/block-min.csv`](computation/audit/block-min.csv)
- [`audit/odd-repeat.csv`](computation/audit/odd-repeat.csv)
