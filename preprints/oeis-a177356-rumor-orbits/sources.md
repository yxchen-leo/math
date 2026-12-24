# Binary rumor orbits

[成果与核验范围](README.md) · [总目录](../../CONTENTS.md) · [研究笔记](notes.md)

[文件摘要与归档清单](materials.json)

## 独立 Lean 源码

[下载源文件](lean-sources.zip) · 62 个 Lean 文件 · [各文件的 SHA-256](materials.json)

```text
4d8bfa93967231d565e65e40df80b7dacaf49cc5ef527950495ba7829bdee4d4  lean-sources.zip
```

请先阅读压缩包内的 `INDEX.txt`。不同阶段的文件可能复用同一模块名，也可能需要不同的工具链。包中保留原始目录和上游声明，合计文件数包含辅助模块和重复版本。各定理的假设以源码为准。

这些独立源码与中央 [Lean 工程](../../lean/) 分开存放。中央工程的编译及重放范围见[核验说明](../../docs/Verification.md)。

源码涉及的外部模块前缀包括 `Mathlib`、`OMAReductions`、`OMAStatements`。所需的具体模块以各文件的 `import` 为准。

## 计算材料

[浏览计算目录](computation/) · 27 个文件

早期程序和数据保留各自的适用范围。清单核对文件内容，未逐一重跑的程序仅作研究记录。若原文依赖外部库、上游项目或未收录的数据，请依照对应版本准备环境。

### 程序

- [`explore_columns.py`](computation/explore_columns.py)
- [`verify_alignment.py`](computation/verify_alignment.py)
- [`verify_arcs.py`](computation/verify_arcs.py)
- [`verify_bits.py`](computation/verify_bits.py)
- [`verify_center.py`](computation/verify_center.py)
- [`verify_descent.py`](computation/verify_descent.py)
- [`verify_digits.py`](computation/verify_digits.py)
- [`verify_endpoints.py`](computation/verify_endpoints.py)
- [`verify_firstrun.py`](computation/verify_firstrun.py)
- [`verify_four.py`](computation/verify_four.py)
- [`verify_fourier.py`](computation/verify_fourier.py)
- [`verify_fourier_blocks.py`](computation/verify_fourier_blocks.py)
- [`verify_isolation.py`](computation/verify_isolation.py)
- [`verify_lift.py`](computation/verify_lift.py)
- [`verify_mass.py`](computation/verify_mass.py)
- [`verify_moments.py`](computation/verify_moments.py)
- [`verify_obstruction.py`](computation/verify_obstruction.py)
- [`verify_pair.py`](computation/verify_pair.py)
- [`verify_phases.py`](computation/verify_phases.py)
- [`verify_poisson.py`](computation/verify_poisson.py)
- [`verify_quad.py`](computation/verify_quad.py)
- [`verify_runscale.py`](computation/verify_runscale.py)
- [`verify_spacing.py`](computation/verify_spacing.py)
- [`verify_sparse.py`](computation/verify_sparse.py)
- [`verify_subset.py`](computation/verify_subset.py)
- [`verify_tower.py`](computation/verify_tower.py)
- [`verify_triple.py`](computation/verify_triple.py)
