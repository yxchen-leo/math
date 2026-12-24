# Representation densities of ternary forms

[成果与核验范围](README.md) · [总目录](../../CONTENTS.md) · [研究笔记](notes.md)

[文件摘要与归档清单](materials.json)

## 独立 Lean 源码

[下载源文件](lean-sources.zip) · 5 个 Lean 文件 · [各文件的 SHA-256](materials.json)

```text
6f8e00a1c8f03617e1ac06238ae8696611d8d52632d5de0cdf8299f090ecee0a  lean-sources.zip
```

请先阅读压缩包内的 `INDEX.txt`。不同阶段的文件可能复用同一模块名，也可能需要不同的工具链。包中保留原始目录和上游声明，合计文件数包含辅助模块和重复版本。各定理的假设以源码为准。

这些独立源码与中央 [Lean 工程](../../lean/) 分开存放。中央工程的编译及重放范围见[核验说明](../../docs/Verification.md)。

源码涉及的外部模块前缀包括 `Mathlib`。所需的具体模块以各文件的 `import` 为准。

## 计算材料

[浏览计算目录](computation/) · 11 个文件

早期程序和数据保留各自的适用范围。清单核对文件内容，未逐一重跑的程序仅作研究记录。若原文依赖外部库、上游项目或未收录的数据，请依照对应版本准备环境。

### 程序

- [`ternary-quadratic-density/computations/check_bounds.py`](computation/ternary-quadratic-density/computations/check_bounds.py)
- [`ternary-quadratic-density/computations/check_tables.py`](computation/ternary-quadratic-density/computations/check_tables.py)
- [`局部密度计数/build.py`](computation/%E5%B1%80%E9%83%A8%E5%AF%86%E5%BA%A6%E8%AE%A1%E6%95%B0/build.py)
- [`局部密度计数/check_classification.py`](computation/%E5%B1%80%E9%83%A8%E5%AF%86%E5%BA%A6%E8%AE%A1%E6%95%B0/check_classification.py)
- [`局部密度计数/identities.py`](computation/%E5%B1%80%E9%83%A8%E5%AF%86%E5%BA%A6%E8%AE%A1%E6%95%B0/identities.py)
- [`局部密度计数/intersection.py`](computation/%E5%B1%80%E9%83%A8%E5%AF%86%E5%BA%A6%E8%AE%A1%E6%95%B0/intersection.py)
- [`局部密度计数/partition.py`](computation/%E5%B1%80%E9%83%A8%E5%AF%86%E5%BA%A6%E8%AE%A1%E6%95%B0/partition.py)
- [`局部密度计数/verify.py`](computation/%E5%B1%80%E9%83%A8%E5%AF%86%E5%BA%A6%E8%AE%A1%E6%95%B0/verify.py)

### 数据及其他文件

- [`ternary-quadratic-density/verification/bounds.json`](computation/ternary-quadratic-density/verification/bounds.json)
- [`局部密度计数/initial.json`](computation/%E5%B1%80%E9%83%A8%E5%AF%86%E5%BA%A6%E8%AE%A1%E6%95%B0/initial.json)
- [`局部密度计数/series.json`](computation/%E5%B1%80%E9%83%A8%E5%AF%86%E5%BA%A6%E8%AE%A1%E6%95%B0/series.json)
