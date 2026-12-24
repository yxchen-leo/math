# Fixed energies and rational band edges

[成果与核验范围](README.md) · [总目录](../../CONTENTS.md) · [研究笔记](notes.md)

[文件摘要与归档清单](materials.json)

## 独立 Lean 源码

[下载源文件](lean-sources.zip) · 2 个 Lean 文件 · [各文件的 SHA-256](materials.json)

```text
b822958e5b52b47a0dfb1a7fd3999ed5bb0d0d6a48db926936a2354db95e17b2  lean-sources.zip
```

请先阅读压缩包内的 `INDEX.txt`。不同阶段的文件可能复用同一模块名，也可能需要不同的工具链。包中保留原始目录和上游声明，合计文件数包含辅助模块和重复版本。各定理的假设以源码为准。

这些独立源码与中央 [Lean 工程](../../lean/) 分开存放。中央工程的编译及重放范围见[核验说明](../../docs/Verification.md)。

源码涉及的外部模块前缀包括 `OMAStatements`。所需的具体模块以各文件的 `import` 为准。

## 计算材料

[浏览计算目录](computation/) · 14 个文件

早期程序和数据保留各自的适用范围。清单核对文件内容，未逐一重跑的程序仅作研究记录。若原文依赖外部库、上游项目或未收录的数据，请依照对应版本准备环境。

### 程序

- [`conductor.py`](computation/conductor.py)
- [`edge_audit.py`](computation/edge_audit.py)
- [`edge_ramanujan.py`](computation/edge_ramanujan.py)
- [`floquet.py`](computation/floquet.py)
- [`floquet_independent.py`](computation/floquet_independent.py)
- [`half_period.py`](computation/half_period.py)
- [`narrow_interval.py`](computation/narrow_interval.py)

### 数据及其他文件

- [`data/conductor.json`](computation/data/conductor.json)
- [`data/edge_audit.json`](computation/data/edge_audit.json)
- [`data/edge_ramanujan.json`](computation/data/edge_ramanujan.json)
- [`data/floquet.json`](computation/data/floquet.json)
- [`data/floquet_independent.json`](computation/data/floquet_independent.json)
- [`data/half_period.json`](computation/data/half_period.json)
- [`data/narrow_interval.json`](computation/data/narrow_interval.json)
