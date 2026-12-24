# A finite maximal code without a prefix rearrangement

[成果与核验范围](README.md) · [总目录](../../CONTENTS.md) · [研究笔记](notes.md)

[文件摘要与归档清单](materials.json)

## 独立 Lean 源码

[下载源文件](lean-sources.zip) · 15 个 Lean 文件 · [各文件的 SHA-256](materials.json)

```text
b3545c0d84b8e290326fbd65cadfd0d23ce0b9b33c00309850e08704c4617da1  lean-sources.zip
```

请先阅读压缩包内的 `INDEX.txt`。不同阶段的文件可能复用同一模块名，也可能需要不同的工具链。包中保留原始目录和上游声明，合计文件数包含辅助模块和重复版本。各定理的假设以源码为准。

这些独立源码与中央 [Lean 工程](../../lean/) 分开存放。中央工程的编译及重放范围见[核验说明](../../docs/Verification.md)。

源码涉及的外部模块前缀包括 `Mathlib`、`OMAStatements`。所需的具体模块以各文件的 `import` 为准。

## 计算材料

[浏览计算目录](computation/) · 6 个文件

324 个码字的例子经过四个程序复核，包括独立枚举、迭代及子码检查。

以下各程序已在各自目录中用 Python 3 运行。

- [`check.py`](computation/check.py)
- [`verify324.py`](computation/verify324.py)
- [`subcodes.py`](computation/subcodes.py)
- [`iteration.py`](computation/iteration.py)

早期程序和数据保留各自的适用范围。清单核对文件内容，未逐一重跑的程序仅作研究记录。若原文依赖外部库、上游项目或未收录的数据，请依照对应版本准备环境。

### 程序

- [`check.py`](computation/check.py)
- [`iteration.py`](computation/iteration.py)
- [`subcodes.py`](computation/subcodes.py)
- [`verify324.py`](computation/verify324.py)

### 数据及其他文件

- [`code324.json`](computation/code324.json)
- [`polynomials.txt`](computation/polynomials.txt)
