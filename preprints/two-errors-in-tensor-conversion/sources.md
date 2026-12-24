# Equal flattening ranks and two errors in tensor conversion

[成果与核验范围](README.md) · [总目录](../../CONTENTS.md) · [研究笔记](notes.md)

[文件摘要与归档清单](materials.json)

## 独立 Lean 源码

[下载源文件](lean-sources.zip) · 2 个 Lean 文件 · [各文件的 SHA-256](materials.json)

```text
11718d34b4d936ff8d91b343580b42f6aa0f710ccf792489114fd28a2533e4ed  lean-sources.zip
```

请先阅读压缩包内的 `INDEX.txt`。不同阶段的文件可能复用同一模块名，也可能需要不同的工具链。包中保留原始目录和上游声明，合计文件数包含辅助模块和重复版本。各定理的假设以源码为准。

本次用 Lean 4.34.1 编译并以 `leanchecker` 重放了 `TensorExamples.lean`、`TwoErrors.lean`。5 项公理查询仅涉及 `propext`、`Classical.choice` 和 `Quot.sound`。其中 4 项来自 TensorExamples，1 项来自 TwoErrors。TensorExamples 还需要相配的 [OpenAI 算术张量几何模块](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1)。上游假设与例子中的计算须区分。

这些独立源码与中央 [Lean 工程](../../lean/) 分开存放。中央工程的编译及重放范围见[核验说明](../../docs/Verification.md)。

源码涉及的外部模块前缀包括 `Mathlib`、`OAI`。所需的具体模块以各文件的 `import` 为准。

## 计算材料

[浏览计算目录](computation/) · 2 个文件

已在 `computation/` 中用 Python 3 复算 [`verify.py`](computation/verify.py) 和 [`check_mds.py`](computation/check_mds.py)。前者对选定维数检查切割、支撑与分界常数，并给出浮点示例。后者用有理数消元检查展平秩。三元例的 16 个子集中有 2 个与配对模型的秩不同，五元例的 64 个子集中有 18 个不同。

早期程序和数据保留各自的适用范围。清单核对文件内容，未逐一重跑的程序仅作研究记录。若原文依赖外部库、上游项目或未收录的数据，请依照对应版本准备环境。

### 程序

- [`check_mds.py`](computation/check_mds.py)
- [`verify.py`](computation/verify.py)
