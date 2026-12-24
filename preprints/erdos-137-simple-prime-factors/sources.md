# Prime factors of multiplicity one

[成果与核验范围](README.md) · [总目录](../../CONTENTS.md) · [研究笔记](notes.md)

[文件摘要与归档清单](materials.json)

## 独立 Lean 源码

[下载源文件](lean-sources.zip) · 209 个 Lean 文件 · [各文件的 SHA-256](materials.json)

```text
3565f99ecb9f19c559fd5536e079047229572f60f047a56fff20f267c90b2584  lean-sources.zip
```

请先阅读压缩包内的 `INDEX.txt`。不同阶段的文件可能复用同一模块名，也可能需要不同的工具链。包中保留原始目录和上游声明，合计文件数包含辅助模块和重复版本。各定理的假设以源码为准。

这些独立源码与中央 [Lean 工程](../../lean/) 分开存放。中央工程的编译及重放范围见[核验说明](../../docs/Verification.md)。

源码涉及的外部模块前缀包括 `FormalConjectures`、`Mathlib`、`OAI`、`OMAReductions`。所需的具体模块以各文件的 `import` 为准。

保留的源文件列有上游贡献者或作者，包括 `carterleffen`、`yxchen-leo`。具体署名及许可见各文件的头部和压缩包内的说明。

## 计算材料

[浏览计算目录](computation/) · 11 个文件

早期程序和数据保留各自的适用范围。清单核对文件内容，未逐一重跑的程序仅作研究记录。若原文依赖外部库、上游项目或未收录的数据，请依照对应版本准备环境。

### 程序

- [`abc/cubic_app.py`](computation/abc/cubic_app.py)
- [`abc/effective_inputs.py`](computation/abc/effective_inputs.py)
- [`abc/one_scale.py`](computation/abc/one_scale.py)
- [`abc/pair_app.py`](computation/abc/pair_app.py)
- [`abc/prime_weights.py`](computation/abc/prime_weights.py)
- [`abc/threshold_examples.py`](computation/abc/threshold_examples.py)
- [`abc/trace_compact.py`](computation/abc/trace_compact.py)
- [`check_windows.py`](computation/check_windows.py)
- [`split_search.py`](computation/split_search.py)

### 数据及其他文件

- [`abc/threshold_examples.json`](computation/abc/threshold_examples.json)
- [`windows.csv`](computation/windows.csv)
