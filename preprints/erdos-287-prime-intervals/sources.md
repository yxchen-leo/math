# Prime pairs in dyadic intervals

[成果与核验范围](README.md) · [总目录](../../CONTENTS.md) · [研究笔记](notes.md)

[文件摘要与归档清单](materials.json)

## 独立 Lean 源码

[下载源文件](lean-sources.zip) · 56 个 Lean 文件 · [各文件的 SHA-256](materials.json)

```text
a5582e5d19347dabe2e7c463d8aed6fa2c4f7f321e808ed6f0c3ca89fc886952  lean-sources.zip
```

请先阅读压缩包内的 `INDEX.txt`。不同阶段的文件可能复用同一模块名，也可能需要不同的工具链。包中保留原始目录和上游声明，合计文件数包含辅助模块和重复版本。各定理的假设以源码为准。

这些独立源码与中央 [Lean 工程](../../lean/) 分开存放。中央工程的编译及重放范围见[核验说明](../../docs/Verification.md)。

源码涉及的外部模块前缀包括 `FormalConjectures`、`Mathlib`。所需的具体模块以各文件的 `import` 为准。

## 计算材料

[浏览计算目录](computation/) · 46 个文件

早期程序和数据保留各自的适用范围。清单核对文件内容，未逐一重跑的程序仅作研究记录。若原文依赖外部库、上游项目或未收录的数据，请依照对应版本准备环境。

### 程序

- [`check_constants.py`](computation/check_constants.py)
- [`make_certificate.py`](computation/make_certificate.py)
- [`proth_chain.py`](computation/proth_chain.py)
- [`statistics287.py`](computation/statistics287.py)
- [`无上界/audit.c`](computation/%E6%97%A0%E4%B8%8A%E7%95%8C/audit.c)
- [`无上界/bounds.py`](computation/%E6%97%A0%E4%B8%8A%E7%95%8C/bounds.py)
- [`无上界/chen_window.py`](computation/%E6%97%A0%E4%B8%8A%E7%95%8C/chen_window.py)
- [`无上界/composites.py`](computation/%E6%97%A0%E4%B8%8A%E7%95%8C/composites.py)
- [`无上界/cost.py`](computation/%E6%97%A0%E4%B8%8A%E7%95%8C/cost.py)
- [`无上界/determinant.py`](computation/%E6%97%A0%E4%B8%8A%E7%95%8C/determinant.py)
- [`无上界/extend.c`](computation/%E6%97%A0%E4%B8%8A%E7%95%8C/extend.c)
- [`无上界/extend_audit.c`](computation/%E6%97%A0%E4%B8%8A%E7%95%8C/extend_audit.c)
- [`无上界/extend_bounds.py`](computation/%E6%97%A0%E4%B8%8A%E7%95%8C/extend_bounds.py)
- [`无上界/fifth.c`](computation/%E6%97%A0%E4%B8%8A%E7%95%8C/fifth.c)
- [`无上界/fifth_audit.c`](computation/%E6%97%A0%E4%B8%8A%E7%95%8C/fifth_audit.c)
- [`无上界/fifth_bounds.py`](computation/%E6%97%A0%E4%B8%8A%E7%95%8C/fifth_bounds.py)
- [`无上界/four_groups.py`](computation/%E6%97%A0%E4%B8%8A%E7%95%8C/four_groups.py)
- [`无上界/frequency.py`](computation/%E6%97%A0%E4%B8%8A%E7%95%8C/frequency.py)
- [`无上界/frequency_data.py`](computation/%E6%97%A0%E4%B8%8A%E7%95%8C/frequency_data.py)
- [`无上界/gap.py`](computation/%E6%97%A0%E4%B8%8A%E7%95%8C/gap.py)
- [`无上界/half_bounds.py`](computation/%E6%97%A0%E4%B8%8A%E7%95%8C/half_bounds.py)
- [`无上界/largest.py`](computation/%E6%97%A0%E4%B8%8A%E7%95%8C/largest.py)
- [`无上界/make_record.py`](computation/%E6%97%A0%E4%B8%8A%E7%95%8C/make_record.py)
- [`无上界/moments.py`](computation/%E6%97%A0%E4%B8%8A%E7%95%8C/moments.py)
- [`无上界/pair_check.c`](computation/%E6%97%A0%E4%B8%8A%E7%95%8C/pair_check.c)
- [`无上界/pair_gaps.c`](computation/%E6%97%A0%E4%B8%8A%E7%95%8C/pair_gaps.c)
- [`无上界/pair_stats.py`](computation/%E6%97%A0%E4%B8%8A%E7%95%8C/pair_stats.py)
- [`无上界/positive.c`](computation/%E6%97%A0%E4%B8%8A%E7%95%8C/positive.c)
- [`无上界/positive_audit.c`](computation/%E6%97%A0%E4%B8%8A%E7%95%8C/positive_audit.c)
- [`无上界/probe.py`](computation/%E6%97%A0%E4%B8%8A%E7%95%8C/probe.py)
- [`无上界/scan.c`](computation/%E6%97%A0%E4%B8%8A%E7%95%8C/scan.c)
- [`无上界/simplex.py`](computation/%E6%97%A0%E4%B8%8A%E7%95%8C/simplex.py)
- [`无上界/simplex_audit.py`](computation/%E6%97%A0%E4%B8%8A%E7%95%8C/simplex_audit.py)
- [`无上界/six_bounds.py`](computation/%E6%97%A0%E4%B8%8A%E7%95%8C/six_bounds.py)
- [`无上界/smooth_bins.c`](computation/%E6%97%A0%E4%B8%8A%E7%95%8C/smooth_bins.c)
- [`无上界/switched.c`](computation/%E6%97%A0%E4%B8%8A%E7%95%8C/switched.c)
- [`无上界/switched_audit.c`](computation/%E6%97%A0%E4%B8%8A%E7%95%8C/switched_audit.c)
- [`无上界/third.c`](computation/%E6%97%A0%E4%B8%8A%E7%95%8C/third.c)
- [`无上界/third_check.py`](computation/%E6%97%A0%E4%B8%8A%E7%95%8C/third_check.py)

### 数据及其他文件

- [`chain.csv`](computation/chain.csv)
- [`statistics.csv`](computation/statistics.csv)
- [`无上界/counts.csv`](computation/%E6%97%A0%E4%B8%8A%E7%95%8C/counts.csv)
- [`无上界/counts27.csv`](computation/%E6%97%A0%E4%B8%8A%E7%95%8C/counts27.csv)
- [`无上界/counts274.csv`](computation/%E6%97%A0%E4%B8%8A%E7%95%8C/counts274.csv)
- [`无上界/pair_gaps.csv`](computation/%E6%97%A0%E4%B8%8A%E7%95%8C/pair_gaps.csv)
- [`无上界/smooth_bins.csv`](computation/%E6%97%A0%E4%B8%8A%E7%95%8C/smooth_bins.csv)
