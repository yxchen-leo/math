# Prime order and traversal

[成果与核验范围](README.md) · [总目录](../../CONTENTS.md) · [研究笔记](notes.md)

[文件摘要与归档清单](materials.json)

## 独立 Lean 源码

[下载源文件](lean-sources.zip) · 19 个 Lean 文件 · [各文件的 SHA-256](materials.json)

```text
8f9ee32cf310a1293998adfd8949c1618e49e0dff1e940f9cd51dcee346d88a7  lean-sources.zip
```

请先阅读压缩包内的 `INDEX.txt`。不同阶段的文件可能复用同一模块名，也可能需要不同的工具链。包中保留原始目录和上游声明，合计文件数包含辅助模块和重复版本。各定理的假设以源码为准。

这些独立源码与中央 [Lean 工程](../../lean/) 分开存放。中央工程的编译及重放范围见[核验说明](../../docs/Verification.md)。

源码涉及的外部模块前缀包括 `Mathlib`、`OMAReductions`、`OMAStatements`。所需的具体模块以各文件的 `import` 为准。

四个 `A380494_` 外部模块可从 [Kalledieprogramiersau 的 v1.0.0](https://github.com/Kalledieprogramiersau/oeis-a380494-lean/releases/tag/v1.0.0) 获取。原反例的发现和形式化归属见[成果说明](README.md)。

## 计算材料

[浏览计算目录](computation/) · 43 个文件

早期程序和数据保留各自的适用范围。清单核对文件内容，未逐一重跑的程序仅作研究记录。若原文依赖外部库、上游项目或未收录的数据，请依照对应版本准备环境。

### 程序

- [`107_109/check_54_six.py`](computation/107_109/check_54_six.py)
- [`107_109/check_66_five.c`](computation/107_109/check_66_five.c)
- [`107_109/check_five.c`](computation/107_109/check_five.c)
- [`107_109/layers54.c`](computation/107_109/layers54.c)
- [`107_109/progression_counts.c`](computation/107_109/progression_counts.c)
- [`107_109/verify_107_109.py`](computation/107_109/verify_107_109.py)
- [`107_109/verify_54.py`](computation/107_109/verify_54.py)
- [`107_109/verify_63_layers.py`](computation/107_109/verify_63_layers.py)
- [`107_109/verify_63_times.py`](computation/107_109/verify_63_times.py)
- [`107_109/verify_63_weight.py`](computation/107_109/verify_63_weight.py)
- [`107_109/verify_66.py`](computation/107_109/verify_66.py)
- [`107_109/verify_positions.py`](computation/107_109/verify_positions.py)
- [`107_109/verify_window.py`](computation/107_109/verify_window.py)
- [`107_109/直接核验/after107.c`](computation/107_109/%E7%9B%B4%E6%8E%A5%E6%A0%B8%E9%AA%8C/after107.c)
- [`107_109/直接核验/audit.c`](computation/107_109/%E7%9B%B4%E6%8E%A5%E6%A0%B8%E9%AA%8C/audit.c)
- [`107_109/直接核验/count_again.py`](computation/107_109/%E7%9B%B4%E6%8E%A5%E6%A0%B8%E9%AA%8C/count_again.py)
- [`107_109/直接核验/generate.c`](computation/107_109/%E7%9B%B4%E6%8E%A5%E6%A0%B8%E9%AA%8C/generate.c)
- [`107_109/直接核验/milestones.py`](computation/107_109/%E7%9B%B4%E6%8E%A5%E6%A0%B8%E9%AA%8C/milestones.py)
- [`107_109/直接核验/record.c`](computation/107_109/%E7%9B%B4%E6%8E%A5%E6%A0%B8%E9%AA%8C/record.c)
- [`107_109/直接核验/timing.py`](computation/107_109/%E7%9B%B4%E6%8E%A5%E6%A0%B8%E9%AA%8C/timing.py)
- [`H2_R1_H2/64151/bounds.c`](computation/H2_R1_H2/64151/bounds.c)
- [`H2_R1_H2/64151/digits.py`](computation/H2_R1_H2/64151/digits.py)
- [`H2_R1_H2/64151/estimate.py`](computation/H2_R1_H2/64151/estimate.py)
- [`H2_R1_H2/64151/layers.py`](computation/H2_R1_H2/64151/layers.py)
- [`H2_R1_H2/64151/prototype.py`](computation/H2_R1_H2/64151/prototype.py)
- [`H2_R1_H2/64151/second_check.py`](computation/H2_R1_H2/64151/second_check.py)
- [`H2_R1_H2/check_pattern.c`](computation/H2_R1_H2/check_pattern.c)
- [`H2_R1_H2/compare_minima.py`](computation/H2_R1_H2/compare_minima.py)
- [`H2_R1_H2/first_sums.py`](computation/H2_R1_H2/first_sums.py)
- [`H2_R1_H2/test_condition.py`](computation/H2_R1_H2/test_condition.py)
- [`H2_R1_H2/two_digits.c`](computation/H2_R1_H2/two_digits.c)

### 数据及其他文件

- [`107_109/bounds.tsv`](computation/107_109/bounds.tsv)
- [`107_109/cuts_39.tsv`](computation/107_109/cuts_39.tsv)
- [`107_109/depth_37_63.json`](computation/107_109/depth_37_63.json)
- [`107_109/直接核验/109前逐项核对.tsv`](computation/107_109/%E7%9B%B4%E6%8E%A5%E6%A0%B8%E9%AA%8C/109%E5%89%8D%E9%80%90%E9%A1%B9%E6%A0%B8%E5%AF%B9.tsv)
- [`107_109/直接核验/分段复核.tsv`](computation/107_109/%E7%9B%B4%E6%8E%A5%E6%A0%B8%E9%AA%8C/%E5%88%86%E6%AE%B5%E5%A4%8D%E6%A0%B8.tsv)
- [`107_109/直接核验/延长段复核.tsv`](computation/107_109/%E7%9B%B4%E6%8E%A5%E6%A0%B8%E9%AA%8C/%E5%BB%B6%E9%95%BF%E6%AE%B5%E5%A4%8D%E6%A0%B8.tsv)
- [`107_109/直接核验/末段逐项核对.tsv`](computation/107_109/%E7%9B%B4%E6%8E%A5%E6%A0%B8%E9%AA%8C/%E6%9C%AB%E6%AE%B5%E9%80%90%E9%A1%B9%E6%A0%B8%E5%AF%B9.tsv)
- [`107_109/直接核验/素数位置.tsv`](computation/107_109/%E7%9B%B4%E6%8E%A5%E6%A0%B8%E9%AA%8C/%E7%B4%A0%E6%95%B0%E4%BD%8D%E7%BD%AE.tsv)
- [`107_109/直接核验/除数61与63.tsv`](computation/107_109/%E7%9B%B4%E6%8E%A5%E6%A0%B8%E9%AA%8C/%E9%99%A4%E6%95%B061%E4%B8%8E63.tsv)
- [`H2_R1_H2/compare_hits.tsv`](computation/H2_R1_H2/compare_hits.tsv)
- [`H2_R1_H2/first_sums.tsv`](computation/H2_R1_H2/first_sums.tsv)
- [`H2_R1_H2/two_digits_misses.tsv`](computation/H2_R1_H2/two_digits_misses.tsv)
