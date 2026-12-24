# Affine period descent and parameter exclusions

[成果与核验范围](README.md) · [总目录](../../CONTENTS.md) · [研究笔记](notes.md)

[文件摘要与归档清单](materials.json)

## 独立 Lean 源码

[下载源文件](lean-sources.zip) · 334 个 Lean 文件 · [各文件的 SHA-256](materials.json)

```text
c72eb7a63c9c4cdb4bb1d2b130cec1cba6fda76bc55e7d4f417db58755c4e419  lean-sources.zip
```

请先阅读压缩包内的 `INDEX.txt`。不同阶段的文件可能复用同一模块名，也可能需要不同的工具链。包中保留原始目录和上游声明，合计文件数包含辅助模块和重复版本。各定理的假设以源码为准。

这些独立源码与中央 [Lean 工程](../../lean/) 分开存放。中央工程的编译及重放范围见[核验说明](../../docs/Verification.md)。

源码涉及的外部模块前缀包括 `Mathlib`、`OMAReductions`、`OMAStatements`。所需的具体模块以各文件的 `import` 为准。

## 计算材料

[浏览计算目录](computation/) · 61 个文件

早期程序和数据保留各自的适用范围。清单核对文件内容，未逐一重跑的程序仅作研究记录。若原文依赖外部库、上游项目或未收录的数据，请依照对应版本准备环境。

### 程序

- [`A262922分母检验.py`](computation/A262922%E5%88%86%E6%AF%8D%E6%A3%80%E9%AA%8C.py)
- [`A262922重置搜索.py`](computation/A262922%E9%87%8D%E7%BD%AE%E6%90%9C%E7%B4%A2.py)
- [`a262922_bits.py`](computation/a262922_bits.py)
- [`a262922_bound.py`](computation/a262922_bound.py)
- [`a262922_centre.py`](computation/a262922_centre.py)
- [`a262922_certify.py`](computation/a262922_certify.py)
- [`a262922_cover_dual.py`](computation/a262922_cover_dual.py)
- [`a262922_cover_fast.py`](computation/a262922_cover_fast.py)
- [`a262922_cross.py`](computation/a262922_cross.py)
- [`a262922_cutpast.py`](computation/a262922_cutpast.py)
- [`a262922_division_audit.py`](computation/a262922_division_audit.py)
- [`a262922_division_min.py`](computation/a262922_division_min.py)
- [`a262922_even_sets.py`](computation/a262922_even_sets.py)
- [`a262922_exact_tree.py`](computation/a262922_exact_tree.py)
- [`a262922_fast.py`](computation/a262922_fast.py)
- [`a262922_lag_cert.py`](computation/a262922_lag_cert.py)
- [`a262922_left_tree.py`](computation/a262922_left_tree.py)
- [`a262922_lines.py`](computation/a262922_lines.py)
- [`a262922_local_proof.py`](computation/a262922_local_proof.py)
- [`a262922_local_sweep.py`](computation/a262922_local_sweep.py)
- [`a262922_mirror_integral.py`](computation/a262922_mirror_integral.py)
- [`a262922_mirror_plan.py`](computation/a262922_mirror_plan.py)
- [`a262922_mirror_reverse.py`](computation/a262922_mirror_reverse.py)
- [`a262922_odd_free.py`](computation/a262922_odd_free.py)
- [`a262922_period_min.py`](computation/a262922_period_min.py)
- [`a262922_phase.py`](computation/a262922_phase.py)
- [`a262922_phase_cert.py`](computation/a262922_phase_cert.py)
- [`a262922_phase_full.py`](computation/a262922_phase_full.py)
- [`a262922_phase_plan.py`](computation/a262922_phase_plan.py)
- [`a262922_phase_trim.py`](computation/a262922_phase_trim.py)
- [`a262922_pivot_phase.py`](computation/a262922_pivot_phase.py)
- [`a262922_pivot_scan.c`](computation/a262922_pivot_scan.c)
- [`a262922_pivot_search.c`](computation/a262922_pivot_search.c)
- [`a262922_reconstruct.py`](computation/a262922_reconstruct.py)
- [`a262922_return_graph.py`](computation/a262922_return_graph.py)
- [`a262922_reverse_endpoint.py`](computation/a262922_reverse_endpoint.py)
- [`a262922_s_units.py`](computation/a262922_s_units.py)
- [`a262922_search_range.c`](computation/a262922_search_range.c)
- [`a262922_short_odd.py`](computation/a262922_short_odd.py)
- [`a262922_small_audit.py`](computation/a262922_small_audit.py)
- [`a262922_small_phase.py`](computation/a262922_small_phase.py)
- [`a262922_small_proof.py`](computation/a262922_small_proof.py)
- [`a262922_small_trim.py`](computation/a262922_small_trim.py)
- [`a262922_tree.py`](computation/a262922_tree.py)
- [`a262922_verify_range.py`](computation/a262922_verify_range.py)
- [`a262922_window_sweep.py`](computation/a262922_window_sweep.py)
- [`density1214/audit.py`](computation/density1214/audit.py)
- [`density1214/boxes.c`](computation/density1214/boxes.c)
- [`density1214/cusp.c`](computation/density1214/cusp.c)
- [`density1214/cut.c`](computation/density1214/cut.c)
- [`density1214/join.py`](computation/density1214/join.py)
- [`density1214/lift.c`](computation/density1214/lift.c)
- [`density1214/package.py`](computation/density1214/package.py)
- [`density1214/profile.c`](computation/density1214/profile.c)
- [`density1214/proto.py`](computation/density1214/proto.py)
- [`density1214/refine.py`](computation/density1214/refine.py)
- [`density1214/score.py`](computation/density1214/score.py)
- [`density1214/sieve_union.py`](computation/density1214/sieve_union.py)

### 数据及其他文件

- [`A262922_2d_17_20.csv`](computation/A262922_2d_17_20.csv)
- [`A262922_Mirror_149.csv`](computation/A262922_Mirror_149.csv)
- [`A262922_Phase_Plan.csv`](computation/A262922_Phase_Plan.csv)
