# Four-copy spectra and height bounds on trivalent trees

[成果与核验范围](README.md) · [总目录](../../CONTENTS.md) · [研究笔记](notes.md)

[文件摘要与归档清单](materials.json)

## 独立 Lean 源码

[下载源文件](lean-sources.zip) · 1 个 Lean 文件 · [各文件的 SHA-256](materials.json)

```text
d4194dbd27e122ae254aa0c05f96af4747f7dd31d0dbfa0262f63dcd35600f8e  lean-sources.zip
```

请先阅读压缩包内的 `INDEX.txt`。不同阶段的文件可能复用同一模块名，也可能需要不同的工具链。包中保留原始目录和上游声明，合计文件数包含辅助模块和重复版本。各定理的假设以源码为准。

本次用 Lean 4.33.1 编译并以 `leanchecker` 重放了 `TreeChecks.lean`。38 项公理查询仅涉及 `propext`、`Classical.choice` 和 `Quot.sound`。这些局部引理涉及有限恒等式、求和与计数等。四份投影的表示论推导、整篇的极值分类与数论应用仍需单独阅读。

这些独立源码与中央 [Lean 工程](../../lean/) 分开存放。中央工程的编译及重放范围见[核验说明](../../docs/Verification.md)。

源码涉及的外部模块前缀包括 `Mathlib`。所需的具体模块以各文件的 `import` 为准。

## 计算材料

[浏览计算目录](computation/) · 76 个文件

22 组复算的输出均与同名文本报告的结果部分一致。正文第 4 节另列的 [`check_signed_points.py`](computation/check_signed_points.py) 通过 6,156 组含符号选择的输入。程序做有限核对，不能单独验证一般谱公式。

进入 `computation/` 目录，在 Python 3 中逐个运行与 .txt 报告同名的 .py 文件。完整核对使用默认参数和启用的断言。要先看小例子，可执行下面两条命令。

```sh
python -B check_signed_points.py
python -B check_reduction.py 7
```

早期程序和数据保留各自的适用范围。清单核对文件内容，未逐一重跑的程序仅作研究记录。若原文依赖外部库、上游项目或未收录的数据，请依照对应版本准备环境。

### 程序

- [`binary_s_part.py`](computation/binary_s_part.py)
- [`binary_tree.py`](computation/binary_tree.py)
- [`chain_loss.py`](computation/chain_loss.py)
- [`check_binary.py`](computation/check_binary.py)
- [`check_center.py`](computation/check_center.py)
- [`check_contacts.py`](computation/check_contacts.py)
- [`check_copies.py`](computation/check_copies.py)
- [`check_extreme.py`](computation/check_extreme.py)
- [`check_flags.py`](computation/check_flags.py)
- [`check_forest.py`](computation/check_forest.py)
- [`check_geometry.py`](computation/check_geometry.py)
- [`check_loss.py`](computation/check_loss.py)
- [`check_nine.py`](computation/check_nine.py)
- [`check_polynomial.py`](computation/check_polynomial.py)
- [`check_price.py`](computation/check_price.py)
- [`check_rectangular.py`](computation/check_rectangular.py)
- [`check_reduction.py`](computation/check_reduction.py)
- [`check_s_part.py`](computation/check_s_part.py)
- [`check_seed.py`](computation/check_seed.py)
- [`check_shapes.py`](computation/check_shapes.py)
- [`check_sharp.py`](computation/check_sharp.py)
- [`check_signed.py`](computation/check_signed.py)
- [`check_signed_points.py`](computation/check_signed_points.py)
- [`check_twice.py`](computation/check_twice.py)
- [`check_two_copy.py`](computation/check_two_copy.py)
- [`flag_scores.py`](computation/flag_scores.py)
- [`four_price.py`](computation/four_price.py)
- [`rectangular_dp.py`](computation/rectangular_dp.py)
- [`seed_bound.py`](computation/seed_bound.py)
- [`signed_tree.py`](computation/signed_tree.py)
- [`tree_bound.py`](computation/tree_bound.py)
- [`tree_loss.py`](computation/tree_loss.py)
- [`two_copy.py`](computation/two_copy.py)

### 数据及其他文件

- [`chain_loss.txt`](computation/chain_loss.txt)
- [`check_binary.txt`](computation/check_binary.txt)
- [`check_center.txt`](computation/check_center.txt)
- [`check_contacts.txt`](computation/check_contacts.txt)
- [`check_copies.txt`](computation/check_copies.txt)
- [`check_extreme.txt`](computation/check_extreme.txt)
- [`check_flags.txt`](computation/check_flags.txt)
- [`check_forest.txt`](computation/check_forest.txt)
- [`check_geometry.txt`](computation/check_geometry.txt)
- [`check_loss.txt`](computation/check_loss.txt)
- [`check_nine.txt`](computation/check_nine.txt)
- [`check_polynomial.txt`](computation/check_polynomial.txt)
- [`check_price.txt`](computation/check_price.txt)
- [`check_rectangular.txt`](computation/check_rectangular.txt)
- [`check_reduction.txt`](computation/check_reduction.txt)
- [`check_s_part.txt`](computation/check_s_part.txt)
- [`check_seed.txt`](computation/check_seed.txt)
- [`check_shapes.txt`](computation/check_shapes.txt)
- [`check_sharp.txt`](computation/check_sharp.txt)
- [`check_signed.txt`](computation/check_signed.txt)
- [`check_twice.txt`](computation/check_twice.txt)
- [`check_two_copy.txt`](computation/check_two_copy.txt)
- [`examples/aligned.json`](computation/examples/aligned.json)
- [`examples/crossing.json`](computation/examples/crossing.json)
- [`examples/eight.json`](computation/examples/eight.json)
- [`examples/five.json`](computation/examples/five.json)
- [`examples/irrational.json`](computation/examples/irrational.json)
- [`examples/left_loss.json`](computation/examples/left_loss.json)
- [`examples/local_w.json`](computation/examples/local_w.json)
- [`examples/nine_mixed.json`](computation/examples/nine_mixed.json)
- [`examples/open.json`](computation/examples/open.json)
- [`examples/paired_loss.json`](computation/examples/paired_loss.json)
- [`examples/plain_w.json`](computation/examples/plain_w.json)
- [`examples/separated.json`](computation/examples/separated.json)
- [`examples/separated_curve.json`](computation/examples/separated_curve.json)
- [`examples/sharp.json`](computation/examples/sharp.json)
- [`examples/six_branch.json`](computation/examples/six_branch.json)
- [`examples/six_path.json`](computation/examples/six_path.json)
- [`examples/tall_w.json`](computation/examples/tall_w.json)
- [`examples/w.json`](computation/examples/w.json)
- [`examples/w_higher.json`](computation/examples/w_higher.json)
- [`examples/ww_nonzero.json`](computation/examples/ww_nonzero.json)
- [`examples/ww_zero.json`](computation/examples/ww_zero.json)
