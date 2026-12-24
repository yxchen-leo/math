# Partition sums modulo powers of two

[成果与核验范围](README.md) · [总目录](../../CONTENTS.md) · [研究笔记](notes.md)

[文件摘要与归档清单](materials.json)

## 独立 Lean 源码

[下载源文件](lean-sources.zip) · 20 个 Lean 文件 · [各文件的 SHA-256](materials.json)

```text
8b9622f8530aea7391abb492139db66bbed071be65169cdd415a2219a36a4f49  lean-sources.zip
```

请先阅读压缩包内的 `INDEX.txt`。不同阶段的文件可能复用同一模块名，也可能需要不同的工具链。包中保留原始目录和上游声明，合计文件数包含辅助模块和重复版本。各定理的假设以源码为准。

这些独立源码与中央 [Lean 工程](../../lean/) 分开存放。中央工程的编译及重放范围见[核验说明](../../docs/Verification.md)。

源码涉及的外部模块前缀包括 `Mathlib`、`OMAReductions`。所需的具体模块以各文件的 `import` 为准。

## 计算材料

[浏览计算目录](computation/) · 11 个文件

早期程序和数据保留各自的适用范围。清单核对文件内容，未逐一重跑的程序仅作研究记录。若原文依赖外部库、上游项目或未收录的数据，请依照对应版本准备环境。

### 程序

- [`check_c2.py`](computation/check_c2.py)
- [`four_odd_routes.py`](computation/four_odd_routes.py)
- [`unit_bridge_certificate.py`](computation/unit_bridge_certificate.py)
- [`verify_mod35.py`](computation/verify_mod35.py)
- [`verify_unit_repair.py`](computation/verify_unit_repair.py)
- [`双素数区间证书.py`](computation/%E5%8F%8C%E7%B4%A0%E6%95%B0%E5%8C%BA%E9%97%B4%E8%AF%81%E4%B9%A6.py)
- [`按目标换项/verify_recurrent_gap.py`](computation/%E6%8C%89%E7%9B%AE%E6%A0%87%E6%8D%A2%E9%A1%B9/verify_recurrent_gap.py)
- [`按目标换项/verify_routing.py`](computation/%E6%8C%89%E7%9B%AE%E6%A0%87%E6%8D%A2%E9%A1%B9/verify_routing.py)
- [`无预设层数递归/priority_recursion.py`](computation/%E6%97%A0%E9%A2%84%E8%AE%BE%E5%B1%82%E6%95%B0%E9%80%92%E5%BD%92/priority_recursion.py)
- [`无预设层数递归/核验收尾阻断数.py`](computation/%E6%97%A0%E9%A2%84%E8%AE%BE%E5%B1%82%E6%95%B0%E9%80%92%E5%BD%92/%E6%A0%B8%E9%AA%8C%E6%94%B6%E5%B0%BE%E9%98%BB%E6%96%AD%E6%95%B0.py)

### 数据及其他文件

- [`按目标换项/routing_data.json`](computation/%E6%8C%89%E7%9B%AE%E6%A0%87%E6%8D%A2%E9%A1%B9/routing_data.json)
