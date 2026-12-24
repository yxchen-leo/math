# Order five and equality in a margin inequality

[成果与核验范围](README.md) · [总目录](../../CONTENTS.md) · [研究笔记](notes.md)

[文件摘要与归档清单](materials.json)

## 独立 Lean 源码

[下载源文件](lean-sources.zip) · 10 个 Lean 文件 · [各文件的 SHA-256](materials.json)

```text
d9feb1593806ab42183761831f8e20f0735c6d93ca07d224552750025cb08748  lean-sources.zip
```

请先阅读压缩包内的 `INDEX.txt`。不同阶段的文件可能复用同一模块名，也可能需要不同的工具链。包中保留原始目录和上游声明，合计文件数包含辅助模块和重复版本。各定理的假设以源码为准。

这些独立源码与中央 [Lean 工程](../../lean/) 分开存放。中央工程的编译及重放范围见[核验说明](../../docs/Verification.md)。

源码涉及的外部模块前缀包括 `HKV28`、`Mathlib`。所需的具体模块以各文件的 `import` 为准。

## 计算材料

[浏览计算目录](computation/) · 15 个文件

早期程序和数据保留各自的适用范围。清单核对文件内容，未逐一重跑的程序仅作研究记录。若原文依赖外部库、上游项目或未收录的数据，请依照对应版本准备环境。

### 程序

- [`audit_four.py`](computation/audit_four.py)
- [`check_forest.py`](computation/check_forest.py)
- [`check_four.py`](computation/check_four.py)
- [`check_recursions.py`](computation/check_recursions.py)
- [`check_three.py`](computation/check_three.py)
- [`五阶/audit_five.py`](computation/%E4%BA%94%E9%98%B6/audit_five.py)
- [`五阶/check_five.py`](computation/%E4%BA%94%E9%98%B6/check_five.py)

### 数据及其他文件

- [`三阶独立核验.json`](computation/%E4%B8%89%E9%98%B6%E7%8B%AC%E7%AB%8B%E6%A0%B8%E9%AA%8C.json)
- [`五阶/audit_five.json`](computation/%E4%BA%94%E9%98%B6/audit_five.json)
- [`五阶/check_five.json`](computation/%E4%BA%94%E9%98%B6/check_five.json)
- [`五阶/交叉核验.json`](computation/%E4%BA%94%E9%98%B6/%E4%BA%A4%E5%8F%89%E6%A0%B8%E9%AA%8C.json)
- [`四阶交叉核验.json`](computation/%E5%9B%9B%E9%98%B6%E4%BA%A4%E5%8F%89%E6%A0%B8%E9%AA%8C.json)
- [`四阶有限证明数据.json`](computation/%E5%9B%9B%E9%98%B6%E6%9C%89%E9%99%90%E8%AF%81%E6%98%8E%E6%95%B0%E6%8D%AE.json)
- [`森林情形枚举.json`](computation/%E6%A3%AE%E6%9E%97%E6%83%85%E5%BD%A2%E6%9E%9A%E4%B8%BE.json)
- [`递推反例核验.json`](computation/%E9%80%92%E6%8E%A8%E5%8F%8D%E4%BE%8B%E6%A0%B8%E9%AA%8C.json)
