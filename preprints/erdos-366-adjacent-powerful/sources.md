# Two adjacent integers with restricted exponents

[成果与核验范围](README.md) · [总目录](../../CONTENTS.md) · [研究笔记](notes.md)

[文件摘要与归档清单](materials.json)

## 独立 Lean 源码

[下载源文件](lean-sources.zip) · 46 个 Lean 文件 · [各文件的 SHA-256](materials.json)

```text
94f544499e2f46ed8efede43678544dbec1946bf7fb557424d58f3d6dfca9d35  lean-sources.zip
```

请先阅读压缩包内的 `INDEX.txt`。不同阶段的文件可能复用同一模块名，也可能需要不同的工具链。包中保留原始目录和上游声明，合计文件数包含辅助模块和重复版本。各定理的假设以源码为准。

这些独立源码与中央 [Lean 工程](../../lean/) 分开存放。中央工程的编译及重放范围见[核验说明](../../docs/Verification.md)。

源码涉及的外部模块前缀包括 `FormalConjecturesForMathlib`、`Lean`、`Mathlib`、`OAI`。所需的具体模块以各文件的 `import` 为准。

## 计算材料

[浏览计算目录](computation/) · 29 个文件

早期程序和数据保留各自的适用范围。清单核对文件内容，未逐一重跑的程序仅作研究记录。若原文依赖外部库、上游项目或未收录的数据，请依照对应版本准备环境。

### 程序

- [`audit_descent.py`](computation/audit_descent.py)
- [`综合研究/audit_bulk.py`](computation/%E7%BB%BC%E5%90%88%E7%A0%94%E7%A9%B6/audit_bulk.py)
- [`综合研究/audit_cases.py`](computation/%E7%BB%BC%E5%90%88%E7%A0%94%E7%A9%B6/audit_cases.py)
- [`综合研究/axes.c`](computation/%E7%BB%BC%E5%90%88%E7%A0%94%E7%A9%B6/axes.c)
- [`综合研究/bands.py`](computation/%E7%BB%BC%E5%90%88%E7%A0%94%E7%A9%B6/bands.py)
- [`综合研究/class_number.py`](computation/%E7%BB%BC%E5%90%88%E7%A0%94%E7%A9%B6/class_number.py)
- [`综合研究/gen_farey.py`](computation/%E7%BB%BC%E5%90%88%E7%A0%94%E7%A9%B6/gen_farey.py)
- [`综合研究/gen_fermat.py`](computation/%E7%BB%BC%E5%90%88%E7%A0%94%E7%A9%B6/gen_fermat.py)
- [`综合研究/hybrid.c`](computation/%E7%BB%BC%E5%90%88%E7%A0%94%E7%A9%B6/hybrid.c)
- [`综合研究/ideals.c`](computation/%E7%BB%BC%E5%90%88%E7%A0%94%E7%A9%B6/ideals.c)
- [`综合研究/moments.c`](computation/%E7%BB%BC%E5%90%88%E7%A0%94%E7%A9%B6/moments.c)
- [`综合研究/pade.py`](computation/%E7%BB%BC%E5%90%88%E7%A0%94%E7%A9%B6/pade.py)
- [`综合研究/pell.c`](computation/%E7%BB%BC%E5%90%88%E7%A0%94%E7%A9%B6/pell.c)
- [`综合研究/pell_audit.py`](computation/%E7%BB%BC%E5%90%88%E7%A0%94%E7%A9%B6/pell_audit.py)
- [`综合研究/pell_closure.py`](computation/%E7%BB%BC%E5%90%88%E7%A0%94%E7%A9%B6/pell_closure.py)
- [`综合研究/period.c`](computation/%E7%BB%BC%E5%90%88%E7%A0%94%E7%A9%B6/period.c)
- [`综合研究/period_audit.py`](computation/%E7%BB%BC%E5%90%88%E7%A0%94%E7%A9%B6/period_audit.py)
- [`综合研究/prime_endpoint.py`](computation/%E7%BB%BC%E5%90%88%E7%A0%94%E7%A9%B6/prime_endpoint.py)
- [`综合研究/sections.c`](computation/%E7%BB%BC%E5%90%88%E7%A0%94%E7%A9%B6/sections.c)
- [`综合研究/unit_sieve.py`](computation/%E7%BB%BC%E5%90%88%E7%A0%94%E7%A9%B6/unit_sieve.py)
- [`综合研究/validate.py`](computation/%E7%BB%BC%E5%90%88%E7%A0%94%E7%A9%B6/validate.py)
- [`综合研究/validate_axes.py`](computation/%E7%BB%BC%E5%90%88%E7%A0%94%E7%A9%B6/validate_axes.py)
- [`综合研究/verify_powers.py`](computation/%E7%BB%BC%E5%90%88%E7%A0%94%E7%A9%B6/verify_powers.py)

### 数据及其他文件

- [`adjacent.json`](computation/adjacent.json)
- [`calibration.json`](computation/calibration.json)
- [`mordell.json`](computation/mordell.json)
- [`support.json`](computation/support.json)
- [`thue.json`](computation/thue.json)
- [`综合研究/证书/factor-tests.json`](computation/%E7%BB%BC%E5%90%88%E7%A0%94%E7%A9%B6/%E8%AF%81%E4%B9%A6/factor-tests.json)
