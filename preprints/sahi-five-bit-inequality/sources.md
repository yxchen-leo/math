# Two restricted forms of a signed cycle inequality

[成果与核验范围](README.md) · [总目录](../../CONTENTS.md) · [研究笔记](notes.md)

[文件摘要与归档清单](materials.json)

## 独立 Lean 源码

[下载源文件](lean-sources.zip) · 1 个 Lean 文件 · [各文件的 SHA-256](materials.json)

```text
b61b08b7331dc227df6b68c9599d5ff1995cda18bb6dab822b44dd0a92962a49  lean-sources.zip
```

请先阅读压缩包内的 `INDEX.txt`。不同阶段的文件可能复用同一模块名，也可能需要不同的工具链。包中保留原始目录和上游声明，合计文件数包含辅助模块和重复版本。各定理的假设以源码为准。

这些独立源码与中央 [Lean 工程](../../lean/) 分开存放。中央工程的编译及重放范围见[核验说明](../../docs/Verification.md)。

源码涉及的外部模块前缀包括 `Init`。所需的具体模块以各文件的 `import` 为准。

## 计算材料

[浏览计算目录](computation/) · 12 个文件

已重算五比特计数及重叠盒子计数，运行了打包整数检查和三个 C 程序。另以 Lean 4.33.1 编译并重放 `SahiDigits.valid`。该引理只处理数位步骤。

在 `computation/` 下运行以下命令。第一条需要 Lean 4.33.1，第二条需要 python-flint 和 C 编译器。使用 Windows 版 Lean 自带的 Clang 时，第二条加 `--cc clang --lean-bundled`。

```sh
python scripts/verify.py --lean
python scripts/verify.py --packed --c
```

早期程序和数据保留各自的适用范围。清单核对文件内容，未逐一重跑的程序仅作研究记录。若原文依赖外部库、上游项目或未收录的数据，请依照对应版本准备环境。

### 程序

- [`computations/fair5.c`](computation/computations/fair5.c)
- [`computations/fairgen.py`](computation/computations/fairgen.py)
- [`computations/packed5.py`](computation/computations/packed5.py)
- [`computations/sahicheck.c`](computation/computations/sahicheck.c)
- [`computations/triggercheck.c`](computation/computations/triggercheck.c)
- [`scripts/verify.py`](computation/scripts/verify.py)

### 数据及其他文件

- [`computations/requirements.txt`](computation/computations/requirements.txt)
- [`verification/SHA256SUMS`](computation/verification/SHA256SUMS)
- [`verification/fair5out.txt`](computation/verification/fair5out.txt)
- [`verification/packed5.txt`](computation/verification/packed5.txt)
- [`verification/sahicheck.txt`](computation/verification/sahicheck.txt)
- [`verification/triggercheck.txt`](computation/verification/triggercheck.txt)
