# Triangles in polynomial lobes

[成果与核验范围](README.md) · [总目录](../../CONTENTS.md) · [研究笔记](notes.md)

[文件摘要与归档清单](materials.json)

## 独立 Lean 源码

[下载源文件](lean-sources.zip) · 9 个 Lean 文件 · [各文件的 SHA-256](materials.json)

```text
d329bd2b3d022c791649fb2a56891983e6e72afd6659953740e62c2cfc2eb461  lean-sources.zip
```

请先阅读压缩包内的 `INDEX.txt`。不同阶段的文件可能复用同一模块名，也可能需要不同的工具链。包中保留原始目录和上游声明，合计文件数包含辅助模块和重复版本。各定理的假设以源码为准。

此处收录研究过程中的版本。查阅独立仓库的正式证明时，请按[成果说明](README.md)中的固定提交取源码。

这些独立源码与中央 [Lean 工程](../../lean/) 分开存放。中央工程的编译及重放范围见[核验说明](../../docs/Verification.md)。

源码涉及的外部模块前缀包括 `Mathlib`、`OMAStatements`。所需的具体模块以各文件的 `import` 为准。

保留的源文件列有上游贡献者或作者，包括 `para1lel`、`yxchen-leo`。具体署名及许可见各文件的头部和压缩包内的说明。

## 计算材料

[浏览计算目录](computation/) · 4 个文件

早期程序和数据保留各自的适用范围。清单核对文件内容，未逐一重跑的程序仅作研究记录。若原文依赖外部库、上游项目或未收录的数据，请依照对应版本准备环境。

### 程序

- [`audit_cover.py`](computation/audit_cover.py)
- [`centre.py`](computation/centre.py)
- [`regression.py`](computation/regression.py)
- [`verify_exact.py`](computation/verify_exact.py)
