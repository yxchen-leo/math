# A linear lower bound for distinct arithmetic marks

[成果与核验范围](README.md) · [总目录](../../CONTENTS.md) · [研究笔记](notes.md)

[文件摘要与归档清单](materials.json)

## 独立 Lean 源码

[下载源文件](lean-sources.zip) · 1 个 Lean 文件 · [各文件的 SHA-256](materials.json)

```text
3eda38c1d4c87a8453300d2b5026390f0aad93c2723f703bc64974a7b2970345  lean-sources.zip
```

请先阅读压缩包内的 `INDEX.txt`。不同阶段的文件可能复用同一模块名，也可能需要不同的工具链。包中保留原始目录和上游声明，合计文件数包含辅助模块和重复版本。各定理的假设以源码为准。

本次用 Lean 4.33.1 编译并以 `leanchecker` 重放了 `LinearMarks.lean`。10 项公理查询仅涉及 `propext`、`Classical.choice` 和 `Quot.sound`。这里的定理给出加权递推的标记数下界。应用到 A351871 时仍需另外分析轨道。

这些独立源码与中央 [Lean 工程](../../lean/) 分开存放。中央工程的编译及重放范围见[核验说明](../../docs/Verification.md)。

源码涉及的外部模块前缀包括 `Mathlib`。所需的具体模块以各文件的 `import` 为准。
