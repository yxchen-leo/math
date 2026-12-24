# math 的组织方式

从[研究专题](../topics/README.md)查问题，从[论文目录](Manuscripts.md)找 PDF 和排版源文件，从[笔记目录](Research.md)查阶段性结果。复用形式化证明时，可直接进入[公共库](../lean/Math/Library/README.md)、[论文定理](../lean/CATALOGUE.md)或[阶段模块](../lean/Math/Progress/README.md)。

## 一项成果放在哪里

| 手头的材料 | 存放位置 | 对读者提供什么 |
| --- | --- | --- |
| 脱离原题依旧适用的定义、引理 | `lean/Math/Library/<Area>/<Tool>.lean` | 最小导入路径、假设和用法，登记于[公共库清单](../lean/Math/Library/index.json) |
| 可引用的已证命题、等价性或反例 | `lean/Math/<Area>/<Key>/Main.lean` | 由学科入口及 `Math.Results` 导出。独立核对的主声明逐项链接题面、证明和配置 |
| 同一篇论文的内部引理与计算 | 与 `Main.lean` 同目录，补充核算可用 `PaperChecks.lean` | 分文件复用。只有列进配置的名称才计为独立目标 |
| 可单独引用的已证步骤或条件推导 | `lean/Math/Progress/<Area>/…` | 按需导入，逐组写清得到什么、还差什么。允许先有步骤、后有论文 |
| 正式证明和阶段入口共同用到的专用论证 | `lean/Math/Support/<Area>/…` | 两边导入同一份实现。对外示例使用论文入口或阶段入口 |
| 固定版本的第三方源码 | `lean/Math/External/…` 和 [notices](../notices/README.md) | 来源提交、授权、原文件和适配记录。Lake 依赖另由[锁文件](../lean/lake-manifest.json)固定 |
| 一篇可阅读的论文 | `preprints/<slug>/paper.pdf`，连同 `tex/` 或 `renderer/` | 论文、复建入口和原始版本逐一对应，见[排版说明](Editions.md) |
| 已整理的研究笔记、条件推导和更正 | `preprints/<slug>/notes/` | 同目录上一级的 `notes.md` 列出阅读顺序，结论边界以成果页为准 |
| 独立源码和计算材料 | `preprints/<slug>/lean-sources.zip` 或 `computation/` | 分组列明依赖、文件摘要与实际重跑的范围 |
| 未整理试验和私人材料 | 本地工作区，草稿可放在被忽略的 `.local/drafts/` | 不进入公开目录、默认导入或对照目标 |

**按原命题判断证明范围。** 从 H 推出 P 的证明可以直接引用为一个蕴含。单独引用 P 还要验证 H。以[格点三角形](../lean/docs/lattice-triangle-records.md)为例，早期接口保留 H1、H2、H3，当前的 `LatticeTriangles.strict_comparison`、`record_conjectures` 和 `indexed_records` 已无条件证明。论文中关于增长界的进一步推论另列。

## 一份实现，多个入口

保留一个 [Lake 工程](../lean/lakefile.toml)和一套依赖锁。下图中箭头表示导入，省略 Mathlib 和具体学科名。

```text
Math ──────────┬─→ Math.Library ─→ 通用模块
               └─→ Math.Results ─→ 学科入口 ─→ Main 或 PaperChecks

论文模块 ────────→ Library、Support 或 External 中需要的文件
Math.Progress ─→ 阶段模块 ─→ Support 或 Library 中需要的文件
Math.Support.* ─→ 同层实现或 Library 中需要的文件

ComparatorChallenges.<Key> ─→ Mathlib
```

`Math.Library` 在本项目内只依赖本层。`Math.External` 保持上游代码之间的依赖。阶段模块可以引用其他阶段模块。论文入口不反向导入阶段模块，独立题面在单独的环境编译。默认 `import Math` 不加载阶段入口，共享的实现仍可经论文导入。

以[二进四环](../lean/docs/dyadic-four-cycles.md)为例，带符号展开属于[公共库](../lean/Math/Library/NumberTheory/SignedDigits.lean)。四因子乘积展开的[实现](../lean/Math/Support/Combinatorics/DyadicFourCycles.lean)供[阶段入口](../lean/Math/Progress/Combinatorics/DyadicFourCycles.lean)和[论文证明](../lean/Math/Combinatorics/DyadicFourCycles/CycleDigits.lean)共用。`CycleComparison.exists_digits` 同时是公共引理和论文对照目标。统计时按声明全名去重。

## 主题、稿件和证明各有自己的标识

1. [topics.json](../topics.json) 组织[专题导读](../topics/README.md)。一个主题可以关联多份稿件。例如[离散熵](../topics/discrete-entropy/README.md)同时收录论文、笔记和逐条 Lean 对照。明确指定主题后，目录工具会按记录生成专题页。
2. [preprints](../preprints/README.md) 中每个 `<slug>/result.json` 维护一项可引用成果。多个题号、同一论证的推论和阶段步骤可共用记录。独立续作另建记录，加入同一主题。只有阶段成果时可建 `scope=progress` 的研究记录，省略论文文件和 `lean` 对照配置，在 `progress` 中列出已核验的步骤。
3. 每个接入的证明组保留 `ComparatorChallenges/<Key>.lean`、同名 JSON 及 `Palomar/<Key>/formalization.yaml`。由这些文件生成[全库索引](../lean/formalization.yaml)，其中 `file` 和 `comparator_config` 相对于 `lean/`。全库索引只用于查找。登记版本另见各成果页。
4. 独立仓库保留自己的提交历史、版本、依赖锁与公开登记。本库同时收录其历史论文和相应源文件。清单中的 `source.revision` 对应当前引用的来源，`source.release_revision` 对应标签。若仅更新过说明，`comparison_revision` 还会保留原对照使用的论文修订。

## 从阶段步骤发展为论文定理

先把已核验的结论写成可单独导入的模块。以 [A279609](../lean/docs/oeis-a279609.md) 为例，H1、H2、H4 已无条件证明。化归使用非严格 Robin 界 H3（≤）。[A279609FromRobin.monotone](../lean/Math/Support/NumberTheory/OEISA279609/RobinReduction.lean) 接受 n > 5040 时的严格界（<），在证明内部将其放宽为 H3。原序列单调性与 RH 的等价性、H3 判据及缩放反例各有独立对照。

当论文也需要这个步骤时，若能脱离原题复用，就提取到 `Library`，否则把共用部分放入 `Support`。旧模块通过 `public import` 维持原路径，保留声明全名。若后来证明了所缺的假设，另写去掉该前提的新定理和题面，保留原条件结论。更新[历史](../history.md)时说明受影响的主题、版本和已核验范围。

按[维护流程](Workflow.md)重新生成目录并运行[验证](Verification.md)。本地生成、检查和复验均不发布成果。

## 结构参考

采用 [OpenAI math 固定版本的主题索引](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/CONTENTS.md)、[主题范围说明](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/docs/003.md)和[主声明到比较配置的对应方式](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/formalization.yaml)。本库维持既有模块名和固定依赖，四环工作用到的上游源码仍以[原始导入记录](../notices/dyadic-four-cycles/NOTICE)为准。
