# Palomar 送审与版本管理

本库沿用 [OpenAI math 的单库方式](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/README.md)，把学科模块、论文成果和独立命题分开。Palomar 每次审查一个 Comparator 配置，因此同一项目下每项结果另有一份元数据。

**现有登记保持原位置。** 这里重组的历史成果用于复用和回归测试。原仓库公开登记不会因为本地导入而迁移到 `math`。除非有独立的新成果和清楚的来源关系，不要重复登记已有结果。

## 一次选定一个结果

以下是平面余弦和的本地检查示例。路径均从仓库根目录开始。

| 送审字段 | 本地对应物 |
| --- | --- |
| `project_path` | `lean` |
| `comparator_config_path` | [lean/ComparatorChallenges/PlanarCosineSums.json](../lean/ComparatorChallenges/PlanarCosineSums.json) |
| `formalization_metadata_path` | [lean/Palomar/PlanarCosineSums/formalization.yaml](../lean/Palomar/PlanarCosineSums/formalization.yaml) |
| 命题模块 | [ComparatorChallenges.PlanarCosineSums](../lean/ComparatorChallenges/PlanarCosineSums.lean) |
| 证明模块 | [Math.Analysis.PlanarCosineSums.Main](../lean/Math/Analysis/PlanarCosineSums/Main.lean) |
| 目标 | 读取上述 JSON 的 `theorem_names`，按原有顺序核对 |

从根目录执行 `python tools/plan.py PlanarCosineSums` 可查看核对单。该命令只读取本地文件。它不会向 GitHub 或 Palomar 发送任何请求，亦不会推断登录身份或批准登记。

## 固定身份和版本

1. 对于新成果，选择稳定的英文模块名。Palomar 的登记身份由小写的 GitHub 仓库名、项目路径及 Comparator 配置路径确定。论文标题、分支名和软件版本可以独立演变。首次登记后，尽量保留配置路径。
2. 新版送审前，按 [官方协议](https://submit.palomar-registry.org/llms.txt) 核查公开身份与历次提交。若身份唯一且提交不同，使用对应的 `existing_id`。身份歧义或提交已登记时停下核对。原来的独立仓库和未来的 `math` 属于不同身份，不要把旧编号直接填进新仓库的请求。
3. 发布前先整理 Git 提交，保持工作区干净。送审需使用公开仓库可达的完整 40 位提交号。只在本地构建时，不填远端地址，也不提交。
4. 对**同一仓库、提交和路径**运行 Palomar 官方完整工作流。外部仓库调用时选 `mode: full` 和 `execution_profile: palomar-standard-v1`。固定同一个 `PalomarSubmission` 提交到工作流引用和 `pipeline_commit`。提交者与项目的关系必须由本人确认。
5. 代理送审使用官方的 GitHub 写权限证明流程。不要用代理驱动网页登录。机械验证和自动评审均有独立状态。作者需要先阅读实际评审，再决定是否同意公开提交、评审意见及不可变归档。登记后，检查公开版本、源码 SHA 和归档，再更新本地来源记录。

## 登记后如何记录

历史项目的 `source.registration` 指向独立仓库，搭配 `source.repository` 使用。未来在本库首次公开并登记的新成果，在该项 `result.json` 的顶层添加 `registration`。如果同一项同时有历史来源和本库的新记录，页面会分别显示两份登记。两个不同仓库的记录不能共用编号。

| 字段 | 应填写的信息 |
| --- | --- |
| `repository` | 实际登记的公开仓库，采用 `owner/name` 格式 |
| `project`、`config` | 登记对应的项目和配置路径，与本项 `lean` 字段一致 |
| `id`、`version` | 在公开记录中核对过的完整编号和正整数版本 |
| `commit` | 经过验证的完整 Git 提交号 |
| `targets` | 当时实际验证的定理名列表。当前开发版新增的目标要等新版登记后再增加 |

更新后运行 `python tools/catalogue.py sync`、`python tools/audit.py` 和 `python tools/explore.py`。在历史记录中保留旧版链接。尚在排队或评审中的送审不会计入公开登记。

## 整仓检查

- 参考当前 [最低工具链](https://github.com/PalomarRegistry/PalomarSubmission/blob/c18d9ea8e9c24a9e334bc0e6c0900b241162ea92/toolchains.json) 和 [提交规范](https://github.com/PalomarRegistry/PalomarPolicy/blob/12dfdf712ddf2a51e3663b768ca4980a0a02583b/CONTRIBUTING.md#2-prepare-an-ordinary-submission)。本次参考版本的最低要求为 v4.35.0-rc2。本库固定在 v4.35.0。正式送审前重新核对平台当前要求。
- 根目录保留软件的 Apache-2.0 许可证。已收录的独立来源论文另有固定提交、文件摘要和原始署名。归档源码包是历史研究材料。选择送审提交时，逐一核对全树的许可、体积、文件类型与平台要求。
- 选定项目有一个 Lakefile、工具链和提交的依赖锁。扫描范围覆盖**整个提交**，包括工具目录和没有被导入的 Lean 文件。除 `lakefile.lean` 的模块头例外，每个 Lean 文件都应使用模块系统。单文件不超过 10,000 行。不要提交符号链接、构建缓存和未完成的试验。
- Challenge 与 Solution 的模块名必须不同，首段不能与依赖冲突。Challenge 硬上限 1,000 行、100 KiB，超过 300 行或 32 KiB 会触发警告。这里独立命题只导入 Mathlib，只有挑战文件按目标保留占位符。
- 每个配置的 `theorem_names` 非空，并与所选元数据中的主结果一致。明确量词、定义、前提、边界、原文位置和署名。正式证明只使用许可范围内的公理。文字证明、有限计算、部分形式化、条件结果须分别描述。
- [多项目和路径约定](https://github.com/PalomarRegistry/PalomarPolicy/blob/12dfdf712ddf2a51e3663b768ca4980a0a02583b/CONTRIBUTING.md#L840-L859) 允许指定非默认的元数据路径，文件名须为 `formalization.yaml`。本库的 [全库目录](../lean/formalization.yaml) 仅用于检索，送审务必选择单项元数据。

## 依据

目录结构参考 [OpenAI 的成果目录](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/CONTENTS.md) 与 [Comparator 目录](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/ComparatorChallenges)。验证要求依据 [Palomar 提交指南](https://palomar-registry.org/how-to-submit)、[官方代理协议](https://submit.palomar-registry.org/llms.txt)、[正式规范](https://github.com/PalomarRegistry/PalomarPolicy/blob/12dfdf712ddf2a51e3663b768ca4980a0a02583b/docs/specification.md) 与 [v0.4 元数据标准](https://github.com/mathlib-initiative/formalization.yaml/tree/99c678e569c7c4c0772db297c5ddd5e4c9b6322e)。自动评审不能替代学术同行评议。
