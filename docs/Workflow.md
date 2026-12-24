# 新成果的组织与修订

先按[仓库结构](Structure.md)判断材料属于[公共依赖](../lean/Math/Library/README.md)、[论文定理](../lean/CATALOGUE.md)还是[阶段性成果](../lean/Math/Progress/README.md)。[主题总表](../CONTENTS.md)与[逐项核验](Palomar.md)共用成果记录。

## 1　确定研究对象和范围

每篇可独立引用的论文或结果使用一个稳定的英文短名。目录用小写字母、数字和连字符，Lean 模块名采用 PascalCase。名字优先说明数学对象。若直接围绕一条 OEIS 序列，可以用 `oeis-a279609-rh` 与 `OEISA279609`。MathOverflow、OEIS 和 arXiv 编号写入关联问题字段，可同时列出多个。一个主定理和它的几个推论通常可以共用一项记录。

| 情形 | 存放位置 | 数学边界 |
| --- | --- | --- |
| 已有证明的新通用工具 | `lean/Math/Library/<Area>/` | 假设尽量独立，避免反向依赖具体论文 |
| 有完整证明的论文结论 | `lean/Math/<Area>/<Key>/Main.lean` | 明确核心声明、辅助引理、适用范围与证明来源 |
| 已证局部结果或带前提的推导 | `lean/Math/Progress/<Area>/` | 写明条件和仍然缺失的步骤 |
| 未核验的研究、私人笔记或账号信息 | 独立研究工作区 | 公开目录只收录决定公开的内容 |

## 2　创建本地草稿

[topics.json](../topics.json) 每个主题只维护标题、研究问题、成果短名列表 `records` 和可选的重点声明说明 `highlights`。未列出的记录自动单独成页。续作使用新短名，在原主题加入该短名即可。每个短名只归入一个主题。重点声明必须是该主题中实际启用的比较目标。

在仓库根目录运行以下示例。示例只说明录入方式，应换成真实的研究对象和摘要。

```sh
python tools/new.py example-bounds --title "Bounds for a finite sum" --area Analysis --question "Research note" --summary "An estimate under a finite-support hypothesis." --scope progress
```

命令只在 Git 忽略的 `.local/drafts/example-bounds/` 写入一份 `result.json`，不会覆盖已有成果。用一个或多个 `--author` 填写核实的署名，或在整理时补充。一个尚未完成的问题也能收录严格证明的局部命题。请给出准确的结论、假设及未解决部分。

确认适合公开后，将记录放在 `preprints/<slug>/result.json`。每项 `README.md` 由目录工具生成。独立项目保留来源仓库与固定提交，已有 Release 的条目同时记录标签和对应提交。若无独立仓库，直接填写本库内的相对路径。

- `status` 可选 `research`、`preprint`、`published`、`withdrawn`。现有的 published 表示软件和论文已在公开仓库发布，不能据此认定通过同行评议。
- `scope` 可选 `full`、`partial`、`conditional`、`equivalence`、`hybrid`、`progress` 或 `candidate`。参见[范围说明](Scope.md)。`summary` 和 `summary_zh` 陈述准确题面，`coverage` 说明依赖、空缺和验证边界。
- 核对论文、源文件、计算材料和上游代码的分发条件，保留署名和许可。原文没有明确署名时，可用 `authors: []` 和 `byline: "unlisted"` 记录，不推定来源。
- 新增论文时，记录 `source.local_paper` 和 `source.local_source`、页数、SHA-256 及 [manuscripts.json](manuscripts.json) 中的文件清单。只收录已完成的内容。需要增加排版步骤时，同步更新[复建工具](../tools/papers.py)和[说明](Editions.md)。
- 早期研究笔记、独立源码和计算文件以成果为单位存放。已有材料清单的记录应同步更新文件级 `materials.json` 及[总清单](materials.json)。核对过源文件和上下文后再刷新摘要。对新阶段保留题面差别与历史更正。

## 3　接入共享库或阶段性模块

参考 [四因子展开](../lean/Math/Progress/Combinatorics/DyadicFourCycles.lean) 的做法，先从 [公共工具](../lean/Math/Library/NumberTheory/SignedDigits.lean) 导入已证明的展开，再证明当前问题专属的结论。这样另一个项目可以复用通用部分。

1. 新文件从 `module` 开始。在需要公开的接口使用 `public import` 和适当的公开声明。命名空间以数学主题为主。已有公开 Lean 声明尽量保留原名。
2. 通用工具纳入 [Math.Library](../lean/Math/Library.lean)。在[清单](../lean/Math/Library/index.json)填写模块名、标题、适用条件和公开声明的全名与用途。论文定理从学科入口导出，通过 [Math.Results](../lean/Math/Results.lean) 汇总。新增学科时同步增加其入口。
3. 在 [Math.Progress](../lean/Math/Progress.lean) 导出已核验的中间结论。参照 [A279609 的记录](../preprints/oeis-a279609-rh/result.json)，在 `progress` 中写清 `kind`、`module`、`declarations`、`claim` 与 `boundary`。有额外未解决前提的推导用 `conditional`，已证步骤用 `proved-step`。同一模块可按结论分组，每个声明只列一次。可用 `summary_zh` 说明结论及边界。
4. 论文与阶段入口需要共用证明时，将通用工具提取到 `Math.Library`，专用论证放在 `Math.Support`，由两边导入。保留旧入口和声明名。若定义与阶段入口分开，填入 `implementation` 指向定义模块。
5. 为新声明使用明确的数学对象或题号命名空间。不同论文里同名的辅助声明在单项编译时都可能通过，合并导入时才发生冲突。三个原仓库中的 `OMA.solution` 已分别放入对应的题号命名空间。MO 484017 也采用题号区分 `OMA.disproof`。新论文接入后要执行一次 `lake build Math Math.Progress` 和 `python tools/check_imports.py`，后一个命令在仓库根目录运行。
6. 从外部项目移入代码时，记录来源、精确提交、许可、修改内容和必要的版权声明。不要把不同 Lean 版本的编译产物混用。

## 4　准备可独立核验的结果

在 `lean/ComparatorChallenges/` 增加同名的 `<Key>.lean` 和 `<Key>.json`。在 `lean/Palomar/<Key>/formalization.yaml` 记录该项的真实来源、AI 使用情况、已证明及未形式化部分。配置与命题应指向这项结果本身，不要让该项导入全库。可参考 [完整成果记录](../preprints/planar-cosine-sums/result.json) 的 `lean` 字段。

```json
{
  "project": "lean",
  "config": "lean/ComparatorChallenges/PlanarCosineSums.json",
  "metadata": "lean/Palomar/PlanarCosineSums/formalization.yaml"
}
```

上面只展示路径结构。新成果应换用自己的配置名、目标和文献。若还没有独立命题，可以只收录论文或阶段性成果，不填写 `lean` 字段。

## 5　生成目录和复核

```sh
python tools/catalogue.py sync
python tools/audit.py
python tools/explore.py
python -m unittest discover -s tests
```

修改源码后重新生成题面和证明行号。目录工具维护 `CONTENTS.md`、各成果页、`lean/docs/` 主题页、公共库和阶段成果说明、`lean/CATALOGUE.md` 及全库 YAML。修改主题短名或合并主题时，检查旧页面并保留必要的跳转。打开 `build/index.html` 检查检索、导入示例及外部登记的覆盖范围。离线页不随 Git 提交。

按 [验证指南](Verification.md) 构建有关模块，核查声明和公理，再按 [登记指南](Palomar.md) 判断是否适合送审。更新 [history.md](../history.md) 时区分论文修订、代码调整、正式化新增目标和公开登记。遇到撤回，请将 `status` 改为 `withdrawn`，写明 `withdrawal`，保留原文链接和解释，并从当前证明入口及启用的对照配置中移除失效的声明。旧提交保留历史记录。
