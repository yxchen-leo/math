# Scope and attribution · 结论与署名

[All results](../CONTENTS.md) · [Proofs](../lean/CATALOGUE.md) · [Papers](Manuscripts.md) · [Notes](Research.md) · [Contributions](Contributions.md)

Each record concerns the proposition it states. A complete result can be a counterexample, a variant of a question or a deduction from a cited theorem. A partial result may have a complete proof for its restricted domain. The counts below describe records, including related papers and earlier versions. They do not measure priority, independent discoveries or the number of open problems resolved.

| Scope | Records | How to read it |
| --- | ---: | --- |
| `full` | 81 | The stated question or version has a written or formal argument. Check the statement and any cited results. |
| `partial` | 72 | A restricted family, reduction, comparison with literature or check of a known example. |
| `conditional` | 16 | The conclusion depends on specified inputs. The record identifies which ones are external or remain open. |
| `progress` | 3 | Intermediate research with a remaining gap. |
| `hybrid` | 2 | The manuscript combines a mathematical argument and finite computations. |
| `candidate` | 2 | A candidate argument that needs further checking. |
| `equivalence` | 1 | A proof that statements are equivalent, with the status of the equivalent problems recorded separately. |

## What has been checked

The [Lean catalogue](../lean/CATALOGUE.md) identifies the central proof interfaces. The count of 4,793 mapped declarations includes the 459 named comparison targets. The [public modules](../lean/Math/Library/README.md) and [intermediate steps](../lean/Math/Progress/README.md) also support other records. A link to a reusable module does not imply formalization of an entire paper.

The [material inventory](materials.json) covers 803 notes, 105 source archives containing 1,699 Lean files, and 109 sets of computation files. A single result can supply all three. Source archives may include older versions, common dependencies and imported statements. The [audit](Verification.md) verifies their file digests. An individual record specifies any stronger checks. The separate [edition comparison](Editions.md) concerns the rendered paper.

Selected computation checks in this edition include the [maximal code](../preprints/commutative-equivalence-maximal-codes/sources.md), [Stern moments](../preprints/stern-diatomic-growth-moments/sources.md), [Gegenbauer positivity](../preprints/gegenbauer-turan-positivity/sources.md), [optimal shifts](../preprints/gegenbauer-turan-optimal-shifts/sources.md) and [five-bit Sahi inequalities](../preprints/sahi-five-bit-inequality/sources.md). The [tree spectra](../preprints/tree-spectra-and-heights/sources.md), [tensor examples](../preprints/two-errors-in-tensor-conversion/sources.md) and [recurrence bound](../preprints/linear-bound-arithmetic-marks/sources.md) include independent Lean checks. The four files were compiled and replayed under the specified toolchains. The 53 axiom queries cover the named statements. Each record distinguishes those checks from the paper arguments.

Fifteen independent repositories retain their own histories. The [pinned ballistic deposition record](../preprints/ballistic-deposition/README.md) now includes the [programs and logs](../preprints/ballistic-deposition/sources.md) for nine groups of finite inequalities. The stochastic arguments and the estimates from dimension 1024 onward are in the paper. The full theorem has no Lean proof in this collection.

Public Palomar entries refer only to the fixed versions linked from the individual records. The collection has no collective Palomar review. The [Pollock record](../preprints/pollock-octahedral-conjecture/README.md) retains its nine historical statements with their original hypotheses. The central project imports none of that development.

## Credit and earlier versions

Research and formalization in this collection have involved collaboration with AI tools, including OpenAI Codex. The records preserve explicit bylines and the available per-project attribution. Where a signed byline was unavailable, the catalogue leaves the author list unassigned. The original headers, cited work and upstream contributors retain their credits. Consult the [source map](../notices/README.md) and individual files for adaptations.

The contribution index includes both proof submissions and edits to existing proofs. The research branches are cited by commit. A preprint, an accepted proof subgoal, a repository release and an automated editorial review provide different kinds of evidence. None by itself establishes priority.

## 阅读时怎样判断结论

先核对成果页的对象、量词和参数范围，再读证明。笔记为了保留推导过程，可能包含后来被否定的中间判断。原稿中的“本地”“已提交”“待复核”等时间性说法只描述写作时的状态。

- [格点三角形](../preprints/record-lattice-triangles/README.md)已有两项无条件纪录定理。证明中较早的有条件接口和论文里的进一步渐近式分别说明。
- [A279609](../preprints/oeis-a279609-rh/README.md)证明了单调性与 RH 等价。缩放后序列的反例不否定原命题。
- [A380494](../preprints/oeis-a380494-prime-order/README.md)区分已公开的素数逆序反例、他人的形式化和本组复核。遍历全部素数的问题单列。
- [卷积论证](../preprints/peng-cubic-convolution/README.md)的辐角步骤已有更正。一般情形依然缺少跨越奇点的论证。
- [三切片张量](../preprints/three-slice-secant-dimensions/README.md)和[单位根乘积极限](../preprints/roots-of-unity-product-limits/README.md)标为候选论证，请结合各自列出的待核实步骤阅读。
