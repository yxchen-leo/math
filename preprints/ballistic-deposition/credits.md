# Sources, scope and credit

[Paper](paper.pdf) · [Proof by dimension](notes/01.md) · [Target correspondence](formalization.yaml) · [中文说明](notes/02.md)

## The original question

Sourav Chatterjee proves existence of a stationary probability law for the pinned process. His [Conjecture 1.4](https://arxiv.org/pdf/2110.10294#page=5) asks for multiplicity. See also [the published article](https://doi.org/10.1002/rsa.21116). We consider the same integer heights on the full lattice in every positive dimension and the same rate-one deposition at each site. The initial data are not required to be bounded.

The [Left to Solve formulation](https://github.com/lefttosolve2/open-math-agents/blob/c7ff787aab14d45d3daea4f7bb9f2e9d1522b597/statements/arxiv-2110.10294.lean) quantifies over every nonnegative real time, every finite set of sites and every prescribed height configuration. It asks for two different probability measures supported on fields vanishing at the origin. The cylinder limit in that formulation agrees with semigroup invariance, by the finite determining paths in Section 2 and the word probabilities explained in Section 10.1. A box permits rings only inside it and still reads exterior heights. The empty word gives the transition at time zero. The theorem in the manuscript also separates every pair of subsequential occupation limits from the two specified initial states.

## Previous contributions

The speed comparison and the strategy for high dimensions build on work published by [dzako](https://github.com/dzako) at Left to Solve. The first [pull request 277452](https://github.com/lefttosolve2/open-math-agents/pull/277452) includes a reduction and proofs of two subgoals. The subsequent [pull request 337490](https://github.com/lefttosolve2/open-math-agents/pull/337490) refines the reduction of the probabilistic argument. These links identify the contributions. They do not imply that either author reviewed this manuscript.

The contribution developed here consists of the occupation-limit argument using a nonnegative difference, the bounds for the outstanding dimensions and the checks of their finite inequalities. Read the [mathematical argument](notes/01.md) together with the [computation guide](sources.md). No claim of priority is made.

## Authorship and use of AI

Chen Yanxi (陈彦熹, [yxchen-leo](https://github.com/yxchen-leo)) directed the research and authorized this publication. OpenAI Codex (`gpt-6.3-astra`) was used extensively for mathematical development, drafting, implementation, execution of checks and preparation of the original project. The publication record does not attest to human verification of each argument or to an independent review.

The [board receipt](provenance/LTS.json) documents the public posting and comparison of the texts. There is no Lean proof of this theorem in this repository. Neither the board receipt nor the program outputs establish a formal acceptance by Left to Solve.

## Citation and edition history

Cite Chen Yanxi, *Nonuniqueness of stationary laws for pinned ballistic deposition*, research manuscript, version 1.0.0, December 2026. [BibTeX](citation.bib) and [CITATION.cff](CITATION.cff) link to the paper. For the computation, also record the Git commit of this collection.

- On 23 December 2026 UTC the author posted an outline and an [eleven-part argument](provenance/board-proof.txt) on Left to Solve. The [posting record](provenance/LTS.json) gives the identifiers and digests. The manuscript expands the probability argument and construction of the finite inequalities.
- The original standalone edition used commit `a6aed9290b5c8215230da6a13ca3b8c918929c4b`. Its original PDF had SHA-256 `d1975b53be3705167260320badce598b4d74cbae096d53ed9f7f0bd898942b1a`.
- This edition updates links and execution paths. The [manuscript manifest](../../docs/manuscripts.json) records the rebuilt PDF and TeX digests. The 23 program and header files have the same digests as the [original run](computation/records/reproduction.json). The two archived sets of commands use historical paths. See the [current instructions](sources.md).

## Terms

The [original notice](rights/NOTICE.txt) and [Apache 2.0 license](rights/LICENSE.txt) are preserved verbatim. The former `computations/` directory is now [computation/verification/](computation/verification/). The software license covers the programs. Chen Yanxi retains all rights to the manuscript, TeX sources, PDF and explanatory text. Third-party contributions retain their own terms.
