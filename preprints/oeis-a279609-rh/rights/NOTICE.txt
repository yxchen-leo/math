# Attribution and reuse

## Manuscript

*The Riemann hypothesis and the Lagarias difference on colossally abundant numbers* was first issued on 11 December 2026. Copyright 2026 Chen Yanxi. All rights reserved for the editions dated 22 and 24 December 2026, including their text, figure, appendix, TeX sources and PDF. The software license below covers the Python program reproduced in Appendix A.

Earlier versions, including [Hexagon v5](https://hexagonmath.org/2612.01228v5) and the [corresponding GitHub revision](https://github.com/yxchen-leo/A279609-RH/tree/cb9a2d32f6ccfd371a2b6f5df8189b8ac381e0b6), were distributed under [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/). All rights previously granted under that license continue to apply to material from those versions.

## Software

Copyright 2026 Chen Yanxi for the new material. The Lean development, computation programs, verification and build scripts and workflows are licensed under the [Apache License, Version 2.0](LICENSE). The manuscript, TeX sources and PDF are excluded from the software license. The [Lean directory](lean/LICENSE-Apache-2.0.txt) includes a second copy of the license. Third-party materials retain their original notices, credits and licenses.

## Historical sequence data

The 22 observed integers come from Gene Ward Smith’s [OEIS A279609](https://oeis.org/A279609), [entry revision 14](https://github.com/oeis/oeisdata/blob/5d3c6f683f5e0f2876df39773b7e49710c4f5f80/seq/A279/A279609.seq), published by [The OEIS Foundation Inc.](https://github.com/oeis/oeisdata) under [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/). The historical data retain those terms. [HistoricalRows.lean](lean/HistoricalRows.lean) transcribes the values in order as integer literals. [The CSV](computations/data/positions.csv) uses one-based ranks and records the formula minus the displayed value. The [comparison](computations/README.md) distinguishes these data from the independently computed floors.

## Formalization

- [Gene Ward Smith, OEIS A279609](https://oeis.org/A279609) recorded the sequence, the monotonicity conjecture and the stronger scaled question. See also [A004490](https://oeis.org/A004490).
- [rantech-za](https://github.com/lefttosolve2/open-math-agents/pull/124977) contributed the Lean statement. yxchen-leo contributed the [original reduction](https://github.com/lefttosolve2/open-math-agents/pull/227278) and the proofs of [H1](https://github.com/lefttosolve2/open-math-agents/pull/262051), [H2](https://github.com/lefttosolve2/open-math-agents/pull/262049) and [H4](https://github.com/lefttosolve2/open-math-agents/pull/262048). The companion file combines these sources and defines monotonicity as a proposition. The [original project](https://github.com/lefttosolve2/open-math-agents) uses the Apache License 2.0.
- [Jonas Whidden, Robin1984](https://github.com/kimihiro64/Robin1984/tree/5ce18bf3487c68d9353276ef5811057f60d17808) supplies the large-height implication of RH, a finite Robin bound starting at 7,560, existence of maximizers, bounds for the Lagarias expression and the Nicolas–Landau oscillation results. The argument in [Reverse.lean](lean/Reverse.lean) adapts the upstream Lagarias converse to an eventual upper bound with an arbitrary constant. The upstream software uses the Apache License 2.0.
- [PrimeNumberTheoremAnd contributors](https://github.com/kimihiro64/PrimeNumberTheoremAnd/tree/f8f58c749d6cde8a641348fcd5e4702993651cd6) supplied the analytic number theory development used by Robin1984. The [ported sources](lean/PrimeNumberTheoremAnd) and [Robin1984 subset](lean/Robin1984) are distributed under Apache-2.0. Original notices are retained. The [porting notes](lean/PORTING.md) describe the changes.
- [Replay.lean](lean/Replay.lean) adapts the [Lean 4.33.1 checker](https://github.com/leanprover/lean4/blob/v4.33.1/src/LeanChecker.lean) by Kim Morrison and Sebastian Ullrich. It uses explicit module names in place of filesystem discovery. The original copyright notice is retained. The [group replay driver](scripts/GroupReplay.lean) adapts the same checker to replay local modules in dependency order on Lean 4.35.0.

OpenAI Codex assisted with the mathematical arguments, Lean and Python code, and most of the English manuscript. The scope of the formal checks and the human verification disclosure appear in Section 8.
