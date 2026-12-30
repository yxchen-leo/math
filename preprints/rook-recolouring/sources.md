# Lean verification of the rook graph example

[Paper](paper.pdf) · [TeX](tex/main.tex) · [Lean sources and checker](lean-sources.zip)

The source is [Joret, Micek, Reed and Smid](https://doi.org/10.37236/9659), pp. 3–7. Each invocation of Algorithm 1 redraws the entire open neighbourhood. The recursive test uses distance at most two for B and at most three for Z. The formal model takes the all-blank initial state, the ordinary palette of size ⌊3Δ/(2 log Δ)⌋, and L = Δ^(1/4).

* RookBasic, RookStep and RookValid describe the graph, lists, flaws, permitted moves and validity of states.
* RookPeel and RookRectangle prove the rainbow line property and the count of flawed blanks. The key declaration is Rook.square_bound.
* RookRun, RookTail, RookScale and RookExample formalize the recursion and the finite tail probabilities. Rook.counterexample rules out every finite return. It proves that for every position-based tie policy the probability of reaching k steps is one for each finite k.
* RookBasic also covers two-colourability. The conclusion concerns Lemma 8 and does not determine Theorem 1 or Corollary 2.

Extract the archive in a new directory. Use Python 3 and the pinned Lean 4.33.1 environment. Fetch dependencies with `lake exe cache get` and run `python -B check.py`. An existing Mathlib package tree may be supplied with `--packages`. The checker compiles 17 modules and inspects 55 declarations. The permitted axioms are propext, Classical.choice and Quot.sound. The recorded console output is in axioms-4.33.1.txt.

The implementation is a mathematical model of the published pseudocode. It uses no simulation or unverified empirical probability estimate. This archive is independent of the Lean 4.35.0 project for the [transversal bound](../erdos-610-clique-transversals/README.md).

Chen Yanxi prepared this work with extensive assistance from OpenAI Codex (gpt-6.3-astra, reasoning efforts persistent and max). The archive contains the code license and notice.
