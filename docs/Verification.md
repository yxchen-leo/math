# Verification

The checks below run from the repository root unless a command changes directory. They operate on local files. The infrastructure does not submit proofs or publish releases.

## Catalogue and provenance

Use Python 3.11 or later for the maintenance tools. The catalogue, browser, audit and replay tools read the per-paper YAML files. The requirements below include PyYAML.

```sh
python -m pip install -r tools/requirements.txt
python tools/catalogue.py check
python tools/audit.py
python -m unittest discover -s tests
```

If the original repositories are available in sibling directories, run `python tools/check_sources.py ..`. It reads the pinned Git blobs without checking out branches or fetching anything. This verifies the original manuscript digest, Lean version, comparison targets and imported source hashes. It does not recompile the external projects.

The audit checks result paths, source hashes for adapted code, the dependency lock, independent statement imports, declarations and documentation links. It is a static consistency check. The official [Palomar source requirements](https://github.com/PalomarRegistry/PalomarPolicy/blob/12dfdf712ddf2a51e3663b768ca4980a0a02583b/CONTRIBUTING.md#L164-L198) and full workflow are authoritative.

## Manuscripts and working sources

The [reading guide](Editions.md) gives the separate rebuild command for the manuscripts. The static audit checks the SHA-256 of every listed paper input, note, supplementary program and data file. It verifies the ZIP members in memory, including their names and digests. The optional comparison against sibling repositories also checks license and notice copies. Early Lean source archives are outside the Lake build. Each attached guide distinguishes source preservation from a fresh computation.

For these checks use [manuscripts.json](manuscripts.json), [materials.json](materials.json) and the individual `materials.json` files under each result. The [scope notes](Scope.md) list the limitations of this edition.

## Lean and dependency boundaries

```sh
cd lean
lake exe cache get
lake build Math Math.Progress ComparatorChallenges
cd ..
python tools/check_imports.py
```

Each check imports only the specified module. `Math` is tested against all mapped paper declarations, `Math.Results` against the independent comparison targets, `Math.Library` against its public inventory and `Math.Progress` against all documented steps. The tool also checks each listed library and progress module separately. Use `python tools/check_imports.py --only Math.Library` for a focused run. A declaration shared by two entry points is checked in both environments. The command fails on warnings, inaccessible names or axioms outside `propext`, `Classical.choice` and `Quot.sound`.

The independent challenge files deliberately contain one proof placeholder per theorem. A warning for a proof in `Math/` requires investigation. Check that each declaration has the right statement in its own source before drawing conclusions from a successful build.

For a focused test, compile the selected result and run the local replay.

```sh
python tools/replay.py PlanarCosineSums
```

Without arguments, the script selects every active configuration. In the planar cosine project the local solution export uses `Math.Analysis.PlanarCosineSums.PaperChecks`, which imports `Main` and adds 28 calculations. The official comparator uses `Main` and the ten named targets. The same rule applies to the additional local proofs listed in [Supplements](Supplements.md). The script builds the selected modules, exports each side separately and compiles [CheckExports.lean](../tools/CheckExports.lean) with only the pinned toolchain's Lake libraries. It compares statement types and definitions, checks the exported declarations against the three standard axioms, then asks `leanchecker` to replay the solution. Pass `--second-kernel` to send the very same local solution export to the toolchain's `con-ron --jobs=2 --verified`. A failure, decline or unrecognized verdict stops the check. These steps are intended for trusted local sources. Local checks do not emulate a hosted sandbox or editorial review.

```sh
python tools/replay.py --second-kernel
```

## Official verification

On Linux with bubblewrap, use the native `lake comparator` command shown in the [challenge guide](../lean/ComparatorChallenges/README.md). Read the [Palomar instructions](Palomar.md) before selecting a public source snapshot. A local build or successful replay is separate from Palomar verification.

If a source project uses another Lean version, build it from its own checkout with its original lock. Port and verify selected sources before adding them to the shared library. Never copy compiled `.olean` files from a different toolchain.
