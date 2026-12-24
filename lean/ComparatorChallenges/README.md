# Independent statements

Each stem identifies one configuration file and one independently stated challenge. For example, [PlanarCosineSums.json](PlanarCosineSums.json) pairs [the claim](PlanarCosineSums.lean) with [the proved interface](../Math/Analysis/PlanarCosineSums/Main.lean). Both sides use the same declaration names. They live in separate environments.

The proof placeholders in this directory make the statements readable and explicit. They must never be imported by a solution. The challenge may reuse Mathlib but must define any project-specific concepts it needs independently. The proof may import shared tools.

From `lean/` on a supported Linux host with bubblewrap, run

```sh
lake comparator --config ComparatorChallenges/PlanarCosineSums.json
```

The [local replay checker](../../tools/replay.py) provides a trusted-source alternative for checking the current theorem interfaces on Windows. See [the verification guide](../../docs/Verification.md) for its scope. The hosted Palomar workflow performs additional isolation and checks.
