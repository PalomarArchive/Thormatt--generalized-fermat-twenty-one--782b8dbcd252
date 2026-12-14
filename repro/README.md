# Reproducing the 22 theorems

From a clean checkout, with [elan](https://github.com/leanprover/elan), git, python3 and about 15 GB free (Mathlib is about 7 GB):

```sh
repro/reproduce.sh            # logs go to repro-logs-<UTC time>/; exit status 0 means every step passed
```

Steps, each logged:
1. Provenance: the commit, a clean working tree, and the toolchain.
2. A scan of the 1,309 project modules imported by `Solution` (`repro/closure.py`) for `sorry`, `axiom`, `opaque`, `unsafe`, `implemented_by`, `extern`, `native_decide`, `ofReduceBool`, `trustCompiler` and `skipKernelTC`.
3. `lake exe cache get`, which fetches the prebuilt Mathlib for the pinned revision. Mathlib itself is not replayed.
4. `lake build Challenge Solution`.
5. `leanchecker` on every closure module.
6. `repro/StatementCheck.lean`: it copies `BealConjecture.bealConjecture` from formal-conjectures word for word, proves the 21 fixed-exponent variants from the project theorems, and checks that all 64 axiom reports are exactly `[propext, Classical.choice, Quot.sound]`.

The comparator check is separate. Put the toolchain's `bin` directory (which contains `nanoda_bin`) on `PATH` and run `lake comparator`, with `--inadvisably-no-sandbox` on macOS, where the sandbox is unavailable.
