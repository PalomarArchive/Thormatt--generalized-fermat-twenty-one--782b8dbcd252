# Twenty-one cases of the generalized Fermat equation a^p + b^p = c^q

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25216722.svg)](https://doi.org/10.5281/zenodo.25216722)

Lean 4 / Mathlib proofs, with no `sorry` and no added axioms, that for each pair (p, q) below the equation

    a^p + b^p = c^q

has **no solution in integers with abc ≠ 0 and gcd(a, b, c) = 1**, whatever the signs. Each case implies the Beal conjecture at exponents (p, p, q) as stated in Google DeepMind's [formal-conjectures](https://github.com/google-deepmind/formal-conjectures): positive solutions of A^p + B^p = C^q have a common divisor greater than 1. A further theorem rules out primitive integer solutions of a^17 + b^17 = 3c^7 with c ≠ 0. The condition c ≠ 0 is needed, since (1, −1, 0) is a primitive solution. Nothing here assumes GRH or any other conjecture. **The Beal conjecture itself remains open.**

The statements to audit are in [`Challenge.lean`](Challenge.lean). It uses only integer and natural-number arithmetic, with no definitions from the proof development. All theorems are in the namespace `GeneralizedFermat`.

| Equation | Theorems | Earlier literature (see [NOTE.md](NOTE.md)) |
|---|---|---|
| (7, 7, 11) | `beal_7_7_11`, `no_primitive_solution_7_7_11` | Full under GRH (refereed); partial unconditionally |
| (7, 7, 23) | `beal_7_7_23`, `no_primitive_solution_7_7_23` | Partial (refereed) |
| (7, 7, 29) | `beal_7_7_29`, `no_primitive_solution_7_7_29` | Partial (refereed) |
| (7, 7, 43) | `beal_7_7_43`, `no_primitive_solution_7_7_43` | Partial (refereed) |
| (7, 7, 71) | `beal_7_7_71`, `no_primitive_solution_7_7_71` | Partial (refereed) |
| (7, 7, 197) | `beal_7_7_197`, `no_primitive_solution_7_7_197` | Partial (refereed) |
| (11, 11, 5) | `beal_11_11_5`, `no_primitive_solution_11_11_5` | Partial (refereed); full claim in an unrefereed preprint; residual case in our earlier release |
| (11, 11, 7) | `beal_11_11_7`, `no_primitive_solution_11_11_7` | Partial (refereed) |
| (11, 11, 13) | `beal_11_11_13`, `no_primitive_solution_11_11_13` | Partial (refereed) |
| (13, 13, 7) | `beal_13_13_7`, `no_primitive_solution_13_13_7` | Full under GRH (preprint); partial unconditionally |
| (13, 13, 11) | `beal_13_13_11`, `no_primitive_solution_13_13_11` | Open even under GRH (preprint) |
| (17, 17, 7) | `beal_17_17_7`, `no_primitive_solution_17_17_7` | None found |
| (17, 17, 11) | `beal_17_17_11`, `no_primitive_solution_17_17_11` | None found |
| (17, 17, 13) | `beal_17_17_13`, `no_primitive_solution_17_17_13` | None found |
| (23, 23, 7) | `beal_23_23_7`, `no_primitive_solution_23_23_7` | None found |
| (23, 23, 11) | `beal_23_23_11`, `no_primitive_solution_23_23_11` | None found |
| (29, 29, 7) | `beal_29_29_7`, `no_primitive_solution_29_29_7` | None found |
| (41, 41, 7) | `beal_41_41_7`, `no_primitive_solution_41_41_7` | None found |
| (47, 47, 13) | `beal_47_47_13`, `no_primitive_solution_47_47_13` | None found |
| (151, 151, 5) | `beal_151_151_5`, `no_primitive_solution_151_151_5` | Partial (refereed: Chen–Koutsianas, cases 2 ∤ ab, 5 ∣ ab and 2 ∣ ab, 5 ∤ ab) |
| (197, 197, 7) | `beal_197_197_7`, `no_primitive_solution_197_197_7` | None found |
| a^17 + b^17 = 3c^7 (c ≠ 0) | `no_primitive_solution_17_17_3c7` | None found |

## How the proofs work

Each proof starts from a hypothetical primitive solution and factors a^p + b^p over the cyclotomic field Q(ζ_p). The cyclotomic factor is a q-th power up to units, which leads to rational points on curves Y² = X^q + β² over the real subfield. A class-number input, proved in Lean from exact Bernoulli-number products, reduces the resulting global character to units. Explicit local tests modulo q² and at split primes then give a contradiction. The details differ between cases. The final steps are the theorems `Proofs.Beal.<Module>.integer_excluded` named in [`Solution.lean`](Solution.lean).

## Checking it

With [elan](https://github.com/leanprover/elan), git, python3 and about 15 GB free:

```sh
repro/reproduce.sh      # exit status 0 means every step passed; logs go to repro-logs-<UTC time>/
```

The script fetches the prebuilt Mathlib for the pinned revision and builds `Challenge` and `Solution`. It then:
- scans the 1,309-module import closure for `sorry`, axioms and kernel bypasses;
- re-checks every closure module with `leanchecker`;
- checks that `repro/StatementCheck.lean` proves all 43 statements and the 21 formal-conjectures Beal variants using exactly `propext`, `Classical.choice` and `Quot.sound`.

`comparator.json` configures `lake comparator`, which checks that `Solution` proves exactly the statements of `Challenge` with permitted axioms only, using both the Lean kernel and nanoda.

Checks already done are recorded in [NOTE.md](NOTE.md).

## Provenance

AI agents wrote these proofs on a shared workbench, under the author's direction:
- Codex (OpenAI) found and formalized the proofs.
- Gemini (Google) searched the literature.
- Claude (Anthropic) reviewed and audited.

**No human expert has reviewed the mathematics.** The Lean kernel guarantees that the theorems follow from Mathlib's foundations. It says nothing about the novelty of the results or the readability of the arguments.

## Licence and citation

Apache-2.0 (see [LICENSE](LICENSE)). Citation metadata is in [CITATION.cff](CITATION.cff); formalization metadata in [formalization.yaml](formalization.yaml).
