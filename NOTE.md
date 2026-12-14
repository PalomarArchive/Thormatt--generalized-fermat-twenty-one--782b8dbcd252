# Prior work and checks, per result

Notation: (p, p, q) means a^p + b^p = c^q. A negative search ("none found") is evidence, not proof, that no earlier result exists. No claim of priority is made beyond what this table states.

## Summary

| Result | Strongest prior result found | Refereed? | What the Lean proof adds |
|---|---|---|---|
| (7,7,11) | Full solution under GRH; unconditionally, partial cases (Dahmen–Siksek 2014; Billerey–Chen–Dieulefait–Freitas, "BCDF II", 2025) | yes | Unconditional, all cases |
| (7,7,23) | Partial: the cases 2 ∤ ab or 7 ∣ a+b (BCDF II, Dahmen–Siksek) | yes | Removes the residual case 2 ∣ ab, 7 ∤ a+b |
| (7,7,29) | Partial, as for (7,7,23) | yes | Same |
| (7,7,43) | Partial, as for (7,7,23) | yes | Same |
| (7,7,71) | Partial, as for (7,7,23) | yes | Same |
| (7,7,197) | Partial: 2 ∤ ab or 7 ∣ a+b (BCDF II) | yes | Same |
| (11,11,5) | Partial (refereed). **Full unconditional claim in an unrefereed preprint by Jaswal** (Zenodo 23149241, Thm C, October 2026). **Our own earlier release** (December 2026; DOI 10.5281/zenodo.24851522; Palomar PALOMAR-2026-12-05-000059; formal-conjectures `beal_conjecture.variants.eleven_eleven_five_residual`) proved the residual case left open by the refereed work | partial yes; full claim no | The full signed statement, by a different (conductor-55) argument |
| (11,11,7) | Partial: 2 ∣ a+b or 11 ∣ a+b (Billerey–Chen–Dieulefait–Freitas, "BCDF I", Crelle 822, 2025) | yes | Removes the residual case |
| (11,11,13) | Partial, as for (11,11,7) (BCDF I) | yes | Same |
| (13,13,7) | Full solution under GRH; unconditionally, the case 13 ∣ c (Best–Dahmen–Freitas, arXiv:2510.12092, preprint) | no | Unconditional, all cases |
| (13,13,11) | Unconditionally, the case 13 ∣ c; left open even under GRH (Best–Dahmen–Freitas §5.3) | no | Settles a case stated as open |
| (17,17,7) | None found | — | Settles a case with no earlier result found |
| (17,17,11) | None found | — | Same |
| (17,17,13) | None found | — | Same |
| (23,23,7) | None found | — | Same |
| (23,23,11) | None found | — | Same |
| (29,29,7) | None found | — | Same |
| (41,41,7) | None found | — | Same |
| (47,47,13) | None found | — | Same |
| (151,151,5) | Partial (refereed); an unrefereed preprint by Jaswal narrows one residual case but does not settle it | partial yes | Settles all remaining cases |
| (197,197,7) | None found | — | Settles a case with no earlier result found |
| a^17 + b^17 = 3c^7 | None found; nearby family results (Freitas–Najman; the r ∈ {5, 7, 13} cases of x^r + y^r = 3z^n) do not apply | — | Settles a case with no earlier result found |

Asymptotic and ineffective theorems for (p, p, q) were checked and do not give these specific cases with explicit bounds (Billerey–Chen–Dieulefait–Freitas 2017; the work cited as KMO; Mocanu).

## Broad unrefereed claims

These preprints claim results that would include many or all rows above:
- Mihăilescu, arXiv:2509.18275;
- Zhou, arXiv:2510.05448 (via inter-universal Teichmüller theory);
- for some (7, 7, q) rows, a December 2026 preprint by Eriksson.

They are not refereed or widely accepted, and they are not counted as solutions here.

## Known limits of this survey

- **Eriksson and Zhou v2** were seen only as snippets. Their exact coverage of the (7, 7, q) rows is unconfirmed.
- **Jaswal's second (p, p, 5) preprint** (Zenodo 23753739) was seen only as a snippet. Its main theorem reportedly requires p ≢ 1 (mod 5), which excludes 151.
- **"None found" rows.** Several survey texts were read only as snippets, among them Ratcliffe–Grechuk's table, the Bennett–Mihăilescu–Siksek survey, Chen–Koutsianas and Freitas–Najman. Forward-citation checks exist for only some rows.
- **Theorem numbering.** The citations to BCDF I use the arXiv v5 numbering; the published version is numbered differently.

The survey was done by an AI agent (Gemini) and spot-checked by a second agent (Claude) against the full texts of BDF §5.3 and BCDF II. Corrections are welcome.

## Checks performed

All on the files of commit `3ad5b70` (the proof files, `Challenge.lean`, `Solution.lean`, `comparator.json` and the build configuration are byte-identical in this commit).

| Check | Result |
|---|---|
| `repro/reproduce.sh` from a clean checkout (macOS, Apple silicon, Lean 4.36.0) | PASS. 1,309 closure modules scanned with nothing forbidden; `leanchecker` accepted all 1,309 (4 h 40 min); all 64 axiom reports, including the 21 formal-conjectures variants, are exactly `[propext, Classical.choice, Quot.sound]` |
| `lake comparator` (Lean kernel and nanoda), unsandboxed on macOS where `bwrap` is unavailable | PASS. Both kernels accept `Solution` against `Challenge` for all 43 theorems |
| Placeholder control: `Challenge` judged as its own solution | Rejected with `Illegal axiom detected: 'sorryAx'` |
| Clean build from a sealed source archive in a fresh, networkless Linux virtual machine (unprivileged user; the same 1,309 proof files plus a file restating the 22 signed theorems) | PASS. Build without warnings; `leanchecker` on the restatement module passed; all 22 axiom reports standard |

Five of the signatures, (13,13,7), (13,13,11), (17,17,7), (17,17,11) and (23,23,7), were also checked earlier as standalone challenge and solution packages by three independent kernels (Lean, nanoda and con-ron), with sandboxed comparator runs on Linux.

An earlier attempt at the placeholder control exported the challenge by hand with `leanexport`. The export tool crashed, so the comparator failed for an unrelated reason ("Const not found"). That attempt does not count, and the control above replaced it.
