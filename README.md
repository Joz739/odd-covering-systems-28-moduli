# Odd covering systems have at least 28 moduli — verification repository

Author: Hanwen Zhang (张瀚文)
Affiliation: Huaqiao University
Address: No. 668 Jimei Avenue, Jimei District, Xiamen, Fujian 361021, China
ORCID: 0009-0000-4834-2913

Status: **public preprint repository**. This is the reproducibility repository for the manuscript
"Odd covering systems have at least 28 moduli" submitted to *Discrete Mathematics* (Elsevier).
It is made public immediately after the preprint is posted.

## What is here

- `lean/` — the six-file Lean 4 proof chain and the full verification transcript
  `FULL_VERIFICATION_2026-12-23.log` (exit codes, timings, `#print axioms`, SHA-256).
- `docs/verification_report.md` — summary of the full Lean re-verification.
- `docs/framework_and_results.md` — proof framework and key numerical certificates.
- `docs/source_check_record.md` — source-check record for cited literature.
- `paper/manuscript_en.tex`, `paper/manuscript_en.pdf`, `paper/references.bib` — manuscript source and bibliography.
- `CHECKSUMS.sha256` — SHA-256 of all files in this repository.

## Reproduce the verification

Environment: Lean 4.24.0, Mathlib 4.24.0.

```
cd lean
lake env lean Erdos7SimpsonGen.lean
lake env lean Erdos7BF.lean
lake env lean Erdos7Frontier.lean
lake env lean Erdos7FrontierCover.lean
lake env lean Erdos7Cert10395.lean
lake env lean Erdos7Main28.lean
```

All six compile with exit code 0. The final theorem is
`Erdos7.odd_covering_card_ge_twenty_eight` in `Erdos7Main28.lean`.
Its `#print axioms` output is:
`[propext, Classical.choice, Quot.sound]`.
There is no `sorry`, no custom axiom, and no `native_decide` in the chain.

## Data availability

The Lean 4 source files, build logs, axiom-audit output and the scripts used for the finite
checks are available in this repository:
https://github.com/Joz739/odd-covering-systems-28-moduli

