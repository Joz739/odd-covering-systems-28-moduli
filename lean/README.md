# Supplementary material — DM submission

This directory contains the complete Lean 4 source and the verification transcript for
"Odd covering systems have at least 28 moduli".

## Files

- Erdos7SimpsonGen.lean — `simpson_geometric` (geometric form, arbitrary finite index type)
- Erdos7BF.lean — `bf_inequality` (arithmetic form)
- Erdos7Frontier.lean — `frontier_enum`, `cand_density`, `cand_w3`, `bfCost_10395`, `divisors_card_10395`, `dens10395`
- Erdos7FrontierCover.lean — `no_cover_of_candidate`
- Erdos7Cert10395.lean — `no_cover_10395`
- Erdos7Main28.lean — `odd_covering_card_ge_twenty_eight`
- FULL_VERIFICATION_2026-12-23.log — exit codes, timings, #print axioms, SHA-256

## To reproduce

```
Lean 4.24.0; Mathlib v4.24.0; lake env lean <file>  (in the Mathlib directory, LEAN_PATH set)
```
Compile in the order listed. All exit 0. #print axioms of every main theorem:
[propext, Classical.choice, Quot.sound]. No sorry/native_decide.
