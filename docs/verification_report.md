# Full Lean 4 re-verification report (23 December 2026)

Transcript: `erdos7/lean/FULL_VERIFICATION_2026-12-23.log`.

Environment: Lean 4.24.0 (windows binary), Mathlib v4.24.0, `lake env lean`.

## Chain (all exit 0)

| file | principal theorem(s) | exit | seconds | #print axioms |
|---|---:|---:|---:|---|
| Erdos7SimpsonGen.lean | simpson_geometric | 0 | 56.7 | propext, Classical.choice, Quot.sound |
| Erdos7BF.lean | bf_inequality | 0 | 20.0 | propext, Classical.choice, Quot.sound |
| Erdos7Frontier.lean | frontier_enum; cand_density; cand_w3 | 0 | 28.7 | propext, Classical.choice, Quot.sound |
| Erdos7FrontierCover.lean | no_cover_of_candidate | 0 | 20.5 | propext, Classical.choice, Quot.sound |
| Erdos7Cert10395.lean | no_cover_10395 | 0 | 28.6 | propext, Classical.choice, Quot.sound |
| Erdos7Main28.lean | odd_covering_card_ge_twenty_eight | 0 | 16.7 | propext, Classical.choice, Quot.sound |

No `sorry`, no custom axiom and no `native_decide` occurs in any of the six files (grep scan = 0 matches).
The ``#print axioms odd_covering_card_ge_twenty_eight`` line in the last file reads:
`'Erdos7.odd_covering_card_ge_twenty_eight' depends on axioms: [propext, Classical.choice, Quot.sound]`.

## SHA-256 (all files as verified)

- Erdos7SimpsonGen.lean — 4b0ad346dd89481a648ebe1bbd46993328b64e9cb68edc8ca0da5f52c4124946
- Erdos7BF.lean — 07c26fe4d2373f0c574d434dd7289b2d818e3045440845719a1363e1b9a2a127
- Erdos7Frontier.lean — 0e00cc9f040f1a91a56e979d9c769a718ea978cdce2688866ccaeb1719229024
- Erdos7FrontierCover.lean — c7c0593f7cd0ba557531cc5970c79b364165d7643015989599f68ae941ef49fa
- Erdos7Cert10395.lean — 96869eeaae3ce6c32876b68d7cb5f25348a7eeadb3135279cc5dfea769db8502
- Erdos7Main28.lean — 4b1353528668fe37995de6db602c28d362263c05605fccae0caa076eb748d1df

## Sizes / other numbers

Lines: 788 + 580 + 446 + 167 + 633 + 99 = 2713 lines; bytes: 35147 + 27051 + 21353 + 8183 + 28038 + 4480 = 124252 bytes.
Tool: Lean 4.24.0; library Mathlib 4.24.0.

## Supporting old files (not re-timed this round; their oleans are imported)

`Erdos7Main.lean` supplies odd_covering_lcm_ge_945, odd_covering_omega_ge_three,
one_le_sum_recip_of_covering, one_le_weighted_sum_mod_three; `Erdos7BFConditional.lean`
supplies `bfCost` and the old conditional results. Both were previously audited to the same
three standard axioms (see previous logs).
