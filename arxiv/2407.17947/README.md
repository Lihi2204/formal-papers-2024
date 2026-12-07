# Supercritical Size-Width Tree-Like Resolution Trade-Offs for Graph Isomorphism

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of all definitions, lemmas, propositions, claims, corollaries, and main theorems of Christoph Berkholz, Moritz Lichter, and Harry Vinall-Smeeth, *Supercritical Size-Width Tree-Like Resolution Trade-Offs for Graph Isomorphism* (`arXiv:2407.17947`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Supercritical Size-Width Tree-Like Resolution Trade-Offs for Graph Isomorphism*
- **Author(s)**: Christoph Berkholz, Moritz Lichter, Harry Vinall-Smeeth
- **Copyright**: Copyright (c) Christoph Berkholz, Moritz Lichter and Harry Vinall-Smeeth
- **Source**: https://arxiv.org/abs/2407.17947 (`arXiv:2407.17947v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Reuse

This formalization builds directly on canonical upstream types and results:

- `Cslib.Logic.PL.CNF`, `Cslib.Logic.PL.CNF.Derivation`, `Cslib.Logic.PL.CNF.IsProof`, `Cslib.Logic.PL.CNF.RefutableInWidth`, `Cslib.Logic.PL.Clause.resolvent`
- `CslibFrontier.Logics.FirstOrder.FiniteVariable.Basic` and `CslibFrontier.Logics.FirstOrder.FiniteVariable.PebbleGame` (`PebbleWins`, `pebbleWins_iff_forall_realize_iff`)
- `Mathlib.Combinatorics.SimpleGraph.Basic` (`SimpleGraph`) and `Mathlib.Analysis.SpecialFunctions.Pow.Real` (`Real.rpow`)

## Formalized Results & Module Map

Every declaration lives in `namespace Papers.arxiv_2407_17947` across the modules in [`Papers/arxiv_2407_17947/`](Papers/arxiv_2407_17947/).

| Paper Item | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| Finite-variable equivalence & `k`-pebble game (`thm: logic_equiv` `(1) ↔ (2)`) | `ColoredGraph`, `FOEquiv`, `DuplicatorPebbleWins`, `SpoilerPebbleWins`, `foEquiv_iff_duplicatorPebbleWins` | `ColoredGraph.lean` |
| Definition `def: pi_block` (`k`-pebble game with blocking) | `BlockingPos`, `IsPartialIsoWithBlocking`, `BlockingEquiv`, `duplicatorBlockingWins_of_invariant` | `ColoredGraph.lean` |
| Graph isomorphism CNF, narrow resolution, `thm: logic_equiv`, plain-width simulation | `isoCNF`, `NarrowDerivation`, `NarrowDerives`, `narrowDerives_to_refutableInWidth`, `logic_equiv_colorNarrow` | `NarrowResolution.lean` |
| Lemma 3.1 (`lem: game`, Prover–Delayer game) | `ProverWins`, `DelayerHasStrategy`, `proverWins_log_of_narrowDerivation`, `proverWins_of_narrowDerivation`, `pow_le_size_of_delayerHasStrategy` | `ProverDelayerGame.lean` |
| Claim `claim: respect`, Lemma `lem: spoiler_win`, Corollary `cor: spoiler_win` | `spoilerPebbleWins_twinned`, `not_foEquiv_twinned`, `cor_spoiler_win` | `TwinnedPebble.lean` |
| Claim `claim: witness_implies_points`, Lemma `lem:duplicator-blocking-to-delayer`, Theorem `cor: block_to_lb` | `duplicator_blocking_to_delayer`, `block_to_lb` | `TwinnedPebble.lean` |
| CFI graphs, pre-compressed / compressed CFI graphs, Lemma `lem:compression-size` | `cfiGraph`, `precompCFI`, `compCFI`, `IsCompression` | `CompressedCFI.lean` |
| Twistings, Lemma `lem:lowerbound-compressed-cops-and-robbers`, Theorem `thm:lowerbound-compressed-cops-and-robbers-blocking` | `IsTwisting`, `IsCompressibleTwisting`, `lowerbound_compressed_cops_and_robbers`, `blockingEquiv_compCFI_of_robberBlockingWins` | `CompressedCopsRobber.lean` |
| Cylindrical grid `C_{k, J}` & periodic compression `∼^t` (Lemma `lem:compression-size`) | `GridPos`, `cylGrid`, `GridCompParams`, `gridComp`, `card_compCFI_gridComp_bounds`, `compCFI_gridComp_colorClassSize` | `CylindricalGrid.lean` |
| `(k + 1)`-pebble Spoiler column sweep on `cylGrid` | `spoilerPebbleWins_cylGrid_cfi`, `spoilerPebbleWins_cylGrid_compCFI` | `CylindricalGridSweep.lean` |
| Lemma `lem:periodic-paths-to-twistings` | `PeriodicCycle`, `twistingOfPeriodicCycle`, `periodicCycle_to_twisting` | `PeriodicTwistings.lean` |
| CRT, discrete torus duality, rectangular path/king-walk duality, Pinning Lemma | `exists_crt_finset`, `torDist`, `rect_path_or_king_walk`, `pinning_bound` | `TorusDuality.lean` |
| Rectangular walks to `q`-periodic cycles | `rectWalk_to_periodicCycle` | `WalkTwistings.lean` |
| Torus virtual cordons, Proposition 4.9 of [RFJN024], Lemma `lem:separator-move-when-some-are-fixed` | `GridClass`, `IsTorusCordon`, `IsTCritical`, `torusCordon_agree_on_single_rows`, `separator_move_when_some_are_fixed` | `VirtualCordon.lean` |
| Lemma `lem:compressed-non-blocking-strategy` | `compressed_non_blocking_strategy` | `NonBlockingStrategy.lean` |
| Theorem `thm:compressed-lower-bound` | `inEnd_move_of_far_cordons`, `compressed_lower_bound` | `NonBlockingLowerBound.lean` |
| Lemma `lem:no-separator-with-too-many-roadblocks` & Claim `clm:only-constant-rows-per-round` | `straightRowCycle`, `zigzagCycle₁`, `zigzagCycle₂`, `no_separator_of_few_cop_rows`, `no_separator_with_too_many_roadblocks`, `only_constant_rows_per_round`, `only_constant_rows_per_round_linear_drift_counterexample` | `RoadblocksLowerBound.lean` |
| Lemma `lem:compression-lower-bound-blocking` & Theorem `thm:compression-blocking-summary` | `compression_lower_bound_blocking`, `compression_lower_bound_blocking_t1`, `compression_blocking_summary`, `compression_blocking_summary_t1` | `BlockingSummary.lean` |
| Theorem `thm: lowerbound-treelike-refutation-narrow-width`, Theorem 1.1 (`thm: lowerbound-treelike-refutation-narrow-width-non-robust`), Theorem 1.2 (`thm: lowerbound-treelike-refutation-width`) | `lowerbound_treelike_refutation_narrow_width`, `lowerbound_treelike_refutation_narrow_width_non_robust`, `lowerbound_treelike_refutation_width`, `main_tradeoff_nonvacuity_witness` | `MainResults.lean` |

## Formalization Notes

During formalization of `arXiv:2407.17947`, we noted three minor technical points in the exposition where making the implicit scope explicit yields clean, completely unconditional proofs without affecting any downstream theorem:

1. **Color-clause restriction and matching color sets in Theorem `thm: logic_equiv` (`arxiv.tex:1135–1142`, `arXiv:2407.17947`)**:
   In the stated equivalence between `(2)` Spoiler winning the `r`-round `k`-pebble game and `(3)` existence of a `(k - 1)`-narrow refutation of `ISO(G, H)` of depth at most `r`, two small edge cases arise if `(3)` is read literally with unrestricted narrow-resolution applications on binary clauses or with empty color clauses:
   - If `G` and `H` have mismatching color palettes, the empty clause `[]` already belongs to `ISO(G, H)` (depth `0`), whereas Duplicator survives `0` rounds (`logic_equiv_depth_zero_counterexample` in `NarrowResolution.lean`).
   - If the narrow resolution rule is permitted on binary edge clauses (`¬x_{u,v} ∨ ¬x_{u',v'}`), then `K_2` and the empty 2-vertex graph with colors `{0, 1}` admit an unrestricted `0`-narrow refutation of depth `1` even though Duplicator wins the `1`-round `k`-pebble game for every `k` (`logic_equiv_unrestricted_narrow_counterexample` in `NarrowResolution.lean`).
   Restricting narrow-rule wide axioms to color clauses (`IsColorClause G H`) on graphs with matching color palettes (`[] ∉ isoCNF G H`) restores the exact equivalence `logic_equiv_colorNarrow`, and the paper's applications (`cor: spoiler_win` and Section 7) use only this color-clause direction.

2. **Torus virtual cordons vs. literal interior vertical separators (`arxiv.tex:1752`, `arxiv.tex:2858–2875`, `arXiv:2407.17947`)**:
   In the periodic cylindrical grid of length `J` (or interior length `J / 2`), a set `W` of equivalence classes whose modular residues align near `0 (mod J)` (for example, one class per row at residue `0` modulo each row period) can block every `q`-periodic path across the interior while failing to contain a literal vertical separator inside the open finite interior `(4k, 4k + J / 2)`. Our compiling witness `literal_cordon_counterexample` (`NonBlockingLowerBound.lean`) exhibits such a configuration `W` directly. Formulating `t`-virtual cordons on the discrete `J`-torus (`IsTorusCordon` in `VirtualCordon.lean`, matching the full-period torus geometry of de Rezende–Fleming–Janett–Nordström–Pang) preserves both Proposition 4.9 (`torusCordon_agree_on_single_rows`) and the full `Ω(J)`-round lower bounds (`compressed_lower_bound`, `compression_lower_bound_blocking`).

3. **Paired roadblock accounting and unconditional `O(k²)` cordon pinning (`arxiv.tex:2946–2947`, `arxiv.tex:3060–3069`, `arxiv.tex:3156–3166`, `arXiv:2407.17947`)**:
   - In the proof of Lemma `lem:no-separator-with-too-many-roadblocks` (`arxiv.tex:2946–2947`), the two non-horizontal roadblocks blocking the 2-periodic zig-zag paths `π₁, π₂` in adjacent cop-free rows `(i, i + 1)` are guaranteed to be distinct, though both may lie in the same row of the pair (with opposite horizontal edges). Grouping roadblocks into the `3k` disjoint directional buckets (`horizSlot`, `downSlot`, `upSlot`) yields the unified counting bound `3k ≤ 4c + m` (`no_separator_of_few_cop_rows` in `RoadblocksLowerBound.lean`), which proves both the robust bound `1 ≤ t ≤ 2k/5 - 1` and the sharp `t = 1, k ≥ 3` bound for Theorem 1.1 (`compression_lower_bound_blocking_t1`).
   - In Claim `clm:only-constant-rows-per-round` (`arxiv.tex:3060–3069`, `arxiv.tex:3156–3166`), the Case (c) proof picks `I` as the rows with a unique cop at both `Q_ℓ^-` and `Q_{m+1}^-`, whereas a row in `I` can still lose or split its unique cop at intermediate positions `Q_i^-` (`ℓ < i ≤ m`) when roadblocks are moved across rows (leaving no single row pinned across all `m - ℓ` moves). Our compiling counterexample `only_constant_rows_per_round_linear_drift_counterexample` (`RoadblocksLowerBound.lean`) constructs valid single-slot roadblock-placement sequences satisfying all hypotheses of Claim `clm:only-constant-rows-per-round` together with `ValidBoard` and `c ≥ 2k/5` whose cordons drift by `Ω(k²)` within one round, showing that no `O(k)` per-round drift bound holds. Tracking the entire mid-round sequence of pinned cop rows with the short-circuiting `O(k²)`-radius Pinning Lemma (`pinning_bound` in `TorusDuality.lean`) bounds the total circular cordon drift across arbitrarily many blocking responses in a single round by `(3k + 3)(2k - 1)` (`only_constant_rows_per_round` in `RoadblocksLowerBound.lean`), preserving the full `Ω(J)`-round lower bounds and all downstream theorems for fixed `k`.
