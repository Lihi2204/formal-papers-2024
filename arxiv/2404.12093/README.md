# Evaluating the Security of Merkle Trees in the Internet of Things (`arXiv:2404.12093`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical framework, random-oracle falsification probability
analysis, closed-form exact formula, exponential approximation, and quantitative discrepancy
analysis from Oleksandr Kuznetsov, Alex Rusnak, Anton Yezhov, Kateryna Kuznetsova, Dzianis
Kanonik, and Oleksandr Domin, *"Evaluating the Security of Merkle Trees in the Internet of
Things: An Analysis of Data Falsification Probabilities"* (`arXiv:2404.12093v1`).

## Source & Attribution

- **Title**: *Evaluating the Security of Merkle Trees in the Internet of Things: An Analysis of Data Falsification Probabilities*
- **Author(s)**: Oleksandr Kuznetsov, Alex Rusnak, Anton Yezhov, Kateryna Kuznetsova, Dzianis Kanonik, Oleksandr Domin
- **Copyright**: Copyright © 2024 Oleksandr Kuznetsov, Alex Rusnak, Anton Yezhov, Kateryna Kuznetsova, Dzianis Kanonik, Oleksandr Domin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.12093 (`arXiv:2404.12093v1`, IEEE-formatted preprint manuscript); journal version DOI: https://doi.org/10.3390/cryptography8030033
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes all mathematical definitions, deterministic Merkle tree properties,
random-oracle falsification probability derivations, closed-form exact and approximate formulas,
qualitative monotonicity and asymptotic properties, and Table 1 numerical discrepancy analyses
in `arXiv:2404.12093v1` without `sorry` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). The empirical Python/SHA-256 Monte Carlo simulation plots of
Section V are experimental software validation runs and are outside the scope of formal proof;
all analytical formulas and Table 1 comparisons evaluated in Section V are formalized.

All declarations live inside `namespace Papers.arxiv_2404_12093` and are re-exported from
`Papers/arxiv_2404_12093.lean`.

## Module Structure

- `Papers/arxiv_2404_12093/Defs.lean` — Core definitions: prefix-free pairing `pairHashInput`,
  unkeyed recalls of `Cslib.Crypto` Merkle tree operations, the odd-duplicating tree construction
  (`merkleDupParents`, `merkleDupLevel`, `merkleDupRoot`, `merkleDupPath`), single-oracle and
  level-domain-separated random-oracle falsification programs (`merkleFalsificationProg`,
  `singleROFalsificationProb`, `levelMerkleRootOfPathProg`, `levelROFalsificationProb`), exact
  Formula (3) (`exactFalsificationSum`, `exactFalsificationProb`), exponential approximation
  Formula (4) (`approxFalsificationProb`), and absolute discrepancy (`approxDiscrepancy`).
- `Papers/arxiv_2404_12093/MerkleTree.lean` — Deterministic Merkle tree results (Section III.A):
  honest opening completeness and collision-extraction binding recalled from `Cslib.Crypto`, the
  first-collision-level partition theorem (`merklePathNode_root_eq_iff_exists_unique_first_collision`),
  and level lengths, power-of-two equivalence, opening completeness, and tamper detection for the
  odd-duplicating Merkle tree construction.
- `Papers/arxiv_2404_12093/ExactFormula.lean` — Algebraic derivation and qualitative analysis of
  Formula (3) (Sections IV–VI): geometric progression summation, exact equivalences between the
  stepwise sum, Formula (3), and `1 - (1 - 1 / 2 ^ b) ^ (m + 1)`, explicit `m = 1` and `m = 2`
  forms, probability range and union bound, strict monotonicity in path length `m` (for `b > 0`),
  strict antitonicity in hash bit length `b`, and asymptotic limits as `m → ∞` and `b → ∞`.
- `Papers/arxiv_2404_12093/FalsificationProb.lean` — Probabilistic random-oracle proofs
  (Sections III.C & IV): exact `1 / 2 ^ b` collision probability (Eq. (2)), query commutativity
  for `Cslib.RandomOracle.answer`, exact derivation of Formula (3) under a level-domain-separated
  uniform `b`-bit random oracle (`levelROFalsificationProb_eq_exact`) and under a single shared
  random oracle with distinct siblings separated from leaves
  (`singleROFalsificationProb_eq_exact` and non-vacuity witness
  `singleROFalsificationProb_nonvacuous`), plus the repeated-sibling sharpness witness
  (`singleROFalsificationProb_repeated_sibling_b1_m2`).
- `Papers/arxiv_2404_12093/Approximation.lean` — Exponential approximation Formula (4) and
  Section V (Table 1) discrepancy analysis: strict monotonicity in `m`, large-`m` overshoot above
  `1`, exact signed discrepancy decomposition, sharp fixed-`m` `O(4⁻ᵇ)` and uniform-in-`m`
  `O(2⁻ᵇ)` discrepancy bounds, strict antitonicity of the `m → ∞` limiting discrepancy, and
  rigorous Table 1 numerical verifications including the non-monotonicity witness at `m = 10`.
- `Papers/arxiv_2404_12093.lean` — Root export module.

## Paper-to-Lean Correspondence

| Source item | Lean declaration(s) |
| :--- | :--- |
| Section III.A: Merkle tree construction, odd-length duplication, path reconstruction, completeness & tamper detection | `merkleRootOfHash`, `merklePathOfHash`, `merkleRootOfPathHash`, `merkleVerifyOfHash`, `merkleDupRoot`, `merkleDupPath`, `merkleRootOfPathHash_merklePathOfHash`, `merkleVerifyOfHash_merklePathOfHash`, `exists_collision_of_merkleRootOfPathHash_eq`, `merkleRootOfPathHash_ne_of_injective`, `merkleDupRoot_eq_merkleRoot_of_pow_two`, `merkleRootOfPathHash_merkleDupPath`, `exists_collision_of_merkleDupRoot_tampered`, `merklePathNode_root_eq_iff_exists_unique_first_collision` |
| Section III.C, Eq. (1): Falsification probability `P(R = R')` | `merkleFalsificationProg`, `singleROFalsificationProb`, `levelMerkleFalsificationProg`, `levelROFalsificationProb` |
| Section III.C, Eq. (2): Random oracle collision probability `1 / 2 ^ b` | `uniformList_apply_of_length`, `uniformList_collision_prob_ennreal`, `randomOracle_collision_prob`, `singleROFalsificationProb_nil`, `levelROFalsificationProb_nil` |
| Section IV: Stepwise derivation for `m = 0, 1, 2` and general `m` sum | `exactFalsificationSum`, `exactFalsificationProb_zero`, `exactFalsificationProb_one`, `exactFalsificationProb_two`, `levelROFalsificationProb_singleton`, `levelROFalsificationProb_pair`, `levelROFalsificationProb_concat`, `levelROFalsificationProb_eq_sum` |
| Section IV: Geometric progression sum `G_m` | `geom_progression_sum`, `geom_sum_one_sub_inv_two_pow` |
| Section IV, Eq. (3): Exact closed-form formula & probabilistic proof | `exactFalsificationProb`, `exactFalsificationSum_eq_intermediate`, `exactFalsificationSum_eq_exact`, `exactFalsificationProb_eq_one_sub_pow`, `levelROFalsificationProb_eq_exact`, `singleROFalsificationProb_eq_exact` |
| Abstract, Sections IV–VI: Trends in `b` and `m` | `exactFalsificationProb_pos`, `exactFalsificationProb_le_one`, `exactFalsificationProb_lt_one`, `exactFalsificationProb_le_union_bound`, `exactFalsificationProb_mono_pathLen`, `exactFalsificationProb_strictMono_pathLen`, `exactFalsificationProb_strictAnti_hashLen`, `tendsto_exactFalsificationProb_atTop_pathLen`, `tendsto_exactFalsificationProb_atTop_hashLen`, `tendsto_exactFalsificationProb_div_linear` |
| Section IV, Eq. (4): Exponential approximation | `approxFalsificationProb`, `approxFalsificationProb_zero`, `approxFalsificationProb_eq_sub_pow`, `approxFalsificationProb_strictMono_pathLen`, `tendsto_approxFalsificationProb_atTop_pathLen`, `eventually_approxFalsificationProb_gt_one`, `approxFalsificationProb_gt_one_b2_m50` |
| Section V, Table 1: Discrepancy bounds & numerical analysis | `approxDiscrepancy`, `approxFalsificationProb_sub_exact`, `approxDiscrepancy_le_fixed_pathLen`, `approxDiscrepancy_le_uniform`, `tendsto_approxDiscrepancy_atTop_pathLen`, `limitingDiscrepancy_strictAnti_hashLen`, `tendsto_approxDiscrepancy_atTop_hashLen`, `approxDiscrepancy_b2_m10_lt`, `approxDiscrepancy_b4_m10_gt`, `approxDiscrepancy_not_antitone_hashLen`, `approxDiscrepancy_b10_lt` |

## Upstream Declarations Reused

- `CslibFrontier.Crypto.Computational.MerkleTree`, `.Binding`, `.ROMExtract`, `.Prog`:
  `Cslib.Crypto.merkleRoot`, `Cslib.Crypto.merklePath`, `Cslib.Crypto.merkleRootOfPath`,
  `Cslib.Crypto.merkleVerify`, `Cslib.Crypto.merkleRootOfPathProg`,
  `Cslib.Crypto.merkleRootOfPath_merklePath`, `Cslib.Crypto.merkleVerify_merklePath`,
  `Cslib.Crypto.isCollision_extractMerkleCollision`, `Cslib.Crypto.merkleRootOfPath_concat`,
  and `Turing.MultiTapeTM.encPair` / `encBits`.
- `CslibFrontier.Languages.Probabilistic.RandomOracle` & `.Semantics`:
  `Cslib.OracleComp`, `Cslib.OracleComp.runWith`, `Cslib.OracleComp.evalPure`,
  `Cslib.OracleComp.QueriesSatisfy`, and `Cslib.RandomOracle.answer`.
- `CslibFrontier.Probability.BitString` & `CslibFrontier.Probability.PMF.*`:
  `Cslib.BitString.uniformList`, `Cslib.BitString.uniformList_map_apply`,
  `Cslib.BitString.length_of_mem_support_uniformList`, and `Cslib.Probability.PMF.uniformOfFintype`.

## Formalization Notes

1. **Cross-level independence under a single random oracle (Section IV, Eq. (3), `arXiv:2404.12093v1`)**:
   The stepwise derivation in Section IV multiplies conditional non-collision probabilities across
   tree levels `0, 1, ..., m`, assuming each level's hash pair produces a fresh `1 / 2 ^ b`
   collision event independent of earlier levels. Under a level-domain-separated uniform `b`-bit
   random oracle (`levelROFalsificationProb`), this holds unconditionally for all `b`, `m`,
   positions `i`, and sibling lists `path` (`Papers.arxiv_2404_12093.levelROFalsificationProb_eq_exact`).
   Under a single untagged random oracle (`singleROFalsificationProb`, running
   `Cslib.Crypto.merkleRootOfPathProg`), Formula (3) holds exactly when leaves are separated from
   internal node encodings along `path` and all sibling digests along `path` are pairwise distinct
   (`Papers.arxiv_2404_12093.singleROFalsificationProb_eq_exact`, inhabited by
   `Papers.arxiv_2404_12093.singleROFalsificationProb_nonvacuous`). If siblings repeat under a
   single untagged oracle (which is unavoidable for `b`-bit siblings whenever `m > 2 ^ b`),
   cross-level query reuse alters the exact collision probability: at `b = 1` and `m = 2` with
   identical siblings `[s, s]`, the single-oracle probability is strictly `3 / 4` rather than
   Formula (3)'s `7 / 8` (`Papers.arxiv_2404_12093.singleROFalsificationProb_repeated_sibling_b1_m2`
   and `Papers.arxiv_2404_12093.singleROFalsificationProb_repeated_sibling_ne_exact`).

2. **Non-monotonicity of pointwise discrepancy in `b` and large-`m` overshoot of Formula (4)
   (Sections IV–V, Eq. (4), Table 1, `arXiv:2404.12093v1`)**:
   Section V summarizes Table 1 by stating that *"As `b` increased, the discrepancy consistently
   decreased"*. Because the signed difference `P_approx(b, m) - P_exact(b, m)`
   decomposes into two nonnegative terms of opposite signs
   (`Papers.arxiv_2404_12093.approxFalsificationProb_sub_exact`), the absolute discrepancy at a
   fixed path length `m` can transiently increase with `b` across sign-cancellation regions;
   indeed, Table 1 rows 1 and 6 already show `0.007108... < 0.009236...` for `m = 10` as `b` goes
   from `2` to `4`. This is formally proved by
   `Papers.arxiv_2404_12093.approxDiscrepancy_b2_m10_lt`,
   `Papers.arxiv_2404_12093.approxDiscrepancy_b4_m10_gt`, and
   `Papers.arxiv_2404_12093.approxDiscrepancy_not_antitone_hashLen`. In contrast, the
   uniform-in-`m` upper bound `1 / 2 ^ (b + 1)` (`approxDiscrepancy_le_uniform`), the fixed-`m`
   bound `(m + 1) / (2 * 4 ^ b)` (`approxDiscrepancy_le_fixed_pathLen`), and the `m → ∞` limiting
   discrepancy `exp (-1 / 2 ^ b) - (1 - 1 / 2 ^ b)` (`tendsto_approxDiscrepancy_atTop_pathLen`,
   `limitingDiscrepancy_strictAnti_hashLen`) all strictly decrease with `b` and converge to `0`
   (`tendsto_approxDiscrepancy_atTop_hashLen`). In addition, because
   `1 / 2 ^ b + exp (-1 / 2 ^ b) > 1` (`limit_approxFalsificationProb_gt_one`), Formula (4)
   exceeds `1` for all sufficiently large `m` (`eventually_approxFalsificationProb_gt_one`), as
   verified at Table 1 entry `(b = 2, m = 50)` by
   `Papers.arxiv_2404_12093.approxFalsificationProb_gt_one_b2_m50`.
