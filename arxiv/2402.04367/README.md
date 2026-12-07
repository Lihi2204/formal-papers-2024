# Merkle Trees in Blockchain: A Study of Collision Probability and Security Implications (`arXiv:2402.04367`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the theoretical collision-probability analysis from Oleksandr Kuznetsov,
Alex Rusnak, Anton Yezhov, Kateryna Kuznetsova, Dzianis Kanonik, and Oleksandr Domin, *Merkle Trees
in Blockchain: A Study of Collision Probability and Security Implications* (`arXiv:2402.04367`,
DOI: `10.1016/j.iot.2024.101193`).

All definitions and theorems are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), building on `Mathlib`, `Cslib`, and `CslibFrontier`. Section 4.2
of the source paper reports empirical Python simulations and plots rather than formal mathematical
theorems; all theoretical definitions, formulas (1)–(5), random-oracle derivations, approximation
bounds, monotonicity results, asymptotic limits, and practical blockchain parameter bounds in
Sections 3.2 and 4.1 are formalized in full.

## Source & Attribution

- **Title**: *Merkle Trees in Blockchain: A Study of Collision Probability and Security Implications*
- **Author(s)**: Oleksandr Kuznetsov, Alex Rusnak, Anton Yezhov, Kateryna Kuznetsova, Dzianis Kanonik, Oleksandr Domin
- **Copyright**: Copyright © 2024 Oleksandr Kuznetsov, Alex Rusnak, Anton Yezhov, Kateryna Kuznetsova, Dzianis Kanonik, Oleksandr Domin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.04367 (`arXiv:2402.04367v1`); DOI: https://doi.org/10.1016/j.iot.2024.101193
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2402_04367` and are re-exported by
[`Papers/arxiv_2402_04367.lean`](Papers/arxiv_2402_04367/):

- [`Defs.lean`](Papers/arxiv_2402_04367/Defs.lean): Recursive Merkle path root evaluation (`merklePathRoot`,
  `merklePathRootLevel`), equivalence with `Cslib.Crypto.merkleRootOfPath` at leaf position `0`,
  deterministic collision extraction (`exists_first_collision_of_merklePathRoot_eq` and recall of
  `Cslib.Crypto.isCollision_extractMerkleCollision`), and Formulas (1)–(5).
- [`RandomOracleModel.lean`](Papers/arxiv_2402_04367/RandomOracleModel.lean): Uniform random-oracle model over
  `Cslib.BitString m`, exact derivations of Formula (1) in both level-separated and
  distinct-sibling single-oracle settings, unified multi-sample path collision theorem, sharpness
  counterexample for repeated siblings, and intended-domain non-vacuity witness.
- [`AnalysisAndApproximations.lean`](Papers/arxiv_2402_04367/AnalysisAndApproximations.lean): Geometric progression
  derivation of Formula (1), strict monotonicity in path length `k` and hash length `m`,
  exponential Taylor series and uniform-in-`k` error bounds for Formula (2), large-`k` overshoot
  analysis for Formula (2), `k = 2^m` asymptotic limit `1 - 1 / e ≈ 0.63`, `m = 4, k = 16` bounds,
  and Ethereum / modern blockchain parameter bounds.
- [`BirthdayStrategy.lean`](Papers/arxiv_2402_04367/BirthdayStrategy.lean): Formula (3) via `Cslib.Probability.PMF.iid`,
  classical 365-day birthday threshold (`s = 23`), second remarkable limit, Formula (4) bounds,
  birthday-bound inversion and `√(2 ln 2) ≈ 1.1774`, Formula (5) properties and Figure 3 strict
  dominance, and the exact multi-sample Merkle path birthday lower bound.

## Source-to-Lean Correspondence

| Source (`paper.md`) | Lean Declaration(s) |
| :--- | :--- |
| §3.2 (lines 74–82), §4.1 (lines 120–128) | `merklePathRoot`, `merklePathRootLevel`, `merklePathRoot_eq_cslib_merkleRootOfPath_zero`, `exists_first_collision_of_merklePathRoot_eq`, `cslib_merkle_collision_extraction` |
| §4.1 `P(H(d_i) = H(d_j)) = 2⁻ᵐ` (line 116) | `idealHash_collision_prob_eq_two_pow_neg` |
| §4.1 `k = 1`, `k = 2`, level split (lines 130–167) | `merklePathRootLevel_collision_prob_one`, `merklePathRootLevel_collision_prob_two`, `merklePathRootLevel_first_collision_last_prob`, `merkleCollisionProbStandard_one`, `merkleCollisionProbStandard_two` |
| §4.1 geometric sum & Formula (1) (lines 171–191) | `geom_sum_merkle_standard`, `merkleCollisionProbStandard_eq_sum`, `merkleCollisionProbStandard_eq_one_sub_pow`, `merklePathRootLevel_collision_prob`, `singleRandomOracle_merklePathRoot_collision_prob` |
| §4.1 monotonicity & limits (lines 10, 174, 209, 433–458) | `merkleCollisionProbStandard_strictMono_k`, `merkleCollisionProbStandard_strictAnti_m`, `tendsto_merkleCollisionProbStandard_atTop_k`, `tendsto_merkleCollisionProbStandard_atTop_m` |
| §4.1 Taylor series & Formula (2) (lines 211–228) | `exp_taylor_hasSum`, `exp_neg_sub_one_sub_bounds`, `merkleCollisionApproxStandard_eq_sub`, `merkleCollisionApprox_sub_prob_le`, `merkleCollisionProb_sub_approx_le`, `abs_merkleCollisionApproxStandard_sub_prob_le` |
| §4.1 `k = 2^m`, `1 - 1/e ≈ 0.63`, `m = 4, k = 16` (lines 230–241) | `merkleCollisionApproxStandard_two_pow`, `tendsto_merkleCollisionApproxStandard_two_pow`, `tendsto_merkleCollisionProbStandard_two_pow`, `one_sub_inv_exp_bounds`, `merkleCollisionProbStandard_four_sixteen_bounds` |
| §4.1 classical 23-person birthday paradox (line 265) | `classical_birthday_paradox_23` |
| §4.1 Formula (3) (lines 267–279) | `birthdayNoCollisionProb_eq_descFactorial`, `iid_bitString_injective_eq_birthdayNoCollisionProb`, `iid_bitString_collision_eq_birthdayCollisionProb`, `idealHash_injective_prob`, `idealHash_multi_collision_prob` |
| §4.1 limit `(1 + 1/n)^n → e`, sum `S'`, Formula (4) (lines 281–309) | `second_remarkable_limit`, `birthday_exponent_sum`, `birthdayNoCollisionProb_le_exp`, `birthdayCollisionApproxExact_le_birthdayCollisionProb`, `birthdayCollisionProb_le_exp_upper`, `birthdayCollisionApprox_sub_exact_bounds` |
| §4.1 birthday bound inversion & `1.1774 · 2^{m/2}` (lines 311–341) | `birthday_bound_inversion_iff`, `birthday_bound_sqrt_eq`, `birthday_bound_half_eq`, `sqrt_two_mul_log_two_bounds`, `birthdayCollisionProb_ge_half_of_mul_sub_ge`, `birthdayCollisionProb_ge_half_ceil` |
| §4.1 Formula (5), Figure 3 dominance, `m = 4, k = 4` (lines 343–358) | `merkleCollisionApproxBirthday_eq_sub`, `abs_merkleCollisionApproxBirthday_sub_prob_le`, `merkleCollisionProbStandard_lt_birthday`, `merkleCollisionProbBirthday_strictMono_k`, `merkleCollisionProbBirthday_strictAnti_m`, `merkleCollisionProbBirthday_even_eq_standard`, `tendsto_merkleCollisionProbBirthday_two_pow`, `merkleCollisionProbBirthday_four_four` |
| §4.1 multi-sample Merkle path unification | `merklePathRootLevel_injective_prob`, `merklePathRootLevel_multi_collision_prob`, `merklePathRootLevel_multi_collision_eq_merkleCollisionProb`, `merklePathRootLevel_multi_collision_prob_lower_bound` |
| §4.1 Ethereum & modern blockchain bounds (line 363) | `merkleCollisionProbStandard_le_mul`, `ethereum_merkle_collision_bound`, `modern_blockchain_merkle_collision_bound` |

## Formalization Notes

1. **Cross-level independence and sibling distinctness in Formula (1) (`paper.md:120–191`, `arXiv:2402.04367`)**:
   The derivation of Formula (1) uses conditional independence of hash collisions across successive
   tree levels (lines 143 and 160–162). In the uniform random-oracle model, this holds
   unconditionally either when each tree level uses an independent / domain-separated hash function
   (`Papers.arxiv_2402_04367.merklePathRootLevel_collision_prob`) or under a single untagged
   random oracle when leaf inputs are domain-separated from internal node pairs and sibling hashes
   along the path are pairwise distinct
   (`Papers.arxiv_2402_04367.singleRandomOracle_merklePathRoot_collision_prob`, jointly inhabited
   by `Papers.arxiv_2402_04367.singleRandomOracle_nonvacuity_witness`). Without both level domain
   separation and sibling distinctness, repeated oracle queries across levels alter the exact
   collision probability: `Papers.arxiv_2402_04367.singleRandomOracle_repeated_sibling_counterexample`
   proves that for `m = 1`, `k = 2`, domain-separated leaves, and a repeated sibling `[h₀, h₀]`,
   the exact single-oracle collision probability is `3 / 4`, whereas Formula (1) evaluates to
   `7 / 8`.
2. **Large-`k` overshoot of Formula (2) (`paper.md:226`, `arXiv:2402.04367`)**:
   Substituting `1 - 2⁻ᵐ ≈ exp (-2⁻ᵐ)` into `2⁻ᵐ + (1 - 2⁻ᵐ)(1 - (1 - 2⁻ᵐ)^k)` without first
   simplifying to `1 - (1 - 2⁻ᵐ)^(k + 1)` produces an approximation whose `k → ∞` limit is
   `2⁻ᵐ + exp (-2⁻ᵐ) > 1` (`Papers.arxiv_2402_04367.one_lt_merkleCollisionApprox_limit`). In
   particular, `Papers.arxiv_2402_04367.one_lt_merkleCollisionApproxStandard_one_four` verifies
   `1 < merkleCollisionApproxStandard 1 4` while exact Formula (1) remains `31 / 32 < 1`. At the
   same time, `Papers.arxiv_2402_04367.abs_merkleCollisionApproxStandard_sub_prob_le` proves that
   Formula (2) stays within `2^{-(m + 1)}` of Formula (1) for every `m ≥ 1` and all `k : ℕ`.
3. **Minor typographical conventions in Section 4.1 (`paper.md:151, 300, 302`, `arXiv:2402.04367`)**:
   Line 151 omits the concatenation symbol `‖` before `h₂` (restored in line 155); line 300 writes
   `s(s - 1)/2` for `S' = ∑_{i=1}^{s-1} i / 2ᵐ` (the `2ᵐ` denominator is restored in line 302 and
   proved in `Papers.arxiv_2402_04367.birthday_exponent_sum`); line 302 prints a double minus
   sign in `e^{-(-s(s - 1)) / (2 · 2ᵐ)}` (corrected immediately in lines 307 and 316, formalized in
   `Papers.arxiv_2402_04367.birthdayNoCollisionProb_le_exp` and
   `Papers.arxiv_2402_04367.birthdayCollisionApproxExact_le_birthdayCollisionProb`).
4. **Finite-`m` vs. asymptotic `1 - 1 / e` values (`paper.md:241, 351`, `arXiv:2402.04367`)**:
   As `m → ∞`, both Formula (1) at `k = 2^m` and Formula (5) at `k = 2^{m/2}` (for even `m`)
   converge to `1 - e⁻¹ ∈ (0.632, 0.633)`
   (`Papers.arxiv_2402_04367.tendsto_merkleCollisionProbStandard_two_pow`,
   `Papers.arxiv_2402_04367.tendsto_merkleCollisionProbBirthday_two_pow`,
   `Papers.arxiv_2402_04367.one_sub_inv_exp_bounds`). At finite `m = 4`, Formula (1) at `k = 16`
   evaluates to `1 - (15 / 16)^17 ∈ (0.66, 0.67)`
   (`Papers.arxiv_2402_04367.merkleCollisionProbStandard_four_sixteen_bounds`), and Formula (5)
   at `k = 4` evaluates to `781 / 1024 ≈ 0.7627 > 0.63`
   (`Papers.arxiv_2402_04367.merkleCollisionProbBirthday_four_four`).
5. **Effective-bit-halving heuristic in Formula (5) vs. multi-sample path collisions (`paper.md:343–358`, `arXiv:2402.04367`)**:
   Formula (5) models the birthday strategy by substituting `2⁻ᵐ ↦ 2⁻ᵐ/²` into Formulas (1)–(2),
   exact halving of effective hash length for even `m`
   (`Papers.arxiv_2402_04367.merkleCollisionProbBirthday_even_eq_standard`). For an exact
   `s`-sample attack along a shared level-separated Merkle path of length `k`,
   `Papers.arxiv_2402_04367.merklePathRootLevel_multi_collision_eq_merkleCollisionProb` proves
   that the collision probability equals `merkleCollisionProb (birthdayCollisionProb m s) k`, with
   exponential lower bound `1 - exp (-(k + 1) s (s - 1) / (2 · 2ᵐ))`
   (`Papers.arxiv_2402_04367.merklePathRootLevel_multi_collision_prob_lower_bound`).
