# Feature Homomorphism -- A Cryptographic Scheme For Data Verification Under Ciphertext-Only Conditions

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Huang Neng, *Feature Homomorphism -- A Cryptographic Scheme For Data Verification Under Ciphertext-Only Conditions* (`arXiv:2410.17106v2`).

All definitions, theorems, cryptanalysis results, concrete numerical verifications, and formalization-note witnesses live in `namespace Papers.arxiv_2410_17106` and are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Feature Homomorphism -- A Cryptographic Scheme For Data Verification Under Ciphertext-Only Conditions*
- **Author(s)**: Huang Neng
- **Copyright**: Copyright © 2024 Huang Neng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.17106v2 (`arXiv:2410.17106v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

The formalization is organized into four focused modules re-exported by `Papers/arxiv_2410_17106.lean`, reusing `Mathlib`, `TauCeti` (`TauCeti.Algebra.Field.LinearFractional`, `TauCeti.Topology.Compactification.OnePoint.CrossRatio`), `Cslib` (`Cslib.Crypto.Protocols.PerfectSecrecy.Encryption`), and `CslibFrontier` (`CslibFrontier.Crypto.Primitives.Hash.SHA2`):

| Module | Paper Section(s) | Key Declarations |
| :--- | :--- | :--- |
| `Papers/arxiv_2410_17106/Defs.lean` | §3 (Eqs. (1)–(6)), §4.1 & §4.3 (Eqs. (7), (15)–(16), (18)–(19)) | `FeatureHomomorphicGroup`, `IsReversible`, `IsFeatureHomomorphic`, `fha_eq_chain`, `verifyConsistency_enc`, `withHash`, `withSHA256`, `toEncScheme`, `plainCrossRatio`, `plainCrossRatio_eq_expanded`, `plainCrossRatio_eq_onePoint_crossRatio`, `plainCrossRatio_moebius_invariant`, `plainCrossRatio_affine_invariant`, `pointCrossRatioSq`, `pointCrossRatioReal`, `pointCrossRatioSq_scale_invariant`, `blockMap4` |
| `Papers/arxiv_2410_17106/CentralProjection.lean` | §4.2–§4.5 (Eqs. (8)–(17)) | `CentralProjKey`, `centralProjEnc`, `centralProjDec`, `centralProjDec_centralProjEnc`, `centralProj_signedCrossRatio_fst_eq`, `centralProj_signedCrossRatio_snd_eq`, `centralProj_pointCrossRatioSq_eq`, `centralProj_pointCrossRatioReal_eq`, `eq17CrossRatioSq_eq_pointCrossRatioSq`, `centralProjScheme_isReversible`, `centralProjScheme_isFeatureHomomorphic`, `line_recovery_from_two_ciphertexts`, `center_recovery_from_two_pairs`, `collision_from_affine_transform`, `sec4_4_helloWorld_verification` |
| `Papers/arxiv_2410_17106/ModularElGamal.lean` | §5.2–§5.4 (Eqs. (20)–(33)) | `mod_div_eq_of_mul_eq`, `mod_div_eq_mul_pow_sub_two`, `zmod_sq_add_sq_ne_zero_of_mod_four_eq_three`, `rat_to_zmod_centralProj_compat`, `elGamalEnc`, `elGamalDec`, `elGamalDec_elGamalEnc`, `elGamalEnc_mul_homomorphic`, `projElGamalEnc`, `projElGamalDecMethod1_enc`, `projElGamalDecMethod2_enc`, `projElGamal_crossRatioSq_eq`, `mod_crossRatioSq_key_independent`, `bruteForce_table_size_256`, `randomArrayDec_enc`, `randomArray_crossRatioSq_eq`, `sec5_3_5_verification`, `sec5_3_6_key_independence_verification`, `sec5_4_4_verification` |
| `Papers/arxiv_2410_17106/Universality.lean` | §6.1–§6.4 (Eqs. (34)–(46)) | `CommonFactorExponents`, `CommonFactorHFVKey`, `commonFactorCipherCR`, `commonFactorCipherCR_eq_plainCrossRatio`, `eq38CipherCR_eq_eq37PlainCR`, `verifierRandomCipherCR_eq_eq41`, `listElGamalC2Prod_eq`, `equalizeSums_crossRatio_eq`, `equalizeSums_finset_crossRatio_eq`, `equalizeSumsScheme_isReversible`, `equalizeSumsScheme_isFeatureHomomorphic`, `elGamal_simultaneous_mul_and_feature_homomorphic`, `equalizeSums_simultaneous_mul_and_feature_homomorphic`, `ArithmeticHomomorphicScheme.dec_evalCrossRatio`, `sec6_1_2_verification`, `sec6_3_2_verification`, `sec6_4_verification` |

### Upstream Reuse

- **Cross-ratio and Möbius invariance (`TauCeti`)**: `plainCrossRatio_eq_onePoint_crossRatio` identifies Equation (15) with `OnePoint.crossRatio` (`TauCeti.Topology.Compactification.OnePoint.CrossRatio`), and `plainCrossRatio_moebius_invariant`, `centralProj_signedCrossRatio_fst_eq`, and `centralProj_signedCrossRatio_snd_eq` are proved directly via `TauCeti.moebius_sub_moebius` and `TauCeti.crossRatio_comp_eq_of_sub_eq_div` (`TauCeti.Algebra.Field.LinearFractional`).
- **Encryption scheme interface (`Cslib`)**: `FeatureHomomorphicGroup.toEncScheme` lifts any reversible Feature Homomorphic Algorithm Group into `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme`.
- **SHA-256 hash post-composition (`CslibFrontier`)**: `FeatureHomomorphicGroup.withSHA256` and `isFeatureHomomorphic_withSHA256` compose byte-valued FHAs with `Cslib.Crypto.SHA2.sha256` (`CslibFrontier.Crypto.Primitives.Hash.SHA2`). Note that concrete SHA-256 hex digests of space-separated ASCII strings in Sections 4.4, 5.3.5–5.4.4, and 6.1.2–6.4 are not numerically evaluated in Lean; only the exact pre-hash cross-ratios and abstract SHA-256 post-composition invariance via `withSHA256` are proved.

## Formalization Notes

The following clarified hypotheses, scope notes, and statement discrepancies relative to the source preprint (`arXiv:2410.17106v2`) were identified and verified with compiling witnesses under standard Lean axioms:

1. **Parallel-ray condition sign and cross-ratio boundary (§4.2, Eq. (11); §5.4.1, Eq. (30))**:
   - Equation (9)'s denominator is `a x₀ - a x + b y₀`, which vanishes iff `(x₀ - x) / y₀ = -b / a` (equivalently `(x - x₀) / y₀ = b / a`), whereas Eq. (11) writes `(x - x₀) / y₀ = -b / a` with the opposite sign. `Papers.arxiv_2410_17106.eq11_slope_sign_discrepancy` records that on the paper's key `(5, 6, 2, -3, 4)`, `x = 14` satisfies `(x - x₀) / y₀ = -b / a` with nonzero denominator `-36`, while `x = -4` is the actual vanishing-denominator point.
   - Reversibility (`centralProjDec_centralProjEnc`) holds unconditionally even on the Eq. (11) fallback `(x, 0)`, whereas Eq. (16) Euclidean cross-ratio invariance requires all four points to be non-parallel (`a x₀ - a xᵢ + b y₀ ≠ 0`): `Papers.arxiv_2410_17106.centralProj_parallel_fallback_breaks_crossRatio` verifies on key `(5, 6, 2, -3, 4)` that `(-4, 0, 1, 2)` yields ciphertext squared cross-ratio `2899 / 901 ≠ 25 / 9`.

2. **Signed Eq. (15) vs. unsigned Eq. (16) prior to squaring (§4.3, Eqs. (15)–(16))**:
   - Equation (15) is the signed 1D cross-ratio, which can be negative, whereas Equation (16) uses nonnegative Euclidean distances. `Papers.arxiv_2410_17106.centralProj_pointCrossRatioReal_eq` proves that Eq. (16) equals `|Eq. (15)|` over `ℝ`, and `Papers.arxiv_2410_17106.eq15_ne_eq16_negative_crossRatio` exhibits `(0, 2, 1, 3)` where Eq. (15) is `-1/3` while Eq. (16) is `1/3`. Squaring both sides (as performed in the paper's §4.3 algorithm) yields exact equality (`centralProj_pointCrossRatioSq_eq`).

3. **Known-plaintext center recovery count (§4.5.2)**:
   - Section 4.5.2 remarks that a single plaintext–ciphertext pair suffices to solve for `(x₀, y₀)`. However, one pair gives only a single linear equation constraining `O(x₀, y₀)` to the line through `(x, 0)` and `(x', y')`: `Papers.arxiv_2410_17106.one_plaintext_ciphertext_pair_not_unique` exhibits two distinct valid keys `(5, 6, 2, -3, 4)` and `(20, 3, 2, -3, 4)` that encrypt plaintext `35` to the identical ciphertext `(85/13, 74/13)`. Two distinct non-parallel pairs with nonzero ciphertext y-coordinates uniquely recover `(x₀, y₀)` (`center_recovery_from_two_pairs`).

4. **Non-isotropy condition `a² + b² ≠ 0` modulo `p` (§5.2–§5.4)**:
   - Over `ZMod p`, squared Euclidean cross-ratio invariance (`centralProj_pointCrossRatioSq_eq`, `projElGamal_crossRatioSq_eq`) requires `a² + b² ≠ 0` in `ZMod p`. When `p ≡ 3 (mod 4)` (including the paper's primes `p = 167` and `p = 100043`), this holds automatically for every line (`zmod_sq_add_sq_ne_zero_of_mod_four_eq_three`). For `p ≡ 1 (mod 4)`, isotropic lines exist and collapse the squared Euclidean cross-ratio to `0`: `Papers.arxiv_2410_17106.mod_isotropic_line_breaks_crossRatioSq` exhibits `p = 5`, key `(0, 1, 1, 2, 1)`, and plaintexts `(0, 1, 3, 4)` where `pointCrossRatioSq = 0 ≠ 4 = plainCrossRatioSq`.

5. **Sign of `k_{fi}` in common-factor ciphertext cross-ratios (§6.1.1, Eq. (36); §6.1.2, Eq. (38); §6.2.1, Eq. (42))**:
   - With `k_{f1} = k_f - r_1 - r_2`, `k_{f2} = k_f - r_3 - r_4`, `k_{f3} = k_f - r_1 - r_4`, `k_{f4} = k_f - r_1 - r_3` (Eq. (35), confirmed by the numerical keys in §6.1.2), canceling `y^{r_i}` to a common factor `y^{k_f}` requires multiplying by `y^{+k_{fi}}` rather than `y^{-k_{fi}}`. `Papers.arxiv_2410_17106.eq36_literal_sign_counterexample` shows that on the paper's own §6.1.2 block 0 (`p = 100043`), literal Eq. (36) with `-k_{fi}` evaluates to `5434 ≠ 48345`, whereas the repaired `+k_{fi}` formula (`commonFactorCipherCR`) evaluates to `48345` and holds universally (`commonFactorCipherCR_eq_plainCrossRatio`, `eq38CipherCR_eq_eq37PlainCR`, `sec6_1_2_verification`, `sec6_4_verification`).

6. **Factor `r_{v1}` vs. `r_v⁻¹` in verifier's random array (§6.2.1, Eqs. (41)–(42))**:
   - Equation (41) weights `x₁` by `r_{v1}`, whereas Equation (42) weights `x₁` by `r_v⁻¹`. `Papers.arxiv_2410_17106.eq41_eq42_mismatch_counterexample` shows that over `ZMod 100043` with `r_v = 39` and `(35, 72, 101, 108)`, Eq. (41) equals `6415` while Eq. (42)'s right-hand side equals `70791`. Using the same factor `r_v` on both sides (with `+k_{fi}` exponents) gives exact equality (`verifierRandomCipherCR_eq_eq41`).

7. **Minor typographical notes**:
   - In §5.3.1, `c1 = m × y^r` refers to `c2`, matching `C = (c1, c2)` and Eq. (24).
   - In §6.1.1, the third line of Eq. (35) prints `k_{f2} = k_f - r_1 - r_4` for `k_{f3}`, matching the surrounding discussion in §6.1.1 and Eq. (36).
   - In §6.3.2, the printed 16-integer ciphertext sequence does not correspond to ElGamal encryption of `"#Hello world!{|}"` under the stated parameters `(p = 100043, g = 83, x = 16, r = [11, 31, ..., 28])`, whereas the stated plaintext, equal column sums (`r_S = 100`), and resulting plaintext and ciphertext cross-ratio `39055` are verified in `sec6_3_2_verification`.

8. **Scope of SHA-256 verification (§4.4, §5.3.5–§5.4.4, §6.1.2–§6.4)**:
   - The concrete SHA-256 hex digests of space-separated ASCII string serializations printed in Sections 4.4, 5.3.5–5.4.4, and 6.1.2–6.4 are not numerically evaluated in Lean. Instead, the formalization proves all exact pre-hash cross-ratio values (`sec4_4_helloWorld_verification`, `sec5_3_5_verification`, `sec5_3_6_key_independence_verification`, `sec5_4_4_verification`, `sec6_1_2_verification`, `sec6_3_2_verification`, `sec6_4_verification`) together with abstract SHA-256 post-composition invariance (`FeatureHomomorphicGroup.withSHA256`, `FeatureHomomorphicGroup.isFeatureHomomorphic_withSHA256`).
