# Pseudorandomness, Symmetry, Smoothing: I

Lean 4 formalization of **Pseudorandomness, Symmetry, Smoothing: I** by Harm Derksen, Peter Ivanov, Chin Ho Lee, and Emanuele Viola (LIPIcs CCC 2024, `doi:10.4230/LIPIcs.CCC.2024.18`).

## Source & Attribution

- **Title**: *Pseudorandomness, Symmetry, Smoothing: I*
- **Author(s)**: Harm Derksen, Peter Ivanov, Chin Ho Lee, Emanuele Viola
- **Copyright**: Copyright © Harm Derksen, Peter Ivanov, Chin Ho Lee, Emanuele Viola (retained under CC BY 4.0).
- **Source**: `lipics-ccc-2024-18`; DOI: https://doi.org/10.4230/LIPIcs.CCC.2024.18; LIPIcs CCC 2024
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source proceedings article. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

- [`Papers/lipics-ccc-2024-18.lean`](Papers/lipics_ccc_2024_18/): Umbrella export module.
- [`Defs.lean`](Papers/lipics_ccc_2024_18/Defs.lean): Hypercube sign-sums (`signSum`, `hammingWeight`), expectations and probabilities (`expect`, `prob`), `noisePMF`, `uniformPMF`, `IsEpsKBiased`, `IsKWiseUniform`, `IsEpsBiased`, `IsSymmetricDist`, `Fools`, `tvDist`, `xorPMF`, `noiseOp`, `condPMF`, `krawtchoukBar`, `normKrawtchoukBar`, `binEntropy2`, and `distAlphaFn`.
- [`KrawtchoukBounds.lean`](Papers/lipics_ccc_2024_18/KrawtchoukBounds.lean): Real-rootedness truncation (`Fact 37`), `Lemma 39`, `Lemma 36` (and equality counterexample), `Corollary 16`, `Proposition 17`, `Corollary 18`, `Fact 42`, `Lemma 41`, `Claim 40` (with counterexamples for missing side conditions), and `Claim 15`.
- [`SmallBiasDistance.lean`](Papers/lipics_ccc_2024_18/SmallBiasDistance.lean): `Lemma 2` (closeness of `(\varepsilon, k)`-biased distributions to `k`-wise uniform), `Lemma 8` (noisy closeness disproof and sharp repair), `Fact 26`, `Lemma 27`, `Corollary 28`, `Fact 29`, `Claim 30`, and `Claim 31`.
- [`BoundedUniformNoise.lean`](Papers/lipics_ccc_2024_18/BoundedUniformNoise.lean): `Theorem 7(i)` (`kWiseUniform_noise_fools_symmetric`).
- [`SmallBiasNoise.lean`](Papers/lipics_ccc_2024_18/SmallBiasNoise.lean): `Theorem 7(ii)` disproof (`not_theorem7_ii_unguarded`), sharp repairs (`epsBiased_noise_fools_symmetric_of_rho_ge`, `epsBiased_noise_fools_symmetric_of_rho_mul_sqrt_le`, `epsBiased_noise_fools_symmetric_all_rho`, `not_epsBiased_all_rho_linear_sqrt`), and `Corollary 12` polylog-block impossibility (`polylog_block_symmetric_advantage_le`).
- [`DistAlpha.lean`](Papers/lipics_ccc_2024_18/DistAlpha.lean): `Claim 20` (`distAlphaPMF`), `Claim 21`, `Claim 22`, `Claim 23` (disproof and sharp repair), and `Theorem 9` (`exists_smallBias_threshold_separation`).
- [`SymmetricLowerBounds.lean`](Papers/lipics_ccc_2024_18/SymmetricLowerBounds.lean): `Claim 24` (`exists_boolean_symmetric_of_bounded`), `Claim 25` (typo disproof and `(2k)`-wise uniform repair), and `Theorem 10` (single-Boolean-test quantifier-order disproof and repaired bounded/Boolean separations).
- [`CircuitGadgets.lean`](Papers/lipics_ccc_2024_18/CircuitGadgets.lean): `Claim 35` (`exists_mod_symmetric_smallBias_lower_bound`), binomial tail lower bound (`binomial_tail_lower_bound`), `blockThresholdOfThresholds`, `blockProductPMF`, ROBP gadget, DNF/AC⁰ circuit gadgets, and Chebyshev amplification.
- [`SmallBiasLowerBounds.lean`](Papers/lipics_ccc_2024_18/SmallBiasLowerBounds.lean): `Corollary 11` (`exists_smallBias_readOnceBP_separation`, `exists_smallBias_readOnceBP_separation_of_le_half`) and `Corollary 12` (`exists_smallBias_ac0_separation`).
- [`ShiftedSymmetricBase.lean`](Papers/lipics_ccc_2024_18/ShiftedSymmetricBase.lean): Shared entropy, Krawtchouk, and Fourier band helpers (`fEnds`, `fMid`, `midTerm`) for Section 4.
- [`ShiftedSymmetric.lean`](Papers/lipics_ccc_2024_18/ShiftedSymmetric.lean): `Theorem 32` (`shifted_symmetric_smallBias_fools_symmetric`), `Corollary 33` (`xor_symmetric_smallBias_fools_symmetric`), and `Theorem 13` (`xor_two_symmetric_smallBias_fools_all`).
- [`ShiftedSymmetricGeneral.lean`](Papers/lipics_ccc_2024_18/ShiftedSymmetricGeneral.lean): `Theorem 34` (`shifted_symmetric_smallBias_fools_symmetric_general`) and non-vacuity witness (`exists_theorem34_nonvacuous_witness`).
- [`TypicalShiftsBase.lean`](Papers/lipics_ccc_2024_18/TypicalShiftsBase.lean): Shared entropy, calculus, Parseval shift identity, and tail helpers for Section 5.
- [`TypicalShifts.lean`](Papers/lipics_ccc_2024_18/TypicalShifts.lean): `Theorem 14` (`typical_shift_fools_symmetric` with exact bound $6(k/n)^{(k-1)/4}$, plus Section 5 threshold forms `typical_shift_fools_symmetric_sq` and `typical_shift_fools_symmetric_sqrt`) and non-vacuity witness (`exists_theorem14_nonvacuous_witness`).

## Claim-by-Claim Mapping

| Paper Item | Lean Declaration(s) |
| --- | --- |
| Definition 1 ($\delta$-fooled) | `Papers.lipics_ccc_2024_18.Fools` |
| Lemma 2 ($(\varepsilon,k)$-bias close to $k$-wise uniform) | `Papers.lipics_ccc_2024_18.exists_kWiseUniform_tvDist_le`, `exists_symm_kWiseUniform_tvDist_le` |
| Definition 5 ($N_\rho$, $D \cdot N_\rho$, $T_\rho f$) | `Papers.lipics_ccc_2024_18.noisePMF`, `xorPMF`, `noiseOp` |
| Theorem 7(i) ($2k$-wise uniform + noise) | `Papers.lipics_ccc_2024_18.kWiseUniform_noise_fools_symmetric` |
| Theorem 7(ii) (small-bias + noise) | `Papers.lipics_ccc_2024_18.not_theorem7_ii_unguarded`, `epsBiased_noise_fools_symmetric_of_rho_ge`, `epsBiased_noise_fools_symmetric_of_rho_mul_sqrt_le`, `epsBiased_noise_fools_symmetric_all_rho`, `not_epsBiased_all_rho_linear_sqrt` |
| Lemma 8 (noisy $(\varepsilon,k)$-bias closeness) | `Papers.lipics_ccc_2024_18.not_lemma8_unguarded`, `exists_kWiseUniform_noise_tvDist_le` |
| Theorem 9 (threshold separation for $D \cdot N_\rho$) | `Papers.lipics_ccc_2024_18.exists_smallBias_threshold_separation` |
| Theorem 10 (symmetric separation for $D \cdot N_\rho$) | `Papers.lipics_ccc_2024_18.not_theorem10_single_boolean_test`, `exists_smallBias_symmetric_separation`, `exists_smallBias_symmetric_boolean_separation` |
| Corollary 11 (read-once branching programs) | `Papers.lipics_ccc_2024_18.exists_smallBias_readOnceBP_separation`, `exists_smallBias_readOnceBP_separation_of_le_half` |
| Corollary 12 ($\mathrm{AC}^0$ circuits) | `Papers.lipics_ccc_2024_18.exists_smallBias_ac0_separation`, `polylog_block_symmetric_advantage_le` |
| Theorem 13 (XOR of two symmetric small-bias) | `Papers.lipics_ccc_2024_18.xor_two_symmetric_smallBias_fools_all` |
| Theorem 14 (typical shifts fool symmetric tests) | `Papers.lipics_ccc_2024_18.typical_shift_fools_symmetric`, `typical_shift_fools_symmetric_sq`, `typical_shift_fools_symmetric_sqrt`, `exists_theorem14_nonvacuous_witness` |
| Claim 15 (Krawtchouk lower bound) | `Papers.lipics_ccc_2024_18.normKrawtchoukBar_ge`, `krawtchoukBar_ge`, `not_claim15_of_gt_half` |
| Corollary 16 (Krawtchouk upper bound) | `Papers.lipics_ccc_2024_18.abs_normKrawtchoukBar_le`, `abs_krawtchoukBar_le` |
| Proposition 17 (binary entropy Krawtchouk bound) | `Papers.lipics_ccc_2024_18.abs_krawtchoukBar_le_binEntropy2`, `logb_abs_krawtchoukBar_le_binEntropy2` |
| Corollary 18 (quadratic entropy Krawtchouk bound) | `Papers.lipics_ccc_2024_18.abs_krawtchoukBar_le_binEntropy2_sq` |
| Definition 19 & Claim 20 ($D_\alpha \ge 0$) | `Papers.lipics_ccc_2024_18.distAlphaFn`, `distAlphaFn_nonneg`, `distAlphaPMF` |
| Claim 21 (properties of $D_\alpha$) | `Papers.lipics_ccc_2024_18.distAlphaPMF_kWiseUniform`, `distAlphaPMF_epsBiased`, `distAlphaPMF_epsBiased_pow`, `distAlphaPMF_close_twoKWiseUniform` |
| Claim 22 ($D_\alpha \cdot N_\rho = D_{\alpha\rho^2}$) | `Papers.lipics_ccc_2024_18.distAlphaPMF_xor_noisePMF` |
| Claim 23 ($D_\alpha$ tail probability) | `Papers.lipics_ccc_2024_18.not_claim23_at_two_sqrt_kn`, `prob_signSum_distAlpha_ge` |
| Claim 24 (Boolean derandomization) | `Papers.lipics_ccc_2024_18.exists_boolean_symmetric_of_bounded` |
| Claim 25 ($D_\alpha$ vs $(2k)$-wise uniform) | `Papers.lipics_ccc_2024_18.not_claim25_kWise`, `distAlpha_separates_twoKWise` |
| Fact 26 (symmetric Fourier coefficients) | `Papers.lipics_ccc_2024_18.fourierCoeff_eq_of_isSymmetric`, `choose_mul_fourierCoeff_sq_le_one`, `abs_fourierCoeff_le_inv_sqrt_choose` |
| Lemma 27 & Corollary 28 ($2k$-wise moments & tail) | `Papers.lipics_ccc_2024_18.expect_signSum_pow_le_of_kWiseUniform`, `prob_abs_signSum_ge_le` |
| Fact 29 (conditioning TV bound) | `Papers.lipics_ccc_2024_18.tvDist_cond_le_of_spec` |
| Claim 30 (symmetric TV via weights) | `Papers.lipics_ccc_2024_18.tvDist_eq_weight_tvDist_of_isSymmetric` |
| Claim 31 (uniform-weight parity bias) | `Papers.lipics_ccc_2024_18.uniformWeightPMF`, `abs_expect_uniformWeightPMF_chi` |
| Theorem 32 (shifted symmetric small-bias) | `Papers.lipics_ccc_2024_18.shifted_symmetric_smallBias_fools_symmetric` |
| Corollary 33 (XOR with one symmetric) | `Papers.lipics_ccc_2024_18.xor_symmetric_smallBias_fools_symmetric` |
| Theorem 34 (general shift bound) | `Papers.lipics_ccc_2024_18.shifted_symmetric_smallBias_fools_symmetric_general`, `exists_theorem34_nonvacuous_witness` |
| Claim 35 (modular lower bound) | `Papers.lipics_ccc_2024_18.exists_mod_symmetric_smallBias_lower_bound` |
| Lemma 36 (elementary symmetric bound) | `Papers.lipics_ccc_2024_18.elemSymm_abs_le`, `elemSymm_abs_le_one`, `elemSymm_abs_eq_of_const_or_one`, `not_elemSymm_equality_only_if` |
| Fact 37 & Lemma 39 (real-rooted truncation) | `Papers.lipics_ccc_2024_18.attainable_truncate`, `attainable_bound`, `attainable_bound_sq` |
| Claim 40, Lemma 41, Fact 42 (Krawtchouk ratio) | `Papers.lipics_ccc_2024_18.krawtchoukStd_lower_bound`, `krawtchoukStd_pos_and_ratio_ge`, `not_krawtchouk_ratio_gt_of_gt_half`, `not_krawtchouk_ratio_strict_gt`, `not_krawtchouk_ratio_of_i_gt_half`, `not_claim40_of_l_gt_half`, `choose_mul_krawtchouk_symm` |

## Formalization Notes

Several statements in the source proceedings paper (`lipics-ccc-2024-18/paper.md`, `doi:10.4230/LIPIcs.CCC.2024.18`) omit side conditions, contain minor constant/exponent slips, or state a quantifier order that fails literally; wherever a literal reading fails, the formalization provides both a standard-Lean-axioms counterexample and a sharp repaired theorem carrying all downstream applications:

- **Lemma 8 & Theorem 7(ii)** (`paper.md:109`, `paper.md:100–104`): The unguarded bound $\bigl(\frac{e^3 \rho n}{k}\bigr)^{k/2} \varepsilon$ fails when $\rho n < k$ (for instance at $n = k = 4$, $\varepsilon = 1/2$, $\rho = 1/(4 e^6)$ in `not_lemma8_unguarded`), and the unguarded Theorem 7(ii) bound $c_2 (e\rho)^{k/2}$ fails at small $\rho$ (`not_theorem7_ii_unguarded`). Under the sharp guard $\rho = 0 \lor k \le \rho n$, Lemma 8 holds in `exists_kWiseUniform_noise_tvDist_le`, and Theorem 7(ii) holds under $\rho = 0 \lor (4k/n)^3 \le \rho$ (`epsBiased_noise_fools_symmetric_of_rho_ge`) as well as unconditionally with an explicit small-$\rho$ remainder (`epsBiased_noise_fools_symmetric_all_rho`).
- **Claim 15, Claim 40 & Lemma 41** (`paper.md:208`, `paper.md:1003–1010`):
  - `Claim 15` (`normKrawtchoukBar_ge`, `krawtchoukBar_ge`) requires $2k \le n$ and fails when $2k > n$ (`not_claim15_of_gt_half` at $n = 2, k = 2$).
  - `Lemma 41` (`krawtchoukStd_pos_and_ratio_ge`) requires $2i < n$ (`not_krawtchouk_ratio_of_i_gt_half` at $n = 3, i = 3, \ell = 1$), $2\ell \le n$ and $\ell < n$ (`not_krawtchouk_ratio_gt_of_gt_half` at $n = 4, i = 0, \ell = 3$), and non-strict inequality $\ge$ rather than strict $>$ (`not_krawtchouk_ratio_strict_gt`, where equality holds at $n = 2, i = 0, \ell = 1$ and $n = 4, i = 0, \ell = 0$).
  - `Claim 40` (`krawtchoukStd_lower_bound`) requires $2\ell \le n$ (`not_claim40_of_l_gt_half` at $n = 4, i = 1, \ell = 4$) and $2i < n$ (`not_krawtchouk_ratio_of_i_gt_half` at $n = 3, i = 3, \ell = 1$).
- **Claim 23 & Theorem 9** (`paper.md:273`, `paper.md:113`): Applying Claim 15 to $\bar{K}(2k, t)$ requires $4k \le n$ and $t \ge 2\sqrt{2k(n - 2k)}$, and produces $(\alpha t^2 / (8kn))^k$ rather than $t \ge 2\sqrt{kn}$ and $(\alpha t^2 / (4kn))^k$; at $n = 42, k = 6, t = 32$ we have $t \ge 2\sqrt{kn}$ yet $\bar{K}(12, 32) = -467976 < 0$ (`not_claim23_at_two_sqrt_kn`). Claim 23 is proved for $4k \le n$ (`prob_signSum_distAlpha_ge`), and Theorem 9 (`exists_smallBias_threshold_separation`) is proved in the non-degenerate regime $16k \le n$ (where the binomial tail lower bound holds and $4k \le n$) at the repaired threshold $2\sqrt{2kn}$.
- **Claim 25 & Theorem 10** (`paper.md:324`, `paper.md:125–129`): Claim 25 writes "$k$-wise uniform" where the proof uses "$(2k)$-wise uniform" (`not_claim25_kWise` vs. `distAlpha_separates_twoKWise`). In Theorem 10, a single Boolean symmetric test $f : \{-1, 1\}^n \to \{0, 1\}$ chosen before $D_{2k}$ cannot separate $D \cdot N_\rho$ from every $(2k)$-wise uniform $D_{2k}$ (`not_theorem10_single_boolean_test` at $n = 4, k = 1, \rho = 1/500$), and $\log(1/(2\rho))$ changes sign for $\rho > 1/2$. The formalization proves both the single bounded symmetric test $f : \{-1, 1\}^n \to [0, 1]$ (`exists_smallBias_symmetric_separation`) and the per-$D_{2k}$ Boolean symmetric test (`exists_smallBias_symmetric_boolean_separation`), replacing $\log(1/(2\rho))$ by $\log(2/\rho)$.
- **Corollaries 11 & 12** (`paper.md:138`, `paper.md:152–154`): Corollary 11 uses $\log(2/\rho)$ across all $\rho \in (0, 1]$ (`exists_smallBias_readOnceBP_separation`, matching $\log(1/\rho)$ on $(0, 1/2]$ in `exists_smallBias_readOnceBP_separation_of_le_half`). For Corollary 12, the polylogarithmic-block construction yields bias $(\log n)^{-c_\rho \log \log n}$ (`exists_smallBias_ac0_separation`), while `polylog_block_symmetric_advantage_le` shows that the polylogarithmic-block symmetric-test proof mechanism in `paper.md:154` cannot achieve inverse-polylogarithmic advantage at bias $n^{-c_\rho \log \log n}$ for $\rho \in (0, 1/e)$.
- **Lemma 36** (`paper.md:850`): The equality characterization's "only if" clause fails at $n = 2, \ell = 2, y = (1, -1)$ (`not_elemSymm_equality_only_if`); the inequality (`elemSymm_abs_le`) and sufficient equality condition (`elemSymm_abs_eq_of_const_or_one`) are proved in full.
- **Theorem 34** (`paper.md:667–743`): In `paper.md:670`, the statement writes $(e^3 n / (2k))^{k/2} \varepsilon$, whereas `paper.md:679` defines $\delta := (e^3 n / (2k))^k \varepsilon$ and `paper.md:729` (Eq. (19)) bounds the error via $3\Pr[D_{\mathrm{sym}} \notin G]^{1/2} + 2\delta$ with $\Pr[D_{\mathrm{sym}} \notin G] \le \sqrt{2}(2nk/(et^2))^k + \delta$ (`paper.md:683`, Eq. (16)), which produces $\delta^{1/2} = ((e^3 n / (2k))^k \varepsilon)^{1/2} = (e^3 n / (2k))^{k/2}\varepsilon^{1/2}$ rather than $\delta$ (`paper.md:742`) or $(e^3 n / (2k))^{k/2}\varepsilon$ (`paper.md:670`). `shifted_symmetric_smallBias_fools_symmetric_general` formalizes the exact bound proved by Eqs. (16)–(20).
- **Theorem 14** (`paper.md:170–174`, `paper.md:804–838`): `typical_shift_fools_symmetric` proves the exact Theorem 14 bound $6 (k/n)^{(k-1)/4}$ for all $1 \le k \le n$ (via threshold $t = 0.61 n$ and a three-regime entropy/Krawtchouk analysis), while `typical_shift_fools_symmetric_sq` and `typical_shift_fools_symmetric_sqrt` record the exact $(k - 1)/8$ bound obtained at Section 5's threshold $t = (k n^3 / (2e))^{1/4}$.
