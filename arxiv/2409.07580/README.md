# New constructions of pseudorandom codes (`arXiv:2409.07580`)

Lean 4 (`v4.36.0`) formalization of Surendra Ghentiyala and Venkatesan Guruswami, *New constructions of pseudorandom codes* (`arXiv:2409.07580`), verified unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, `admit`, `native_decide`, or custom axioms.

## Source & Attribution

- **Title**: *New constructions of pseudorandom codes*
- **Author(s)**: Surendra Ghentiyala, Venkatesan Guruswami
- **Copyright**: Copyright © 2025 Surendra Ghentiyala, Venkatesan Guruswami (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.07580 (`arXiv:2409.07580`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** Computational hardness assumptions (`LPNAssumption`, `SparseSecretLPNAssumption`, `PlantedHyperloopAssumption`, `GoldreichPRGAssumption`, `WeakPlantedXORAssumption`) are formalized explicitly as `Prop` hypotheses on the corresponding theorems in Sections 2, 4, and 5. Section 6 (space-bounded PRCs) and Appendix A (time-space hardness of sparse LPN) are proved completely unconditionally.

## Module Overview

Root export: [`Papers/arxiv_2409_07580.lean`](Papers/arxiv_2409_07580/) (all declarations live in `namespace Papers.arxiv_2409_07580`).

| Module | Paper Section | Contents |
| :--- | :--- | :--- |
| `Probability.lean` | §2.1–2.2, App. B | Hamming geometry, piling-up lemma, Chernoff bounds, Hoeffding's hypergeometric tail bound, Krawtchouk/hypergeometric parity bias (with counterexamples & sharp repairs), birthday bound, rejection-sampling SD |
| `ReadK.lean` | §6.2 | Shearer's KL-divergence inequality for product distributions & Gavinsky–Lovett–Saks–Srinivasan read-`d` tail inequality |
| `PRCDefs.lean` | §2.3–2.4 | Indistinguishability (`o(1)`, `negl`), LPN & sparse-secret LPN (reusing `Cslib.Crypto.PrimeLWE`), binary channels, secret-key / public-key / zero-bit PRC definitions |
| `Amplification.lean` | §2.4 | Public-key PRC amplification (`amplify_public`) from `1/2 + 1/poly(n)` hypergeometric robustness to `1 - negl(n)` robustness against all `p`-bounded channels |
| `Hyperloop.lean` | §4 | Planted 3-hyperloop & Goldreich `P_5` PRG public-key zero-bit PRC (`hyperloopScheme`), robustness, pseudosoundness, pseudorandomness, main theorem & concrete witness |
| `WeakXORBase.lean` | §5.1–5.2 | Weak planted XOR distributions, `WeakPlantedXORAssumption`, and reduction `XOR_{m,t,0} → XOR_{m,t,ε}` (`plantedXOR_implies_weakPlantedXOR`) |
| `WeakXOR.lean` | §5.3–5.7 | Weak planted XOR public-key zero-bit PRC (`weakXORScheme`), exact decoding probability, robustness, pseudosoundness, pseudorandomness, main theorem & concrete witness |
| `Extractor.lean` | App. A.1–A.4 | `(ε, δ)`-biased sets, `(k, ℓ)`-`L₂`-extractors, `sphere_isEpsDeltaBiased` (Lemma A.3), forward & transpose extractor theorems (Lemma A.4) |
| `BranchingProgramDP.lean` | App. A.5 (part 1) | Layered `LearningBP`, forward DP `bpFullDist`, chi-squared small-bias bound, truncated-path DP, one-step `L₂` bound, mass-loss recursion |
| `BranchingProgramBound.lean` | App. A.5 (part 2) | Significant-vertex convex potential & Garg–Kothari–Liu–Raz branching-program learning and next-bit bounds (Lemma A.5) |
| `TimeSpaceLowerBound.lean` | §6.1, App. A.6 | Asymptotic instantiation for `Θ(log n)`-sparse LPN: unlearnability (Lemma A.6) and next-bit unpredictability (Lemma 6.3) |
| `TimeSpaceRobust.lean` | §6.1–6.2 | Small-space resilient scheme `ssrScheme`, `bounded_dependence` (Lemma 6.7), and `BSC(p)` robustness (Lemma 6.8) |
| `TimeSpaceSound.lean` | §6.3 | `decoding_partial_key` (Lemma 6.9), `δ = 0` soundness counterexample, and repaired `0 < δ` soundness (`timeSpace_sound`, Lemma 6.10) |
| `TimeSpaceBitBP.lean` | §6.4 (part 1) | Bit-level branching programs (`BitBP`), codeword flattening, multi-word distribution `ssrMultiWordFlat`, `LearningBP` DP-to-`PMF` equivalence, and block-run simulation |
| `TimeSpacePRC.lean` | §6.4–6.5 | `unpredictability_of_Enc` (Lemma 6.11), width-preserving Yao hybrid (`timeSpace_pseudorandom`, Lemma 6.12), `timeSpace_main_theorem` (Theorem 6.13), `timeSpace_main_corollary` (Corollary 6.14) & concrete witness |

## Formalization Notes

During formalization of `arXiv:2409.07580`, three edge-case discrepancies were identified in compiled source claims (each is a repairable Case-1 issue: we commit compiling counterexamples under standard Lean axioms together with sharp repaired theorems used in all downstream proofs).

1. **Hypergeometric parity bias min/max product bound (`lem: xor_bias_no_replacement`, `prelims.tex:34-38`, `appendix.tex:41-81`, `arXiv:2409.07580`)**:
   - The lemma states that for `0 ≤ t ≤ m ≤ n` and `X ~ Hyp(n, m, t)`,
     `1/2 + (1/2) · min_{(m-t)/n ≤ p_i ≤ m/(n-t)} ∏_{i=1}^t (1 - 2p_i) ≤ Pr[X even] ≤ 1/2 + (1/2) · max_{(m-t)/n ≤ p_i ≤ m/(n-t)} ∏_{i=1}^t (1 - 2p_i)`.
     The lower bound does not hold unconditionally for small finite parameters, because the inductive step treats the conditional special-element probability at draw `i + 1` as independent of the parity of the first `i` draws. Specifically, at `(n, m, t) = (6, 2, 2)`, the interval `[(m - t)/n, m/(n - t)]` is `[0, 1/2]`, on which `1 - 2p_i ∈ [0, 1]`, so the stated minimum product is `0` and the claimed lower bound is `Pr[X even] ≥ 1/2`. However, `Papers.arxiv_2409_07580.counterexample_xor_bias_no_replacement` proves that for `X ~ Hyp(6, 2, 2)`, `Pr[X even] = 7/15 < 1/2` (so `|7/15 - 1/2| = 1/30`, with exact signed parity bias `hypergeometricParityBias 6 2 2 = -1/15`).
   - **Sharp repair**: `Papers.arxiv_2409_07580.hypergeometric_parity_bias_ge_alternating` proves that under the quantitative separation condition `2 m + t < n` and `2 m t² ≤ (n - 2 m - t)²` (which holds eventually in every asymptotic regime of Sections 4, 5, and 6), the alternating Krawtchouk series satisfies `E[(-1)^X] ≥ (1/2) (1 - (2 m + t) / n)^t > 0`, giving the full inverse-polynomial / `n^{-δ/2}` lower bounds needed for `hyperloop_robustness`, `weakxor_robustness`, and `timeSpace_robust`.

2. **Hypergeometric parity bias upper bound (`cor: xor_bias_no_replacement`, `prelims.tex:39-44`, `appendix.tex:83-102`, `arXiv:2409.07580`)**:
   - The corollary states that for `0 ≤ t ≤ m ≤ n`, `X ~ Hyp(n, m, t)`, and `p` maximizing `|1 - 2p|` subject to `(m - t)/n ≤ p ≤ m/(n - t)`, both `Pr[X even] ≤ 1/2 + (1/2) |1 - 2p|^t` and `Pr[X odd] ≤ 1/2 + (1/2) |1 - 2p|^t`. When `t` is even and `m` is close to `n / 2`, the exact Krawtchouk fluctuation exceeds `|1 - 2p|^t`. Specifically, at `(n, m, t) = (100, 50, 2)`, `|1 - 2p|` on `[48/100, 50/98]` is maximized at `p = 48/100` with `|1 - 2p| = 1/25`, giving upper bound `1/2 + (1/2) |1 - 2 · (48/100)|^2 = 313/625`. However, `Papers.arxiv_2409_07580.counterexample_cor_xor_bias_no_replacement` proves that `Pr[X odd] = 50/99 > 313/625` (with exact signed parity bias `hypergeometricParityBias 100 50 2 = -1/99`, so `Pr[X even] = 49/99`).
   - **Sharp repair**: `Papers.arxiv_2409_07580.hypergeometric_parity_bias_abs_le` establishes the unconditional Krawtchouk upper bound `|E[(-1)^X]| ≤ ((|n - 2m| + √(t · min(m, n - m))) / (n - t))^t` (hence `Pr[X even], Pr[X odd] ≤ 1/2 + (1/2) |E[(-1)^X]|`) for all `m ≤ n` and `t < n`, directly recovering all asymptotic upper-bound applications in Section 6 (`decoding_partial_key`) and Appendix A (`sphere_isEpsDeltaBiased`).

3. **Boundary case `δ = 0` in Section 6 soundness (Lemma 6.10 at `time-space.tex:121-134`, Theorem 6.13 at `time-space.tex:167-180`, Corollary 6.14 at `time-space.tex:183-199`, `arXiv:2409.07580`)**:
   - Lemma 6.10 (the soundness lemma), Theorem 6.13, and Corollary 6.14 permit `0 ≤ δ ≤ 1/100` with `k' ≥ n^δ` and acceptance threshold `k'/2 + n^δ √k'`. At `δ = 0`, the lower bound `k' ≥ n^0 = 1` allows constant `k'`, and the threshold becomes `k'/2 + √k'`, which is crossed with constant probability rather than `negl(n)`. `Papers.arxiv_2409_07580.counterexample_timeSpace_sound_delta_zero` proves that at `δ = 0, k' = 4, ℓ = 1`, for every even block length `n = 2 m` (`m ≥ 1`), the balanced word `x = a || 0⁴` (with `|a| = m`) satisfies `Pr_{sk}[Decode(sk, x) = 1] = 1/16`, independent of `m`.
   - **Sharp repair**: Tightening the range to `0 < δ ≤ 1/100` (which matches the informal summary `δ > 0` at `time-space.tex:201` and `introduction.tex:76-78`) yields `exp(-n^{2δ} / 2) = negl(n)` soundness (`Papers.arxiv_2409_07580.timeSpace_sound`), as well as `Papers.arxiv_2409_07580.timeSpace_main_theorem` and `Papers.arxiv_2409_07580.timeSpace_main_corollary`.

## Theorem Mapping

| Paper Result | Source Location | Lean Declaration (`Papers.arxiv_2409_07580.*`) |
| :--- | :--- | :--- |
| Def. 2.1 (`δ`-biased string) | `prelims.tex:9-11` | `IsDeltaBiased` |
| Lemma 2.2 (piling-up lemma) | `prelims.tex:13-17` | `xoring_bias` |
| Lemma 2.3 (Chernoff bound) | `prelims.tex:19-26` | `chernoff_upper`, `chernoff_lower` |
| Lemma 2.4 (hypergeometric Hoeffding bound) | `prelims.tex:29-33` | `hypergeometric_hoeffding_upper` |
| Restatable Lemma (`lem: xor_bias_no_replacement`) | `prelims.tex:34-38`, `appendix.tex:41-81` | `counterexample_xor_bias_no_replacement`, `hypergeometric_parity_bias_ge_alternating` |
| Restatable Corollary (`cor: xor_bias_no_replacement`) | `prelims.tex:39-44`, `appendix.tex:83-102` | `counterexample_cor_xor_bias_no_replacement`, `hypergeometric_parity_bias_abs_le` |
| Lemma 2.5 (birthday bound) | `prelims.tex:47-51` | `birthday_bound` |
| Fact 2.7 (rejection-sampling statistical distance) | `prelims.tex:58-61` | `rejection_sample_sd` |
| Assump. 2.8–2.9 (`LPN`, sparse-secret `LPN`) | `prelims.tex:71-93` | `LPNAssumption`, `SparseSecretLPNAssumption`, `lpn_normalForm_advantage_le` |
| Defs. 2.10–2.15 (channels & PRCs) | `prelims.tex:97-160` | `IsPBoundedChannel`, `hypergeometricChannel`, `SecretKeyPRC`, `PublicKeyPRC`, `prcRate`, `ZeroBitSecretKeyPRC`, `ZeroBitPublicKeyPRC` |
| Lemma 2.16 (public-key PRC amplification) | `prelims.tex:164-208` | `amplifyPublicPRC`, `amplify_public` |
| Def. 4.1, Const. 4.2, Assump. 4.3 & 4.5, Const. 4.6 | `hyperloop.tex:2-75` | `IsHyperloop`, `plantedHyperloopDist`, `PlantedHyperloopAssumption`, `GoldreichPRGAssumption`, `hyperloopScheme` |
| Lemma 4.7 (hyperloop parity bias) | `hyperloop.tex:79-85` | `bias_hyperloop` |
| Lemma 4.8 (hyperloop robustness) | `hyperloop.tex:88-104` | `hyperloop_robustness_finite`, `hyperloop_robustness` |
| Lemma 4.9 (hyperloop pseudosoundness) | `hyperloop.tex:108-115` | `hyperloop_pseudosoundness` |
| Lemma 4.10 (hyperloop pseudorandomness) | `hyperloop.tex:118-124` | `hyperloop_pseudorandomness` |
| Theorem 1.1 / Theorem 4.11 (hyperloop PRC main theorem) | `hyperloop.tex:127-133` | `hyperloop_main_theorem`, `hyperloop_nonvacuous_witness` |
| Const. 5.1, Assump. 5.2 (weak planted XOR) | `weakxor.tex:6-26` | `plantedXORDist`, `WeakPlantedXORAssumption` |
| Theorem 5.3 (`XOR_{m,t,0} → XOR_{m,t,ε}`) | `weakxor.tex:34-78` | `weakPlantedXOR_advantage_le`, `plantedXOR_implies_weakPlantedXOR` |
| Const. 5.4 (`weakXOR` construction) | `weakxor.tex:84-95` | `weakXORScheme` |
| Lemma 5.5 (`weakXOR` robustness) | `weakxor.tex:97-115` | `weakxor_decode_prob_eq`, `weakxor_robustness_finite`, `weakxor_robustness` |
| Lemma 5.6 (`weakXOR` pseudosoundness) | `weakxor.tex:118-125` | `weakxor_pseudosoundness` |
| Lemma 5.7 (`weakXOR` pseudorandomness) | `weakxor.tex:128-135` | `multiLPN_randReducer_advantage_eq`, `weakxor_pseudorandomness` |
| Theorem 1.2 (restated in §5.7, `weakXOR` PRC main theorem) | `introduction.tex:65-68`, `weakxor.tex:142-146` | `weakxor_main_theorem`, `weakxor_nonvacuous_witness` |
| Defs. 6.1–6.2, Lemma 6.3 (time-space sparse LPN hardness) | `time-space.tex:3-16` | `sparseParityMatrix`, `NextBitUnpredictable`, `sparseLPN_timeSpace_nextBit_unpredictable` |
| Const. 6.4 (`SSR` space-bounded PRC) | `time-space.tex:21-35` | `ssrScheme` |
| Def. 6.5 (read-`k` family), Lemma 6.6 (GLSS tail bound) | `time-space.tex:42-57` | `IsReadD`, `readD_sum_ge_le_exp`, `readD_sum_le_le_exp` |
| Lemma 6.7 (bounded dependence) | `time-space.tex:59-65` | `bounded_dependence` |
| Lemma 6.8 (`SSR` robustness) | `time-space.tex:67-106` | `timeSpace_robust_finite`, `timeSpace_robust` |
| Lemma 6.9 (decoding partial key) | `time-space.tex:112-119` | `decoding_partial_key` |
| Lemma 6.10 (`SSR` soundness, repaired `0 < δ`) | `time-space.tex:121-134` | `counterexample_timeSpace_sound_delta_zero`, `timeSpace_sound` |
| Lemma 6.11 (unpredictability of `Enc`) | `time-space.tex:138-156` | `ssr_nextBit_reduction_finite`, `unpredictability_of_Enc` |
| Lemma 6.12 (pseudorandomness of `SSR`) | `time-space.tex:158-163` | `bitBP_yao_hybrid_finite`, `timeSpace_pseudorandom` |
| Theorem 6.13 (space-bounded PRC main theorem, repaired `0 < δ`) | `time-space.tex:167-180` | `timeSpace_main_theorem` |
| Corollary 6.14 (linear-length space-bounded PRC, repaired `0 < δ`) | `time-space.tex:183-199` | `timeSpace_main_corollary`, `timeSpace_nonvacuous_witness` |
| App. A Defs. A.1–A.2, Lemmas A.3–A.6 | `appendix.tex:3-39` | `IsEpsDeltaBiased`, `IsL2Extractor`, `sphere_isEpsDeltaBiased`, `l2Extractor_of_epsDeltaBiased`, `l2Extractor_transpose_of_epsDeltaBiased`, `l2Extractor_bp_learning_and_nextBit_bound`, `sparseLPN_timeSpace_unlearnable` |
