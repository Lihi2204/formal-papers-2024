# Selective Encryption using Segmentation Mask with Chaotic Henon Map for Multidimensional Medical Images (`arXiv:2403.04781`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, preprocessing transformations,
chaotic Hénon dynamical system properties, image quality metrics, selective XOR encryption and
decryption algorithm, amortized retrieval-cost analysis, and cryptographic security
characterization from `arXiv:2403.04781`.

## Source & Attribution

- **Title**: *Selective Encryption using Segmentation Mask with Chaotic Henon Map for Multidimensional Medical Images*
- **Author(s)**: S Arut Prakash, Aditya Ganesh Kumar, Prabhu Shankar K. C., Lithicka Anandavel, Aditya Lakshmi Narayanan
- **Copyright**: Copyright © 2024 S Arut Prakash, Aditya Ganesh Kumar, Prabhu Shankar K. C., Lithicka Anandavel, Aditya Lakshmi Narayanan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.04781 (`arXiv:2403.04781v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All theorems in `Papers.arxiv_2403_04781` are proved with zero `sorry` under standard Lean
axioms. The formalization covers every mathematical formula, algorithm, lossless-recovery claim,
ideal evaluation-metric benchmark, and amortized retrieval speedup argument in `arXiv:2403.04781`,
together with an information-theoretic and one-time semantic-security characterization of selective
XOR encryption using `Cslib` and `CslibFrontier`. Empirical deep-learning experiments reported in
the preprint (training 3D ResNet-10/18/34/50 on MRBrainS18/3DSeg-8, empirical Dice curves in Fig. 8,
measured runtimes in Fig. 9, and empirical encrypted-image metrics in Table 3) are experimental
benchmarks outside formal proof.

## Module Structure

- `Papers/arxiv_2403_04781.lean` (`Papers.arxiv_2403_04781`): top-level re-export module.
- `Papers/arxiv_2403_04781/Preprocessing.lean`:
  - Section 3.1 / Table 2: 11-class MRBrainS18 labels (`MRBrainS18Label`) and binary Brain ROI
    merging (`mergeBrainROI`, `mergeBrainROIVolume`).
  - Section 3.2: axis-wise spatial normalization (`spatialNormalizedSize`,
    `spatialNormalizeVolumeSize`), empirical moments (`sampleMean`, `sampleVariance`,
    `sampleCovariance`, `sampleStdDev`), and z-score intensity normalization (`zScoreNormalize`)
    with zero-mean, unit-variance, positive affine-invariance, and exact-recovery theorems.
  - Section 2.1 & Section 6 / Fig. 8: Sørensen–Dice (`diceCoeff`) and IoU (`iouCoeff`) bounds,
    exact `Dice = 1 ↔ P = G` characterization, and the identity `Dice = 2 * IoU / (1 + IoU)`.
- `Papers/arxiv_2403_04781/HenonMap.lean`:
  - Section 3.3 & Section 5: the 2D Hénon map (`henonMap`), classical chaotic parameters
    `(a, b) = (1.4, 0.3)` (`classicalA`, `classicalB`), and the paper's key `(0.1, 0.1)`
    (`paperKey`).
  - Failure of superposition / nonlinearity (`henonMap_not_linear`,
    `henonMap_centered_not_additive`), global bijectivity iff `b ≠ 0` (`henonMap_bijective_iff`,
    `henonEquiv`, `henonHomeomorph`), trajectory disjointness (`henonMap_iterate_injective`), exact
    Fréchet derivative (`hasFDerivAt_henonMap`), constant Jacobian determinant `-b`
    (`det_henonJacobianMatrix`), fixed-point classification (`fixedPoints_henonMap_eq_pair`),
    hyperbolic saddle instability of both classical fixed points
    (`classical_fixedPoints_hyperbolic`), genuine period-2 orbit (`minimalPeriod_henonPeriodTwoPt`),
    and Hénon's 1976 absorbing trapping quadrilateral (`henonMap_mapsTo_trappingRegion`) proving
    global boundedness of every iterate from `paperKey = (0.1, 0.1)`
    (`paperKey_orbit_mem_trappingRegion`, `paperKey_orbit_bounded`).
- `Papers/arxiv_2403_04781/Metrics.lean`:
  - Section 3.4 & Section 6: `mse`, `rmse` (including metric-space symmetry, definiteness, and
    triangle inequality `rmse_triangle`), extended-real decibel `psnr` / `psnr8Bit`
    (`psnr_eq_top_iff`, strict anti-monotonicity `psnr_strictAnti_mse`, and
    `psnr_eq_twenty_mul_logb_rmse`), canonical Wang–Bovik `ssim` and `uqi` (`uqi_eq_ssim_zero`,
    `abs_ssim_le_one`, `neg_one_lt_ssim`, unique maximum characterization `ssim_eq_one_iff`,
    `abs_uqi_le_one`, `uqi_self`), and compiling counterexamples for the Section 3.4 display
    equations.
- `Papers/arxiv_2403_04781/SelectiveEncryption.lean`:
  - Section 4 & Section 5: selective bitwise XOR encryption and decryption (`selectiveEncrypt`,
    `selectiveDecrypt`, `selectiveEncryptEquiv`), Hénon transformation matrix pipeline
    (`henonTransformMatrix`, `defaultHenonQuant`, `henonSelectiveEncrypt`, `henonSelectiveDecrypt`),
    exact lossless recovery (`selectiveDecrypt_selectiveEncrypt`, `henonSelectiveDecrypt_encrypt`),
    key-mismatch failure (`selectiveDecrypt_ne_of_key_mismatch`), and the keystream shape-invariance
    characterization (`stateful_selectiveRoundtrip_iff`).
  - Section 6: end-to-end ideal lossless metrics (`mse_original_decrypted`,
    `rmse_original_decrypted`, `psnr_original_decrypted`, `ssim_original_decrypted`,
    `uqi_original_decrypted`) and ROI-weighted encryption MSE/RMSE upper bounds
    (`mse_selectiveEncrypt_le`, `rmse_selectiveEncrypt_le`).
  - Abstract, Sections 1 & 8: voxel work counts (`roiCount`, `bgCount`,
    `roiCount_lt_card_of_exists_bg`), retrieval break-even threshold
    (`selectiveTotalCost_lt_fullTotalCost_iff`, `exists_retrieval_breakeven`), and asymptotic
    cost-ratio convergence to `|ROI| / |ι|` (`tendsto_costRatio_roiFraction`).
  - Information-theoretic and one-time semantic security via `Cslib` and `CslibFrontier`:
    ROI-restricted perfect secrecy (`selectiveROIEncScheme_perfectlySecret`), Shannon key-space
    lower bound (`roi_perfectlySecret_keySpace_ge`), exact background-leakage characterization for
    full-image selective encryption (`selectiveFullEncScheme_ciphertextDist_eq_iff`,
    `selectiveFullEncScheme_perfectlySecret_iff`), cipher correctness (`selectiveCipher_correct`),
    and zero one-time semantic-security advantage against adversaries choosing background-agreeing
    image pairs (`advantage_oneTimeExperiment_selectiveCipher`).
  - Concrete non-degenerate 3D `BitVec 8` intended-domain witness
    (`end_to_end_3d_medical_volume_witness`).

## Upstream Libraries Reused

- **`Mathlib`**: `BitVec`, `EReal`, `Real.logb`, `Real.sqrt`, `Matrix.det`, `HasFDerivAt`,
  `Homeomorph`, `Function.fixedPoints`, `Function.minimalPeriod`, `Finset.sum_mul_sq_le_sq_mul_sq`,
  `Filter.Tendsto`.
- **`Cslib`**: `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme`, `EncScheme.ofPure`,
  `EncScheme.PerfectlySecret`, `EncScheme.CiphertextIndist`,
  `EncScheme.perfectlySecret_iff_ciphertextIndist`, `EncScheme.perfectlySecret_keySpace_ge`,
  `Cslib.Probability.PMF.uniformOfFintype`.
- **`CslibFrontier`**:
  `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme.ciphertextIndist_ofPure_uniformOfFintype_of_existsUnique`,
  `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme.ciphertextDist_ofPure_uniformOfFintype_apply`,
  `Cslib.Crypto.Cipher`, `Cipher.ofPure`, `Cipher.ofPure_correct`, `Cipher.oneTimeExperiment`,
  `Cipher.ciphertextDist_eq_encScheme`,
  `Cipher.advantage_oneTimeExperiment_eq_zero_of_ciphertextDist_eq`, `ProbComp.uniform`,
  `ProbComp.eval_uniform`.

## Formalization Notes

During formalization of `arXiv:2403.04781`, several statement discrepancies and notation
clarifications were identified and documented with compiling witness theorems under standard Lean
axioms:

1. **Intensity normalization formula vs. `[0, 1]` range remark (Section 3.2 vs. Section 4)**:
   Section 3.2 defines intensity normalization via z-score standardization
   `v'_i = (v_i - v_m) / v_sd`, whereas Section 4 informally remarks that intensity normalization
   converts pixel intensities to `[0, 1]`. Because z-score normalization has zero mean and unit
   variance on any non-constant volume, it necessarily attains a strictly negative value at some
   voxel (`Papers.arxiv_2403_04781.zScoreNormalize_exists_neg`) and therefore cannot map a
   non-constant volume into `[0, 1]`.
2. **PSNR display equation (Section 3.4 vs. Table 3 and Section 6)**:
   The Section 3.4 display equation prints `PSNR = 10 * (255^2 / MSE)`, omitting `\log_{10}`.
   We formalize standard decibel PSNR `10 * log₁₀(255^2 / MSE)` in `EReal` (`psnr8Bit`, taking
   `⊤` when `MSE = 0`, matching Section 6). The witness theorem
   `Papers.arxiv_2403_04781.psnrLiteral_ne_psnr8Bit` exhibits a concrete image pair where the
   literal display formula evaluates to `10` while standard `psnr8Bit` is `0` dB, and
   `Papers.arxiv_2403_04781.psnrLiteral_table3_gt_321` shows that at Table 3's reported
   `RMSE = 44.998`, the literal formula exceeds `321` rather than Table 3's `17.332`.
3. **SSIM denominator expression (Section 3.4 vs. Section 6)**:
   The Section 3.4 SSIM display equation prints `(a_A^2 + a_B^2 + C_2)` in the second denominator
   factor rather than `(V_A + V_B + C_2)` (where `V_A, V_B` are the variances defined in Section
   3.4). As proved in `Papers.arxiv_2403_04781.ssimLiteral_self_ne_one` and
   `Papers.arxiv_2403_04781.ssimLiteral_zero_ne_uqiLiteral`, the literal display expression fails
   both the self-similarity identity `SSIM(A, A) = 1` (Section 6) and the `C₁ = C₂ = 0`
   specialization to UQI (Section 3.4). Using the canonical Wang–Bovik (2004) denominator
   `V_A + V_B + C_2` (`ssim`), we prove `abs_ssim_le_one`, `neg_one_lt_ssim`, `uqi_eq_ssim_zero`,
   and the exact characterization `ssim_eq_one_iff` (`SSIM(A, B) = 1 ↔ A = B`).
4. **UQI denominator variance squaring (Section 3.4 vs. Section 6)**:
   Section 3.4 defines `V_A, V_B` as variances (and `V_{AB}` as covariance), while the UQI display
   equation in Section 3.4 writes `(V_A^2 + V_B^2)` in the denominator rather than `(V_A + V_B)`
   (matching Wang–Bovik 2002 where `σ_A^2 + σ_B^2` sums variances, not squared variances). With
   `V_A, V_B` as variances, the literal formula fails `UQI(A, A) = 1` whenever `V_A ≠ 1`
   (`Papers.arxiv_2403_04781.uqiLiteral_self_ne_one`, yielding `1 / 4` on a concrete image of
   variance `4`). The canonical Wang–Bovik definition (`uqi`) satisfies `uqi_eq_ssim_zero`,
   `abs_uqi_le_one`, and `uqi_self`.
5. **Chaotic transformation-matrix regeneration in pseudocode (Section 4 vs. Sections 4.2–4.3)**:
   The Section 4 pseudocode passes `inputVol` during encryption and `encVol` during decryption to
   `generateChaoticMap`, while Sections 4.2–4.3 specify that the transformation matrix is
   regenerated from the chaotic function and user key (using the volume only for its array
   dimensions). `Papers.arxiv_2403_04781.stateful_selectiveRoundtrip_iff` proves that lossless
   recovery holds if and only if the regenerated matrix agrees on the ROI, and
   `Papers.arxiv_2403_04781.stateful_gen_breaks_losslessness` exhibits a concrete failure if the
   generator depends on ROI voxel intensities.
6. **Table 4 values vs. prose (Section 6)**:
   Table 4 (*Metrics between original and decrypted image*, Section 6) repeats the four
   encrypted-image values from Table 3 (`44.998`, `17.332`, `0.891`, `0.746`), while the
   immediately following sentence (Section 6) reports the lossless ideal values (`RMSE = 0.000`,
   `PSNR = ∞`, `UQI = 1.000`, `SSIM = 1.000`). The formalization verifies all four ideal lossless
   values (`rmse_original_decrypted`, `psnr_original_decrypted`, `uqi_original_decrypted`,
   `ssim_original_decrypted`).
7. **Terminology and convention notes (Sections 3.2–3.3)**:
   Section 3.3 refers to the Hénon recurrence as a pair of "differential equations"; it is
   formalized as the discrete-time iterated map `henonMap`. Section 3.2 writes
   `s' = (s / sp) * sp_med`, which is formalized literally as `spatialNormalizedSize` (satisfying
   `s' * sp = s * sp_med` and fixed-point/invertibility laws).
