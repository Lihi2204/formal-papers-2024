# QMedShield (`arXiv:2405.09191`) — Lean 4 Formalization

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical primitives, chaotic dynamical systems,
quantum gate operations, encryption/decryption algorithm, cryptanalytic structure, and
statistical security metrics of:

> Arun Amaithi Rajan and Vetriselvi V, *QMedShield: A Novel Quantum Chaos-based Image Encryption
> Scheme for Secure Medical Image Storage in the Cloud*, `arXiv:2405.09191`
> (DOI: `10.1080/09500340.2024.2436521`).

All definitions and theorems live inside `namespace Papers.arxiv_2405_09191` and are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
Every mathematical definition, equation (Equations 1–26), coding table (Tables 2–3),
algorithm step (Steps 1–11), and analytical property from `main.tex` of `arXiv:2405.09191`
is formalized; empirical software timings, GPU experiments, and medical-dataset visual plots
in Section 5 are outside the scope of formal proof.

## Source & Attribution

- **Title**: *QMedShield: A Novel Quantum Chaos-based Image Encryption Scheme for Secure Medical Image Storage in the Cloud*
- **Author(s)**: Arun Amaithi Rajan, Vetriselvi V
- **Copyright**: Copyright © 2024 Arun Amaithi Rajan, Vetriselvi V (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.09191 (`arXiv:2405.09191v1`); DOI: https://doi.org/10.1080/09500340.2024.2436521
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Source Coverage (`main.tex`) | Key Formalized Contents |
| :--- | :--- | :--- |
| `Papers.arxiv_2405_09191.BitPlaneDNA` | §3.1 (`L137–146`), §3.4 Tables 2–3 (`L287–321`), §4 Steps 1, 4, 7, 9–11 | Bit-plane bijection & scrambling, 4-plane DNA decomposition, Table 2 Watson–Crick rules, Table 3 Klein-4 XOR group, $\mathbb{F}_2$-affinity of 2-bit bijections |
| `Papers.arxiv_2405_09191.ChaoticMaps` | §3.2 Eqs. 1–6 (`L148–227`), §4 Step 3 Eqs. 9–11 (`L341–351`) | Hénon bijection/Jacobian/fixed points, hybrid logistic-sine derivative/instability, 3D quantum logistic real invariance & $\gamma \to \infty$ limit, byte extraction |
| `Papers.arxiv_2405_09191.QuantumGates` | §3.3 Eqs. 7–8 (`L229–285`), §4 Steps 5–6 (`L353–354`) | Hadamard & CNOT unitarity/involutivity/measurement, Bloch-sphere $SO(3)$ action via `Cslib.Quantum.pauliX`/`pauliZ`, Bell-state entanglement & phase-erasure theorem |
| `Papers.arxiv_2405_09191.QMedShield` | §4 Steps 1–11 & Eq. 12 (`L323–372`), §5.11 Eq. 26 (`L824–848`) | Full QMedShield cipher, chaotic key derivation, lossless decryption, `Cslib` `EncScheme` ideal-key perfect secrecy, pixelwise $\mathbb{F}_2$-affinity & 9-query CPA recovery |
| `Papers.arxiv_2405_09191.SecurityMetrics` | §5.2, §5.5–5.9 Eqs. 13–25 & Tables 4–8 (`L468–791`) | Key-space arithmetic, chi-square uniformity bridge, sample correlation Cauchy–Schwarz, NPCR/UACI bounds, Shannon entropy `[0, 8]`, `MAE ≤ RMSE` & PSNR monotonicity |
| `Papers.arxiv_2405_09191` | Root export module | Re-exports all five modules above |

## Upstream Carriers Reused

- **`Mathlib`**: `BitVec`, `Equiv.Perm`, `Matrix`, `hammingDist` (`Mathlib.InformationTheory.Hamming`), `HasDerivAt`, `HasFDerivAt`, `Filter.Tendsto`, `Real.logb`, `Finset.sum_mul_sq_le_sq_mul_sq`.
- **`Cslib`**: `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme`, `EncScheme.ofPure`, `EncScheme.PerfectlySecret`, and `EncScheme.perfectlySecret_iff_ciphertextIndist`.
- **`CslibFrontier`**:
  - `Cslib.BitString.equivBitVec` (`CslibFrontier.Foundations.Data.BitString.BitVec`)
  - `Cslib.Quantum.Gate.hadamard`, `hadamardMatrix`, `cnot`, `cnotMatrix`, `pauliX`, `pauliZ`, `Qubits`, `Circuit`, `PlacedGate`, `ket`, `measure`, `measureProb`, `bell` (`CslibFrontier.Computability.Circuit.Quantum.{Basic,GateMatrix}`, `CslibFrontier.Foundations.Quantum.{Measurement,Bell,Pauli}`)
  - `Cslib.Probability.PMF.chiSquare` and `dist_le_sqrt_chiSquare_div_two` (`CslibFrontier.Probability.ChiSquare`)
  - `Cslib.Probability.PMF.entropy`, `entropy_nonneg`, `entropy_le_log_card`, `entropy_uniform`, `entropy_pure`, and `entropy_map_of_injective` (`CslibFrontier.Probability.Entropy`)

## Source-to-Lean Correspondence

| Source Item (`main.tex`) | Lean Declaration(s) in `Papers.arxiv_2405_09191` |
| :--- | :--- |
| §3.1 Bit-plane scrambling (`L137–146`, Steps 1 & 4) | `bitPlanesEquiv`, `scramblePixel`, `scrambleBitPlanes`, `scrambleBitPlanes_bijective`, `scramblePixel_xor`, `scramblePixel_hammingDist_zero` |
| §3.2.1 Hénon map Eqs. 1–2 (`L155–162`) | `henonStep`, `henonEquiv`, `hasFDerivAt_henonStep`, `det_henonJacobian`, `abs_det_henonJacobian_default`, `henonStep_exists_two_fixedPoints` |
| §3.2.2 Hybrid logistic-sine Eq. 3 (`L176–180`) | `hybridLogisticSine`, `hasDerivAt_hybridLogisticSine`, `hybridLogisticSine_zero_repelling`, `hybridLogisticSine_one_gt_one` |
| §3.2.3 3D quantum logistic Eqs. 4–6 (`L193–203`) | `quantumLogisticStep`, `quantumLogisticStep_real_invariant`, `quantumLogisticRealStep_fst_of_y_zero`, `tendsto_quantumLogisticStep_snd_atTop`, `tendsto_quantumLogisticStep_thd_atTop` |
| §3.3.1 Hadamard gate Eq. 7 (`L256–265`) | `hadamardMatrix_eq7_properties`, `hadamardCircuit`, `hadamardCircuit_measure_prob_half`, `hadamardCircuit_involutive`, `hadamard_bloch_conj`, `hadamard_not_rotX_action` |
| §3.3.2 CNOT gate Eq. 8 (`L269–278`) | `cnotMatrix_eq8_properties`, `cnotCircuit`, `cnotCircuit_run_ket`, `cnotCircuit_measure_deterministic` |
| §3.4 DNA Table 2 & Table 3 (`L290–321`) | `DNABase`, `table2RuleEquiv`, `table2Encode_complement`, `table2_rule_iii_eq_vii`, `isWatsonCrickRule_iff_exists_canonical`, `dnaXor_comm`, `dnaXor_assoc`, `dnaXor_self`, `table2Encode_zero_xor`, `bitVec2_equiv_affine`, `dnaConfuseQuad_xor_diff` |
| §4 Step 3 Diffusion keys Eqs. 9–11 (`L343–351`) | `diffusionByte`, `diffusionByte_toNat_int`, `diffusionByte_add_mul_256` |
| §4 Steps 5–6 Entanglement & measurement (`L353–354`) | `bellCircuit`, `bellCircuit_run_zero_eq_bell`, `bellCircuit_run_entangled`, `bellCircuit_unitary_inv`, `bellCircuit_measure_indep_fst` |
| §4 Steps 1–11 & Eq. 12 QMedShield (`L335–365`) | `QMedShieldKey`, `deriveQMedShieldKey`, `qmedEncrypt`, `qmedDecrypt`, `qmedDecrypt_qmedEncrypt`, `qmedEncrypt_bijective`, `qmedEncScheme`, `qmedEncScheme_perfectlySecret_of_uniform_diffusion`, `nonvacuity_qmedShield_roundtrip` |
| §5.2 Key space (`L468–471`) | `keySpace_literal_mul_ne`, `keySpace_power_eq_and_gt`, `keySpace_decimal_precision_gt` |
| §5.5 Chi-square Eq. 13 (`L581–583`) | `chiSquareStat`, `imageChiSquare`, `imageChiSquare_eq_card_mul_pmfChiSquare`, `imageChiSquare_eq_zero_iff_uniform`, `imageChiSquare_dist_bound` |
| §5.6 Correlation Eqs. 14–17 (`L607–616`) | `sampleMean`, `sampleVar`, `sampleCov`, `pearsonCorr`, `sampleCov_sq_le`, `abs_pearsonCorr_le_one`, `pearsonCorr_self`, `pearsonCorr_affine_left`, `literalEq17Corr_counterexample` |
| §5.7 Differential NPCR/UACI Eqs. 18–20 (`L685–720`) | `npcr`, `npcr_bounds`, `npcr_eq_zero_iff`, `npcr_eq_hundred_iff`, `literalEq19NPCR_add_npcr`, `uaci`, `uaci_bounds`, `uaci_eq_zero_iff`, `literalEq20UACI_counterexamples` |
| §5.8 Entropy Eq. 21 (`L726–730`) | `imageEntropy`, `imageEntropy_nonneg`, `imageEntropy_le_eight`, `imageEntropy_eq_eight_of_uniform`, `imageEntropy_const`, `imageEntropy_comp_injective`, `literalEq21_uniform_base2_lt_table7`, `naturalLog_256_lt_six` |
| §5.9 Error metrics Eqs. 22–25 & Table 8 (`L756–791`) | `mae`, `mse`, `rmse`, `psnr`, `mae_bounds`, `mse_bounds`, `rmse_bounds`, `uaci_eq_mae_scaled`, `mae_le_rmse`, `not_exists_images_mae_gt_rmse`, `table8_bmri1_impossible`, `psnr_antitone_mse`, `psnr_at_max_mse` |
| §5.11 Chosen-plaintext Eq. 26 (`L828–847`) | `qmedLinearPart`, `qmedEncrypt_xor_affine`, `qmedEncrypt_satisfies_eq26_of_id`, `qmedEncrypt_breaks_eq26_of_ne_id`, `qmedEncrypt_chosen_plaintext_recovery` |

## Formalization Notes

During formalization of `main.tex` of `arXiv:2405.09191`, we
recorded the following statement discrepancies and clarifications, each accompanied by a
compiling theorem proved under standard Lean axioms:

1. **Hadamard Bloch-sphere axis and angle (`main.tex:256`)**: The prose describes the Hadamard
   gate $\mathcal{H}$ as *"a rotation of the qubit's state vector by 90 degrees around the x-axis
   of the Bloch sphere."* Using the Pauli-Bloch operator representation built on
   `Cslib.Quantum.pauliX` and `Cslib.Quantum.pauliZ`, we prove in
   `Papers.arxiv_2405_09191.hadamard_bloch_conj` that its exact $SO(3)$ action is the
   $180^\circ$ half-turn `hadamardBlochMatrix` fixing `(1, 0, 1)` and swapping the $x$- and
   $z$-axes, and in `Papers.arxiv_2405_09191.hadamard_not_rotX_action` that it does not agree
   with `rotX θ` on `(1, 0, 0)` for any angle `θ`.
2. **Table 2 duplicate DNA rule (`main.tex:295–300`)**: Columns `iii` and `vii` of Table 2 both
   encode `(00 ↦ T, 01 ↦ G, 10 ↦ C, 11 ↦ A)` (`Papers.arxiv_2405_09191.table2_rule_iii_eq_vii`),
   omitting the 8th Watson–Crick rule `(00 ↦ T, 01 ↦ C, 10 ↦ G, 11 ↦ A)`. Both verbatim
   `table2Encode` and the repaired 8-rule family `canonicalDNAEncode` are formalized;
   `Papers.arxiv_2405_09191.isWatsonCrickRule_iff_exists_canonical` shows that
   `canonicalDNAEncode` exhausts all 8 Watson–Crick complementary bijections.
3. **Steps 5–6 measurement collapse vs. lossless decryption (`main.tex:353–354`, Eq. 12 `L364`)**:
   In `Papers.arxiv_2405_09191.bellCircuit_measure_indep_fst`, we prove that projective Z-basis
   measurement of `H` followed by `CNOT` produces the same distribution regardless of the control
   qubit's computational basis value (erasing the relative phase `(-1)^a`). Lossless decryption
   in Equation (12) therefore holds when Step 5 acts as unitary `bellCircuit` reversed by
   `bellCircuitInv` prior to measurement (`bellCircuit_unitary_inv`) or as classical CNOT/XOR
   diffusion `SI ⊕ K_S` (`qmedDecrypt_qmedEncrypt`). (Also note a minor cross-reference slip in
   Step 8 at `main.tex:356`, which cites Equation 5 for the hybrid logistic-sine map defined in
   Equation 3.)
4. **Key-space arithmetic notation (`main.tex:470`)**: The text writes `$2^{52} * 11 = 2^{572} > 2^{128}$`.
   `Papers.arxiv_2405_09191.keySpace_literal_mul_ne` confirms `2^52 * 11 ≠ 2^572` and
   `2^52 * 11 < 2^128`; the intended Cartesian-product cardinality of 11 independent 52-bit keys
   is `(2^52)^11 = 2^572 > 2^128` (`Papers.arxiv_2405_09191.keySpace_power_eq_and_gt`).
5. **Correlation denominator in Equation (17) (`main.tex:616`)**: Equation (17) prints
   `ρ_{xy} = Cov(x, y) / (D(x) D(y))`, omitting square roots on the variances.
   `Papers.arxiv_2405_09191.literalEq17Corr_counterexample` shows that for `x = ![0, 1]` this
   yields `ρ_{xx} = 4 > 1`, whereas the repaired Pearson correlation `pearsonCorr` satisfies
   `|ρ_{xy}| ≤ 1` (`abs_pearsonCorr_le_one`) and `ρ_{xx} = 1` (`pearsonCorr_self`).
6. **NPCR indicator in Equation (19) and UACI sign in Equation (20) (`main.tex:689–694, 719`)**:
   Equation (19) defines `DF(p, q) = 1` when `Med(p, q) = CMed(p, q)` and `0` otherwise, which
   gives `100 - npcr` (`Papers.arxiv_2405_09191.literalEq19NPCR_add_npcr`). Equation (20) omits
   absolute-value bars around `Med(p, q) - CMed(p, q)`, allowing negative values and cancellation
   to `0` on maximally different images (`Papers.arxiv_2405_09191.literalEq20UACI_counterexamples`).
   Standard repaired `npcr` and `uaci` are formalized alongside their exact `[0, 100]` bounds.
7. **Entropy summation index and logarithm base in Equation (21) (`main.tex:726–730`)**:
   Equation (21) prints `-∑_{k=1}^{255} P_k log(P_k)` while stating `Ey ∈ [0, 8]` and reporting
   values `7.9969–7.9971` in Table 7. `Papers.arxiv_2405_09191.literalEq21_uniform_base2_lt_table7`
   shows that omitting `k = 0` yields `255/32 = 7.96875 < 7.9969` even for a uniform 8-bit
   distribution, and `Papers.arxiv_2405_09191.naturalLog_256_lt_six` confirms base-2 `log₂`
   is required for the `[0, 8]` range.
8. **Table 8 `MAE > RMSE` values (`main.tex:783–788`)**: By Cauchy–Schwarz
   (`Papers.arxiv_2405_09191.mae_le_rmse`), `MAE(img₁, img₂) ≤ RMSE(img₁, img₂)` holds for
   every pair of grayscale images. Consequently,
   `Papers.arxiv_2405_09191.not_exists_images_mae_gt_rmse` (instantiated for `BMRI₁` in
   `table8_bmri1_impossible`) shows that Table 8's reported entries with `MAE ∈ [127.24, 127.98]`
   and `RMSE ∈ [103.13, 107.14]` cannot simultaneously arise from Equations (22)–(24) on any
   finite pixel grid.
9. **Chosen-plaintext affine structure (`main.tex:824–848`, Equation 26)**: While a nontrivial
   bit-plane permutation breaks the literal XOR-preservation identity of Equation (26)
   (`qmedEncrypt_breaks_eq26_of_ne_id`), every bijection of `BitVec 2` is $\mathbb{F}_2$-affine
   (`bitVec2_equiv_affine`), making the entire fixed-key QMedShield cipher pixelwise
   $\mathbb{F}_2$-affine (`qmedEncrypt_xor_affine`). Consequently,
   `Papers.arxiv_2405_09191.qmedEncrypt_chosen_plaintext_recovery` proves that querying 9
   chosen plaintexts (`0` and the 8 single-bit basis images) completely recovers `qmedEncrypt K`
   on all plaintext images without recovering `K`.
