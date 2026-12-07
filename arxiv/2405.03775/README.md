# Secure Inference for Vertically Partitioned Data Using Multiparty Homomorphic Encryption (`arXiv:2405.03775`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Shuangyi Chen, Yue Ju, Zhongwen Zhu, and Ashish Khisti, *Secure Inference for Vertically Partitioned Data Using Multiparty Homomorphic Encryption* (`arXiv:2405.03775`).

All formalized definitions, algebraic identities, protocol correctness theorems, concrete Ring-LWE hybrid reductions, asymptotic uniform strict-PPT computational indistinguishability proofs, and non-degenerate joint-hypothesis witnesses are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *Secure Inference for Vertically Partitioned Data Using Multiparty Homomorphic Encryption*
- **Author(s)**: Shuangyi Chen, Yue Ju, Zhongwen Zhu, Ashish Khisti
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2405.03775 (`arXiv:2405.03775v2`)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2405_03775` across the six modules below:

| Module | Summary |
| :--- | :--- |
| `Papers/arxiv_2405_03775/Defs.lean` | Leveled ciphertext modulus $Q_L = \prod_{i=0}^L q_i$, canonical negacyclic polynomial ring $R_{Q_L} = \mathbb{Z}_{Q_L}[X]/(X^n + 1)$ (`Cslib.Negacyclic (ZMod q) n`), RLWE-based MPHE operations (`KeyGen`, `DKeyGen`, `Enc`, `Eval`, `PubKeySwitch`, `Agg-Dec`, `Reconstruct`, `Dec`), and rank-1 bridges to `Cslib.Crypto` Module-LWE encryption. |
| `Papers/arxiv_2405_03775/SetupAndEval.lean` | Proposition 4.1, `(N - 1)`-collusion additive secrecy of `csk`, homomorphic evaluation correctness (`Add`, finite sums, plaintext/ciphertext `Mul`, `Rot` via Galois automorphisms $X \mapsto X^g$, affine layers), secure aggregation, collective public-key switching (`PubKeySwitch` + `Agg-Dec`), and eavesdropper plaintext recovery on unswitched partial decryptions. |
| `Papers/arxiv_2405_03775/VPack.lean` | Vertical column partitions (`VerticalPartition` and contiguous boundary construction `ofBoundaries`), client-local zero-padding (`zeroPadSlice`), additive `V-Pack` concatenation for general, fully-connected (`fcPackHom`), and convolutional (`convPackHom`) layers, encrypted concatenation with client-identity permutation invariance, and end-to-end affine/quadratic vertical inference. |
| `Papers/arxiv_2405_03775/Privacy.lean` | Concrete finite-instance hybrid reduction for Theorem 4.1 under at most `N - 1` colluding clients (`mphe_collusion_advantage_le` and `1/2`-chance form `mphe_collusion_guessingAdvantage_le`), plus full multi-client `MPHE.PubKeySwitch` client-to-coordinator wire confidentiality (`PubKeySwitchWireView`, `pubKeySwitch_eavesdropper_advantage_le`, `pubKeySwitchAgg_eavesdropper_advantage_le`). |
| `Papers/arxiv_2405_03775/AsymptoticPrivacy.lean` | Asymptotic uniform strict-PPT computational indistinguishability (`mphe_collusion_indistinguishable_of_decisionRingLWE`) and negligible hidden-bit guessing advantage (`mphe_collusion_guessingAdvantage_negligible`) for Theorem 4.1 under `Cslib.Crypto.DecisionModuleLWEWith` at rank `d = 1`, via explicit polynomial-time word reductions (`keyHopWordProg`, `ctHopWordProg`). |
| `Papers/arxiv_2405_03775/Witnesses.lean` | Unconditional, non-degenerate joint-hypothesis witnesses instantiating Figure 3 (`N = 3, F_H = 2, F_W = 5, c = ![0, 2, 4], Q = 97 \cdot 101 = 9797`), concrete collusion and `PubKeySwitch` wire-transcript privacy bounds with centered-binomial laws, and a growing-dimension asymptotic PPT family (`N = 3, n(\kappa) = \kappa + 2, q = 3329`). |

## Correspondence with Source Paper (`main.tex`)

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2405_03775` |
| :--- | :--- |
| §II-A (`main.tex:172-190`): Ciphertext ring $R_{Q_L} = \mathbb{Z}_{Q_L}[X]/(X^{\mathscr{N}}+1)$ and MPHE operations | `ciphertextModulus`, `CiphertextRing`, `ciphertextRingEquivPowTwo`, `PublicKey`, `Ciphertext`, `keyGenShare`, `dKeyGen`, `collectiveSecretKey`, `encrypt`, `decPhase`, `decryptBits`, `evalAdd`, `evalPlainMul`, `evalMul`, `evalMulDecomposed`, `galoisAut`, `evalRot`, `pubKeySwitchShare`, `pubKeySwitchAgg`, `aggDecPhase`, `aggDecBits`, `reconstructShare`, `distributedDecPhase`, `distributedDecBits` |
| §II-A (`main.tex:190`): Homomorphism | `decPhase_evalAdd`, `decPhase_evalSum`, `decPhase_evalPlainMul`, `decPhase_evalMul`, `decPhase_evalMulDecomposed`, `decPhase_evalRot`, `decPhase_evalRot_galoisAut`, `decPhase_evalLinearComb` |
| §II-B (`main.tex:192-199`): Secure Aggregation Using MPHE | `decPhase_secureAggregation`, `distributedDecPhase_reconstruct`, `secureAggregation_endToEnd` |
| §IV-A, **Proposition 4.1** (`main.tex:318-320`): Setup output `cpk` corresponds to `csk = ∑ sk_i` | `prop1_dKeyGen_eq_rlwePublicKey`, `decPhase_encrypt_dKeyGen`, `decryptBits_encrypt_dKeyGen_of_bounds` |
| §IV-A (`main.tex:321`): Collective secret key `csk` remains secret from any `< N` clients | `collectiveSecretKey_accessStructure_privacy`, `collectiveSecretKey_indep_of_coalition` |
| §IV-B (`main.tex:347-413`): `V-Pack`, zero-padding, encrypted concatenation, and client-identity permutation invariance | `VerticalPartition`, `VerticalPartition.ofBoundaries`, `VerticalPartition.ofBoundaries_owner_eq_iff`, `zeroPadSlice`, `sum_zeroPadSlice`, `zeroPadSlice_congr_on_client`, `sum_vPack`, `fcPackHom`, `sum_fcPack`, `convPackHom`, `sum_convPack`, `decPhase_encryptedConcatenation`, `encryptedConcatenation_perm_invariant` |
| §IV-B (`main.tex:414-418`): End-to-end encrypted inference and target-key distributed decryption (`PubKeySwitch` + `Agg-Dec`) | `pubKeySwitchAgg_eq_encrypt`, `aggDecPhase_pubKeySwitch`, `aggDecBits_pubKeySwitch_of_bounds`, `endToEnd_vertical_inference_affine`, `endToEnd_vertical_inference_quadratic` |
| §IV-C, **Theorem 4.1** (`main.tex:451-453`): Passive `(N - 1)`-collusion indistinguishability of `MPHE.Enc(cpk, m₁)` and `MPHE.Enc(cpk, m₂)` | `mphe_collusion_advantage_le`, `mphe_collusion_guessingAdvantage_le`, `mphe_collusion_indistinguishable_of_decisionRingLWE`, `mphe_collusion_guessingAdvantage_negligible` |
| §IV-C (`main.tex:418, 458-465`): Target-key switching multi-client wire confidentiality vs. eavesdropper plaintext recovery on unswitched `Reconstruct`/`Dec` | `PubKeySwitchWireView`, `pubKeySwitchWireView`, `pubKeySwitch_eavesdropper_advantage_le`, `pubKeySwitchAgg_eavesdropper_advantage_le`, `reconstruct_eavesdropper_recovers` |
| Joint non-vacuity witnesses (incl. Figure 3, `main.tex:410`) | `witness_figure3_vertical_protocol`, `witness_concrete_privacy_theorem`, `witness_pubKeySwitch_eavesdropper`, `witness_asymptotic_theorem_4_1` |

## Upstream Carriers Reused

- **Negacyclic polynomial rings & RLWE / Module-LWE**: `Cslib.Negacyclic`, `Cslib.Crypto.negacyclicEquiv`, `Cslib.Crypto.ModuleLWEPublicKey`, `Cslib.Crypto.ModuleLWECiphertext`, `Cslib.Crypto.encodePolyMsg`, `Cslib.Crypto.decodePolyMsg`, `Cslib.Crypto.ModuleLWE.sampleLaw`, `Cslib.Crypto.ModuleLWE.realEnsemble`, `Cslib.Crypto.ModuleLWE.uniformEnsemble`, `Cslib.Crypto.DecisionModuleLWEWith` (`CslibFrontier.Crypto.Computational.SIS.*`, `CslibFrontier.Crypto.Computational.LWE.Module.*`).
- **Native polynomial-time & strict-PPT cryptographic infrastructure**: `Cslib.Crypto.polyResidues`, `Cslib.Crypto.addResidues`, `Cslib.Crypto.subResidues`, `Cslib.negacyclicMulResidues`, `Cslib.Crypto.ModuleLWE.sampleDecoder`, `Cslib.Probability.IsPPTOn`, `Cslib.Probability.IsPPT`, `Cslib.Crypto.ComputationallyIndistinguishable`, `Cslib.Crypto.Negligible`, `Cslib.Crypto.Game.advantage_eq_two_mul_guessingAdvantage_uniform_bool_beq`, `Cslib.Crypto.MLKEM.samplePolyCBD`, `Cslib.Crypto.MLKEM.cbdResidues` (`CslibFrontier`).
- **Threshold secret sharing**: `Cslib.Crypto.Protocols.SecretSharing.additiveUniformAccessScheme` and `additiveUniform_viewDist_eq` (`CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Additive`).

## Formalization Notes

- **Computational security formulation of Theorem 4.1 (`main.tex:451-453`)**: The source preprint states informally that under at most `N - 1` colluding clients, "no adversary has an advantage (better than `1/2` chance) in distinguishing between distributions `MPHE.Enc(cpk, m₁)` and `MPHE.Enc(cpk, m₂)`", relying on the RLWE hardness of the Mouchet et al. (2021) MPHE construction cited in Section II-A (`main.tex:173`). We formalize this faithfully at two complementary levels:
  1. Concrete finite-instance hybrid inequalities (`mphe_collusion_advantage_le` and `mphe_collusion_guessingAdvantage_le`) bounding both `Game.advantage` and `2 * Game.guessingAdvantage` (twice `|Pr[win] - 1/2|`) by four explicit `1 × 1` and `2 × 1` Decision Ring-LWE distinguishing advantages.
  2. Full asymptotic uniform strict-PPT computational indistinguishability (`mphe_collusion_indistinguishable_of_decisionRingLWE`) and negligible hidden-bit guessing advantage (`mphe_collusion_guessingAdvantage_negligible`) under `Cslib.Crypto.DecisionModuleLWEWith` at module rank `d = 1`, instantiated on a concrete growing-dimension centered-binomial family in `witness_asymptotic_theorem_4_1`.
- **Approximate CKKS decryption phases and exact bit decoding**: Section II-A (`main.tex:172-190`) uses the RLWE-based multiparty CKKS scheme for encrypted inference. All homomorphic evaluation identities (`SetupAndEval.lean` and `VPack.lean`) are proved algebraically on exact ring decryption phases `decPhase csk ct = c0 - c1 * csk` (tracking the explicit RLWE noise term), and paired with exact threshold bit-decoding theorems (`decryptBits_encrypt_dKeyGen_of_bounds`, `aggDecBits_pubKeySwitch_of_bounds`) under centered infinity-norm noise bounds via `Cslib.Crypto.decodePolyMsg_encodePolyMsg_add_noise_of_abs_le`.
- **Multi-client `MPHE.PubKeySwitch` wire confidentiality (`main.tex:418, 458-465`)**: Section IV-C contrasts target-key-switched distributed decryption (`MPHE.PubKeySwitch` + `MPHE.Agg-Dec`) against unswitched partial decryptions (`MPHE.Reconstruct` + `MPHE.Dec`). Alongside `reconstruct_eavesdropper_recovers` (showing plaintext leakage from unswitched shares), `Privacy.lean` models the full `N`-client client-to-coordinator wire transcript `PubKeySwitchWireView` consisting of `(tpk, {h_i}_{i=0}^{N-1})` and proves `pubKeySwitch_eavesdropper_advantage_le` (via one `1 × 1` target-key Ring-LWE hop and `N` per-client `2 × 1` Ring-LWE share hops), together with the aggregated-view corollary `pubKeySwitchAgg_eavesdropper_advantage_le` and a concrete `N = 3` centered-binomial witness `witness_pubKeySwitch_eavesdropper`.
- **Empirical evaluation scope**: Section V (`main.tex:467-512`) reports experimental Lattigo benchmarks on MNIST (execution time and communication cost) and contains no formal mathematical statements; accordingly it is outside the proof scope.
