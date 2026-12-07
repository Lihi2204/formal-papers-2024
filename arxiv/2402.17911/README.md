# Formalization of `arXiv:2402.17911v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hong-Ye Hu, Andi Gu, Swarnadeep Majumder, Hang Ren, Yipei Zhang,
Derek S. Wang, Yi-Zhuang You, Zlatko Minev, Susanne F. Yelin, and Alireza Seif,
*Demonstration of Robust and Efficient Quantum Property Learning with Shallow Shadows*
(`arXiv:2402.17911v2`; *Nature Communications* 16, 2943 (2025)).

## Source & Attribution

- **Title**: *Demonstration of Robust and Efficient Quantum Property Learning with Shallow Shadows*
- **Author(s)**: Hong-Ye Hu, Andi Gu, Swarnadeep Majumder, Hang Ren, Yipei Zhang, Derek S. Wang, Yi-Zhuang You, Zlatko Minev, Susanne F. Yelin, Alireza Seif
- **Copyright**: Copyright © 2025 Hong-Ye Hu, Andi Gu, Swarnadeep Majumder, Hang Ren, Yipei Zhang, Derek S. Wang, Yi-Zhuang You, Zlatko Minev, Susanne F. Yelin, Alireza Seif (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.17911 (`arXiv:2402.17911v2`); DOI: https://doi.org/10.1038/s41467-025-57349-w; Nature Communications 16, 2943 (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All declarations across the 24 submodules reside inside `namespace Papers.arxiv_2402_17911`
  with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Canonical quantum-information and matrix carriers from `Mathlib`, `TauCeti`, and `PaperLib`
  (`Matrix.IsDensityMatrix`, `QuantumInformation.IsQuantumChannel`,
  `QuantumInformation.krausConjLinearMap`, `Matrix.haarTensorTwirl`, `Matrix.IsUnitaryDesign`,
  `Matrix.cliffordFinset`, `Matrix.localCliffordFinset`, `Matrix.kroneckerComm`,
  `Matrix.piKronecker`, `TauCeti.pauli`, `ProbabilityTheory.gaussianReal`) are reused directly.

## Module Structure

| File | Scope & Key Declarations |
| --- | --- |
| `Papers/arxiv_2402_17911.lean` | Umbrella module re-exporting all 24 submodules for `arXiv:2402.17911v2`. |
| `Papers/arxiv_2402_17911/Clifford1Basis.lean` | 24-element single-qubit Clifford group (`Clifford1`), Pauli conjugation signs, and $N$-qubit string operators `cliffordStringOp`. |
| `Papers/arxiv_2402_17911/PauliChannel.lean` | `PauliOp`/`PauliString`, Pauli–Lindblad generator `pauliLindblad`, exact damping `exp_pauliLindblad_apply_pauliStringOp`, and `eq6_missing_factor_two_counterexample`. |
| `Papers/arxiv_2402_17911/LocallyScrambledShadows.lean` | `ClassicalShadowEnsemble`, `shadowChannel_eq_pauli_sum`, unbiasedness (`observable_estimator_unbiased`, `twoCopyUStatistic_expectation`), Bayesian MAP objective `calibration_posterior_pos_and_map_iff`, `pauliEstimatorSecondMoment_le`, and `noisy_shadowNormSq_gt_inv_pauliWeight_counterexample`. |
| `Papers/arxiv_2402_17911/TransferMatrix.lean` | 2-replica Haar twirl (`haarTensorTwirl_two_eq`), column-substochastic two-qubit `{II,IS,SI,SS}` transfer matrix `twoQubitISTransfer`, `PauliMPS`, `singleQubitTwirlTransfer`, and `cnotTransfer`. |
| `Papers/arxiv_2402_17911/OptimalDepth.lean` | Particle-hole transfer `particleHoleTransfer`, Catalan relaxation `bulkParticleDensity_le`, `PauliWalkEnsemble`, light-cone bounds (`shadowNormLog3_inv_noisyPauliWeightPre_le`), `postLayer_lightCone_sum_counterexample`, and `contiguousPauliWalk_satisfies`. |
| `Papers/arxiv_2402_17911/BrickworkWalkWitness.lean` | Concrete 4-qubit depth-2 brickwork witness `fourQubitBrickworkWalk_satisfies` with $v_B \le 1/2$ and exact $v_B = 227/1296$. |
| `Papers/arxiv_2402_17911/OptimalDepthPhenom.lean` | Log-normal Gaussian MGF bound (`phenomPauliWeight_ge`, `phenomPauliWeight_ge_literal_eq44`), `eq42d_intermediate_counterexample`, global minimizer existence, critical-point optimality, and weak-noise Taylor scaling `optimalDepthLeading_taylor`. |
| `Papers/arxiv_2402_17911/ShallowCircuit.lean` | Discrete `Clifford1` two-replica twirl (`clifford1_twoReplica_pauli_twirl`), noisy shallow ensemble `shallowTwirledNoisyEnsemble`, and local Clifford scrambling invariance. |
| `Papers/arxiv_2402_17911/ShallowWalkBridge.lean` | Exact equivalence between `shallowTwirledNoisyEnsemble` Pauli weights and `shallowCircuitWalkEnsemble` trajectories (`shallowTwirled_noisyPauliWeightPost_eq_walk`, `shadowNormLog3_inv_shallowTwirled_le`). |
| `Papers/arxiv_2402_17911/BrickworkCNOT.lean` | Arbitrary-$N$ even/odd brickwork CNOT layers (`evenBrickworkCNOT`, `oddBrickworkCNOT`) and `IsPauliPermGate` proofs. |
| `Papers/arxiv_2402_17911/BrickworkLayers.lean` | Single-site and two-site transfer actions on `PauliMPS` starting from `PauliMPS.allIZ`. |
| `Papers/arxiv_2402_17911/BrickworkMPS.lean` | Algorithm 1 brickwork noisy Pauli-weight `PauliMPS` (`brickworkNoisyPauliMPS`), `≤ 16 ^ d` bond-dimension bound (`brickworkNoisyPauliMPS_bondDim_le`), and exact evaluation (`brickworkNoisyPauliMPS_eval`). |
| `Papers/arxiv_2402_17911/BrickworkLightCone.lean` | Exact light-cone spreading for arbitrary-$N$ brickwork CNOT circuits (`brickwork_lightCone_bound`, `shadowNormLog3_inv_brickwork_le`, `noisyPauliWeightPost_brickwork_ge_mul_noiseless`) and 6-qubit witness. |
| `Papers/arxiv_2402_17911/ClusterAndECR.lean` | Echoed Cross-Resonance equivalence to CNOT (`ecrMat_locally_clifford_equiv_cnotMat`), 1D cluster state (`clusterState`), variational lower bound, contiguous purity (`clusterState_contiguous_purity`), and 18-qubit experimental corollary. |
| `Papers/arxiv_2402_17911/NoiseTwirling.lean` | $N$-qubit Pauli twirl (`pauliTwirl`), equivalence to stochastic Pauli channels (`pauliTwirl_eq_stochasticPauliChannel`), and quantum-channel preservation. |
| `Papers/arxiv_2402_17911/MarkovianNoiseTwirling.lean` | Randomized compilation `Lemma 5` (`rc1_markovian_randomized_compiling`), `Theorem 3` & `Theorem 6` (`thm_markovianNoise_effective_shadow`), and coherent-error corollary (`thm_noise_coherent_errors`). |
| `Papers/arxiv_2402_17911/EffectiveNoiseTwirling.lean` | Time-dependent Markovian `Lemma 7` & `Theorem 8` (`rc2_timeDependent_markovian_twirling`, `thm_timeNoise_unbiased`) and two-stage bipartite non-Markovian process tensor `Lemma 9` (`rc3_nonMarkovian_twoStage_twirling`, `twoStagePauliProcess_bipartite_eq`, `chi_diag_nonneg_and_sum_one_of_bipartite`). |
| `Papers/arxiv_2402_17911/NonMarkovianNoiseTwirling.lean` | Multi-layer genuine bipartite quantum-memory non-Markovian randomized compiling `Theorem 10` (`thm_nonMarkovian_unbiased`). |
| `Papers/arxiv_2402_17911/NonMarkovianEnvKraus.lean` | Two-stage bipartite environment-Kraus corollary (`Lemma 9` + `Theorem 10`: `envKrausPhysMap`, `envKrausNoisyEnsemble`, `thm_nonMarkovian_envKraus_unbiased`). |
| `Papers/arxiv_2402_17911/EffectiveNoiseWitnesses.lean` | Non-vacuity witnesses (`coherentOverRotationWitness_thm_noise`, `nonMarkovianEnvKrausWitness_rc3_and_thm`, `divisibleChannelWitness_rc2_and_thm`, `nonMarkovianQuantumMemoryWitness_thm`). |
| `Papers/arxiv_2402_17911/GroupShadowMapsBase.lean` | Pauli transfer matrix `pauliTransferEntry`, superoperator trace, Schur invariant-projector decomposition (`groupShadowMap_eq_sum_proj`), and global Clifford shadow map (`cliffordShadowMap_eq_proj`). |
| `Papers/arxiv_2402_17911/GroupShadowMaps.lean` | Unitary 2-design shadow map (`twoDesignShadowMap_eq_clifford`), local-Clifford / random-Pauli decomposition (`localCliffordShadowMap_eq_proj`), product-noise factorization (`localCliffordShadowMap_piKronecker`), PTM repairs & counterexamples, and $N=2$ depolarizing witness. |
| `Papers/arxiv_2402_17911/CalibrationProbability.lean` | Finite-product calibration shot distribution `calibEventProb`, empirical Pauli weights `empiricalPauliWeight`, calibrated shadow estimator, and two-sided Hoeffding deviation bound (`calibEventProb_abs_diff_ge_le`). |
| `Papers/arxiv_2402_17911/CalibrationSampleComplexity.lean` | $k$-local Cauchy–Schwarz trace bound (`sum_norm_trace_pauli_mul_le`), formal & informal calibration sample complexity (`Theorem 2`, `Theorem 4`: `calibration_sample_complexity`, `calibration_sample_complexity_64`, `calibration_sample_complexity_informal`), and concrete $N=2$ witness. |

## Formalization Notes

During formalization of `arXiv:2402.17911v2` (`main.tex`), the following local discrepancies and scope clarifications in the source text were observed and handled via Lean counterexamples and sharp theorems:

1. **Noisy Pauli shadow-norm bound (`main.tex:225` & `main.tex:767`, `arXiv:2402.17911v2`)**:
   In Section 3.1 (`main.tex:225`), the text argues from $|\operatorname{Tr}(\hat{\sigma} P)| \le 1$ that $\|P\|_{\mathrm{sh}}^2 \le \omega_\lambda(P)^{-1}$. While $|\operatorname{Tr}(\hat{\sigma}_{\text{raw}} P)| \le 1$ holds for the raw noiseless estimator before division by $\omega_\lambda(P)$ (`norm_trace_unitary_snapshot_pauli_le_one`), the mitigated noisy snapshot $\hat{\sigma} = \mathcal{M}_{\lambda}^{-1}(U^\dagger |b\rangle\langle b| U)$ satisfies $\operatorname{Tr}(\hat{\sigma} P) = \omega_\lambda(P)^{-1}\langle b| U P U^\dagger |b\rangle$, so its second moment scales as $\omega_\lambda(P)^{-2}$ rather than $\omega_\lambda(P)^{-1}$. `LocallyScrambledShadows.lean` exhibits a concrete single-qubit depolarizing counterexample at $\lambda = 1$ on $\rho = \frac{1}{2} I_2$ (`noisy_shadowNormSq_gt_inv_pauliWeight_counterexample`: $\omega_1(Z) = \frac{1}{3} e^{-1}$ while the second moment is $3 e^2 > 3 e = \omega_1(Z)^{-1}$), proves the sharp upper bound $|\omega_\lambda(P)|^{-2}$ (`pauliEstimatorSecondMoment_le`, consistent with Appendix D at `main.tex:767`), and carries $\omega_\lambda(P)^{-2}$ cleanly alongside $\omega_\lambda(P)^{-1}$ in `OptimalDepth.lean`, `ShallowCircuit.lean`, `ShallowWalkBridge.lean`, and `BrickworkLightCone.lean` (`shadowNormLog3_sq_*`).

2. **Missing factor of $2$ in Pauli–Lindblad eigenvalue exponent (`main.tex:270`, `arXiv:2402.17911v2`)**:
   Under the Pauli–Lindblad generator $\mathcal{L}(\rho) = \sum_{k \in \mathcal{K}} \lambda_k (P_k \rho P_k - \rho)$ defined at `main.tex:268`, an anticommuting generator satisfies $P_k P P_k - P = -2 P$, so the exact eigenvalue of $e^{\mathcal{L}}$ on $P$ is $\exp(-2 \sum_{k : [P_k, P] \neq 0} \lambda_k)$, matching Appendix C.2 (`main.tex:718`). The displayed formula at `main.tex:270` omits the factor of $2$. `PauliChannel.lean` commits the counterexample `eq6_missing_factor_two_counterexample`, proves the exact identity `exp_pauliLindblad_apply_pauliStringOp`, and uses the factor-$2$ damping throughout.

3. **Swapped Kronecker deltas in group-twirled shadow PTM formulas (`main.tex:467` & `main.tex:482`, `arXiv:2402.17911v2`)**:
   In Appendix B, `main.tex:467` writes $\widehat{\mathcal{M}}_{\mathrm{Clifford}} = \sum_P (1 + (\omega - 1)\delta_{P, \sigma_0}) |P\rangle\!\rangle\langle\!\langle P|$ with $\omega = f$, and `main.tex:482` writes $\widehat{\mathcal{M}}_{\mathrm{Pauli}} = \bigotimes_{i=1}^N (1 + (\omega_i - 1)\delta_{P_i, \sigma_0}) |P_i\rangle\!\rangle\langle\!\langle P_i|$, which place $\omega$ (resp. $\omega_i$) on the identity operator $\sigma_0 = I$ and $1$ on non-identity Paulis. Because any trace-preserving twirled shadow map fixes $I$ with eigenvalue $1$ and damps non-identity sectors by $f$ (resp. $\prod_{i : P_i \neq I} f_i$, matching `main.tex:198–199, 465, 471`), `GroupShadowMaps.lean` provides counterexamples `eq_b4_clifford_ptm_counterexample` and `eq_b7_pauli_ptm_counterexample` together with the repaired PTM identities `cliffordShadowMap_pauli_coeff_eq` and `localCliffordShadowMap_pauli_coeff_eq`.

4. **Direct calibration sample complexity details (`main.tex:252–260, 508–538`, `arXiv:2402.17911v2`)**:
   - `main.tex:257` and `main.tex:513` state strict error $< \varepsilon 2^k \|O\|_\infty$, which fails when $O = 0$; `CalibrationSampleComplexity.lean` proves $\le \varepsilon 2^k \|O\|_\infty$ unconditionally and strict $<$ under $O \neq 0$.
   - Appendix B.1 (`main.tex:524`) cites $34 \gamma^{-2} \ln(\delta^{-1})$ and `main.tex:535` sets $\gamma = \varepsilon |\omega_\lambda(P_\alpha)|$ while bounding $|\widetilde{\omega}_\lambda(P)^{-1}\omega_\lambda(P) - 1|$ at `main.tex:527`. The formalization uses exact two-sided Hoeffding $2\exp(-R\gamma^2/2)$ with $\gamma = \frac{\varepsilon}{1+\varepsilon}|\omega_\lambda(P_\alpha)|$, recovering the explicit prefactor `64` (`main.tex:536`) for $0 < \varepsilon \le 1$ (`calibration_sample_complexity_64`) and bounding $|\omega_\lambda(P)|^{-2}$ directly via `maxInvSq` rather than assuming the noiseless identification with $\|P\|_{\mathrm{sh}}^4$.

5. **Post-layer vs. pre-layer light-cone sum (`main.tex:811`, `arXiv:2402.17911v2`)**:
   In Appendix D.1 (`main.tex:811`), the text sums post-layer light-cone weights $\sum_{i=1}^t (k + 2i) = k t + t(t + 1)$ and writes $\le k t + t^2$, which fails for every $t \ge 1$ (`postLayer_lightCone_sum_counterexample` in `OptimalDepth.lean`). With pre-layer indexing, `preLayer_lightCone_sum_le` establishes $\sum_{i=0}^{t-1} (k + 2i) = k t + t(t - 1) \le k t + t^2$ unconditionally, whereas `shadowNormLog3_inv_noisyPauliWeightPre_le` assumes the stated light-cone and $v_B \le 1/2$ hypotheses, while `noisyPauliWeightPost_ge_mul_noiseless` and `noisyPauliWeightPost_brickwork_ge_mul_noiseless` prove the sharp post-layer exponent $k t + t(t + 1)$. Because arbitrary deterministic CNOT brickwork can exceed $v_B = 1/2$ (`cnotBrickwork_butterflyVelocity_gt_half_counterexample` in `BrickworkLightCone.lean`, with $v_B = 587/1152 > 1/2$), `BrickworkLightCone.lean` also provides the unconditional brickwork bounds `logb3_inv_noisyPauliWeightPost_brickwork_le` and `logb3_sq_noisyPauliWeightPost_brickwork_le` alongside it.

6. **Depth symbol typo in Theorem 1 (`main.tex:234`, `arXiv:2402.17911v2`)**:
   In Theorem 1 / Eq. (5) (`main.tex:234`), the second term inside the parenthesis prints $t^{3/2}$ in the denominator where circuit depth is denoted $d$ throughout `main.tex:231–244` (matching `t` in Appendix D `main.tex:795–803`). Both `OptimalDepth.lean` (`shadowNormLog3Bound`) and `OptimalDepthPhenom.lean` use depth `d` consistently (`d ^ (3 / 2 : ℝ)`).

7. **Phenomenological intermediate inequality and variance parenthesization (`main.tex:839, 857`, `arXiv:2402.17911v2`)**:
   In Appendix D.2 (`main.tex:839`), the intermediate line contains an extra factor of $t$ in $-3 \lambda t (k t + v_b(t + 1)/2)$ (`eq42d_intermediate_counterexample` in `OptimalDepthPhenom.lean`); the target bound at `main.tex:840` (`phenomMean_ge_linear_bound`) follows directly from `phenomMean_ge_integral_bound`. At `main.tex:857`, the literal parenthesization inside the Gaussian integral is formalized in `phenomPauliWeight_ge_literal_eq44` alongside `phenomPauliWeight_ge`.

8. **Experimental and numerical content (`Section 4`, `Appendix E`, `arXiv:2402.17911v2`)**:
   Numerical simulations and IBM quantum hardware experiment plots in Section 4 / Appendix E are not formalized; the underlying exact algebraic and quantum-information statements (1D cluster state subsystem purities / 2-Rényi entropies, variational energy lower bound, Echoed Cross-Resonance `ecrMat` equivalence to CNOT, and Algorithm 1 MPS contraction) are formalized in `ClusterAndECR.lean` and `BrickworkMPS.lean`.
