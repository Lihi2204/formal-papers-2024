# Dimension Independent and Computationally Efficient Shadow Tomography (`arXiv:2411.01420`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of Pulkit Sinha, *Dimension Independent and Computationally Efficient Shadow Tomography* (`arXiv:2411.01420`), proven entirely under standard Lean axioms (`propext`, `Classical.choice`, and `Quot.sound`) with zero megatheorem axioms or custom axioms.

## Source & Attribution

- **Title**: *Dimension Independent and Computationally Efficient Shadow Tomography*
- **Author(s)**: Pulkit Sinha
- **Copyright**: Copyright © 2024 Pulkit Sinha (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.01420 (`arXiv:2411.01420v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live inside `namespace Papers.arxiv_2411_01420` and are exported through the root module `Papers/arxiv_2411_01420.lean`.

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2411_01420.Preliminaries` | Section 2 probability concentration (Markov, MGF, Hoeffding, Azuma, Orlicz $\psi_2$ sub-Gaussian norm equivalences and sums of independent sub-Gaussians), $\arcsin(\sqrt{\cdot})$ Lipschitz sensitivity, BCH iterated-commutator conjugation bound, and elementary cosine/exponential inequalities. |
| `Papers.arxiv_2411_01420.QuantumOps` | POVM elements (`IsPOVMElement`), orthogonal projectors (`IsProjector`), Born-rule expectations (`expectVal`), operator/trace norm bounds, single-qubit gates ($X, H, Z, R_X(\theta)$), initial ancilla state $|\psi_0\rangle$, and $n$-copy tensor powers (`tensorPow`, `sumSingleFactor`). |
| `Papers.arxiv_2411_01420.Algorithm1Channel` | Exact quantum unitary, Hadamard-basis phase-kickback block decomposition, eigenbasis factorization, quantum instruments/channels, and $i$-th round marginal distribution (`algorithm1PMF`, `algorithm1PMF_map_eval`) of Algorithm 1. |
| `Papers.arxiv_2411_01420.MainAlgorithm` | Lemma 3.1 (`lem_single_estimation`), one-step and telescoping expectation perturbation bounds (`perturbedState_expectVal_sub_le`), Azuma first-order martingale concentration (`first_order_martingale_tail`), Rademacher sum-of-squares tail (`second_order_sum_sq_tail`), small-commutator generalization (`thm_sample_cmpl_commutator`), and Theorem 3.2 (`thm_sample_cmpl`). |
| `Papers.arxiv_2411_01420.SampleComplexity` | Simultaneous shadow tomography Corollary 3.3 (`cor_main`) and small-commutator simultaneous sample complexity (`cor_small_commutator`). |
| `Papers.arxiv_2411_01420.CircuitProperties` | Section 3.8 circuit equivalences: projector compute-rotate-uncompute identity (`compute_rotate_uncompute_eq`), read-once wire-reordering equivalence (`roundMajor_eq_copyMajor_unitary`), $O(1)$-ancilla sequential qubit-reuse equivalence (`seqSingleAncillaInstrument_eq_roundInstrument`), $O(\log n)$-ancilla binary-weighted rotations (`prod_rotX_binary_digits`), measurement bit-flip robustness (`algorithm1Estimate_robust_noise`), resource count definitions, and Theorem 1.1 (`main_thm`). |
| `Papers.arxiv_2411_01420.LowMemoryFourier` | Appendix A signed $2N$-state ancilla register, normalized binomial state $|\psi_p\rangle$, symmetric hypergeometric noise (`hyperNoisePMF`), unitary discrete Fourier matrix $F$, cyclic shift $Q$ and Hermitian generator $T$ ($\exp(-iT) = Q$), and exact Fourier law $f(l)$ (`fourierProb`, `fourierPMF`). |
| `Papers.arxiv_2411_01420.LowMemoryChannel` | Appendix A Algorithm 2 unitary, Fourier/eigenbasis block diagonalizations, exact projector hypergeometric factorization (`algo2SinglePMF_eq_bind_eigen`), sequential quantum channel, and $i$-th round marginal (`algo2PMF_map_eval`). |
| `Papers.arxiv_2411_01420.LowMemoryBounds` | Appendix A hypergeometric tail bound (`hyperNoisePMF_tail_le`), Lemma A.1 (`lem_low_mem_single`), central binomial peak bound (`fourierProb_center_le`), and Lemma A.2 (`lem_low_mem_subgaussian`). |
| `Papers.arxiv_2411_01420.LowMemoryAnalysis` | Unconditional projector second-order bound (`norm_exp_conj_projector_sub_le`), Fourier MGF martingale and sum-of-squares concentration, Theorem A.3 (`thm_smpl_cmpl_low_mem`), simultaneous low-memory corollary (`cor_low_mem`), and Section A.3 resource definitions and MSB bit-flip non-robustness (`algo2Estimate_msb_flip_jump`). |
| `Papers.arxiv_2411_01420.Witnesses` | Unconditional non-degenerate joint-hypothesis witnesses on a non-commuting $d = 2$ qubit system ($\rho = |+\rangle\langle +|$, $M_0 = |0\rangle\langle 0|$, $M_1 = |+\rangle\langle +|$ with $[M_0, M_1] \ne 0$) inhabiting all headline theorems, plus compiling counterexamples for the source notes below. |

## Paper-to-Lean Mapping

Every compiled definition, lemma, theorem, corollary, and algorithm in `main.tex` (`arXiv:2411.01420`) is formalized 1:1 in `namespace Papers.arxiv_2411_01420`:

| Paper Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2411_01420.*`) | Module |
| :--- | :--- | :--- |
| Theorem 1.1 (`main_thm`, `main.tex:193-202`) | `main_thm`, `standardGateCount`, `readOnceAncillaCount`, `constMemAncillaCount`, `constMemGateCount`, `logMemAncillaCount`, `logMemGateOverhead` | `CircuitProperties` |
| Small-commutator improvement (`main.tex:219,634-643`) | `thm_sample_cmpl_commutator`, `cor_small_commutator` | `MainAlgorithm`, `SampleComplexity` |
| Lemma 2.1 (Markov's Inequality, `main.tex:264-267`) | `markov_inequality` | `Preliminaries` |
| Definition 2.1 (MGF, `main.tex:270-273`) | `momentGeneratingFunction` | `Preliminaries` |
| Lemma 2.2 (`lem_hoeffding`, `main.tex:275-278`) | `hoeffding_inequality` | `Preliminaries` |
| Corollary 2.3 (Empirical mean concentration, `main.tex:279-290`) | `hoeffding_empirical_mean` | `Preliminaries` |
| Lemma 2.4 (`lem_azuma`, `main.tex:292-296`) | `azuma_inequality` | `Preliminaries` |
| Definition 2.2 (Sub-Gaussian norm, `main.tex:297-301`) | `subGaussianNorm` (see Formalization Notes; counterexample `subGaussianNorm_literal_noExp_false`) | `Preliminaries`, `Witnesses` |
| Lemma 2.5 (`subg_sum`, `main.tex:305-309`) | `subGaussianNorm_sum_sq_le` | `Preliminaries` |
| Lemma 2.6 (`lipschitz`, `main.tex:312-317`) | `hasDerivAt_arcsin_sqrt`, `lipschitzOnWith_arcsin_sqrt`, `abs_shadowEstimator_sub_le` | `Preliminaries` |
| Lemma 2.7 (`lem_conjugate_bound`, `main.tex:319-335`) | `exp_conj_eq_tsum_iterComm`, `norm_exp_conj_sub_sub_commutator_le` | `Preliminaries` |
| Lemma 2.8 (`lem_cos_bound`, `main.tex:336-348`) | `cos_le_quadratic_quartic_le` (repaired; literal disproof `lem_cos_bound_literal_false`) | `Preliminaries` |
| Lemma 2.9 (`lem_e-x_bound`, `main.tex:349-356`) | `exp_neg_le_one_sub_add_sq_div_two` | `Preliminaries` |
| Section 3.2 unitary & estimation (`main.tex:403-431`) | `algoUnitary`, `algorithm1SinglePMF`, `algorithm1SinglePMF_eq_bind_eigen`, `algorithm1Estimate` | `Algorithm1Channel` |
| Lemma 3.1 (`lem_single_estimation`, `main.tex:432-445`) | `single_estimation_bound`, `lem_single_estimation` | `MainAlgorithm` |
| Algorithm 1 (`the_algorithm`, `main.tex:450-471`) | `seqInstrument`, `seqChannel`, `algorithm1PMF`, `algorithm1PMF_map_eval` | `Algorithm1Channel` |
| Sections 3.4–3.6 perturbation analysis (`main.tex:472-524`) | `algoUnitary_hadamard_block`, `roundChannel_tensorPow`, `perturbedState`, `expectVal_phaseKickback_sub_bound`, `perturbedState_expectVal_sub_le` | `Algorithm1Channel`, `MainAlgorithm` |
| Theorem 3.2 (`thm_sample_cmpl`, `main.tex:527-536,547-601`) | `first_order_martingale_tail`, `second_order_sum_sq_tail`, `thm_sample_cmpl` | `MainAlgorithm` |
| Corollary 3.3 (`cor_main`, `main.tex:538-543`) | `cor_main` | `SampleComplexity` |
| Section 3.8 other properties (`sec_other_props`, `main.tex:602-633`) | `compute_rotate_uncompute_eq`, `roundMajor_eq_copyMajor_unitary`, `seqSingleAncillaInstrument_eq_roundInstrument`, `prod_rotX_binary_digits`, `algorithm1Estimate_robust_noise` | `CircuitProperties` |
| Appendix A discrete shift & Fourier encoding (`main.tex:649-680`) | `psiP`, `hyperNoisePMF`, `fourierMat`, `shiftOp`, `genT`, `exp_neg_I_genT_eq_shiftOp`, `fourierProb`, `fourierPMF` | `LowMemoryFourier` |
| Lemma A.1 (`lem_low_mem_single`, `main.tex:681-697`) | `hyperNoisePMF_tail_le`, `low_mem_single_tail`, `lem_low_mem_single` | `LowMemoryBounds` |
| Algorithm 2 (`the_algorithm_low_mem`, `main.tex:708-740`) | `algo2Unitary`, `algo2SeqInstrument`, `algo2PMF`, `algo2PerturbedState`, `algo2PMF_map_eval` | `LowMemoryChannel` |
| Lemma A.2 (Appendix A Sub-Gaussian Norm Lemma, `main.tex:741-784`) | `fourierProb_center_le`, `fourier_exp_sq_avg_le_two`, `lem_low_mem_subgaussian` | `LowMemoryBounds` |
| Theorem A.3 (`thm_smpl_cmpl_low_mem`, `main.tex:796-855`) | `norm_exp_conj_projector_sub_le`, `algo2PerturbedState_expectVal_sub_le`, `fourier_mgf_le`, `algo2_first_order_martingale_tail`, `algo2_second_order_sum_sq_tail`, `thm_smpl_cmpl_low_mem` | `LowMemoryAnalysis` |
| Simultaneous low-memory corollary (`main.tex:857`) | `cor_low_mem` | `LowMemoryAnalysis` |
| Section A.3 implementation & MSB noise (`main.tex:859-873`) | `lowMemRegisterBits`, `two_mul_two_mul_sq_eq_pow_lowMemRegisterBits`, `lowMemReadOnceAncilla`, `lowMemGateCount`, `algo2Estimate_msb_flip_jump` | `LowMemoryAnalysis` |

Note on Theorem 1.1 (`main_thm`, `main.tex:193-202`) vs. Sections 3.7–3.8 (`main.tex:538,624,630`): `Papers.arxiv_2411_01420.main_thm` formalizes the simultaneous $m$-POVM sample complexity $n = O(\frac{\sqrt{m}}{\epsilon^2} \log \frac{m}{\delta})$ from Corollary 3.3 (`main.tex:538`) together with the exact resource formulas proved in Section 3.8 (`readOnceAncillaCount m k = m * k + 1` matching `main.tex:624`, and `logMemGateOverhead m n k = m * (n + k) * binaryCounterBits n` matching `main.tex:630`), rather than the informal summary expressions $\log(1/\delta)$, $\log(1/\epsilon)$, and $(n+m)k \log n$ printed in the introduction (`main.tex:194,197,198`). Similarly, in Appendix A (`LowMemoryFourier.lean`), the formalization follows the body's unitary cyclic shift $Q|x\rangle = |x + 1 \bmod 2N\rangle$ and Fourier eigenvalues $\pi l / N$ (`main.tex:728-740`) rather than the two typographical slips at `main.tex:668` ($Q|x\rangle = Q|x + 1 \bmod 2N\rangle$) and `main.tex:670` ($a\pi / (2N)$).

## Upstream Libraries Reused

This formalization directly builds on canonical carriers and theorems from `Mathlib`, `TauCeti`, `Cslib`, and `CslibFrontier`:

- **`CslibFrontier` / `Cslib`**:
  - `Cslib.Quantum.IsDensityMatrix`, `Cslib.Quantum.pureState`, `Cslib.Quantum.ket`, and `Matrix.PosSemidef.trace_mul_nonneg` (`CslibFrontier.Foundations.Quantum.DensityMatrix`, `CslibFrontier.Foundations.Quantum.POVM.Density`, `CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace`).
  - `Cslib.Probability.PMF.pi`, `Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge_card_mul`, `Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le`, and `Cslib.Probability.PMF.toOuterMeasure_ne_top` (`CslibFrontier.Probability.Product`, `CslibFrontier.Probability.Concentration`, `CslibFrontier.Probability.PMF.Event`, `CslibFrontier.Probability.PMF.EventBind`).
  - Azuma–Hoeffding concentration (`CslibFrontier.Probability.Azuma`).
- **`TauCeti`**:
  - `TauCeti.Probability.hypergeometricWeight` (`TauCeti.Probability.Distributions.Hypergeometric.Basic`) backing `hyperNoisePMF`.
  - `TauCeti.Probability.azuma_hoeffding_abs_ge` (`TauCeti.Probability.Moments.Azuma`) backing `azuma_inequality`.
- **`Mathlib`**:
  - `ProbabilityTheory.mgf`, `ProbabilityTheory.HasSubgaussianMGF`, `ProbabilityTheory.HasSubgaussianMGF.measure_ge_le`, `MeasureTheory.mul_meas_ge_le_lintegral₀`, `Matrix.IsHermitian.spectral_theorem`, `Matrix.Norms.L2Operator`, `NormedSpace.exp`, and `Real.arcsin` calculus/trigonometric bounds.

## Formalization Notes

Three mathematical statements in the compiled preprint (`arXiv:2411.01420`, `main.tex`) required small repairs relative to the literal text; each is documented with a compiling counterexample theorem under standard Lean axioms together with its repaired theorem used downstream:

1. **Transposed exponents in Lemma 2.8 (`lem_cos_bound`, `main.tex:336-340`)**: The displayed statement writes $\cos(x) \le 1 - \frac{x^2}{2} + \frac{x^2}{24} \le 1 - \frac{x^4}{4}$ for $x \in [-\pi/2, \pi/2]$, whereas the proof (`main.tex:344-347`) and its application (`main.tex:756`) use $\cos(x) \le 1 - \frac{x^2}{2} + \frac{x^4}{24} \le 1 - \frac{x^2}{4}$. The theorem `Papers.arxiv_2411_01420.lem_cos_bound_literal_false` (`Preliminaries.lean`) verifies that at $x = \pi/2 \in [-\pi/2, \pi/2]$ both literal inequalities fail. The repaired inequality is proved as `Papers.arxiv_2411_01420.cos_le_quadratic_quartic_le` and used throughout Appendix A.
2. **Omitted exponential and positivity condition in Definition 2.2 (`main.tex:297-301`)**: The display at `main.tex:300` writes $\|X\|_{\psi_2} = \inf\{t : \mathbb{E}[X^2 t^{-2}] \le 2\}$, omitting both $t > 0$ and $\exp(\cdot)$ (whereas the standard Vershynin Orlicz $\psi_2$-norm $\inf\{t > 0 : \mathbb{E}[\exp(X^2 / t^2)] \le 2\}$ is used at `main.tex:746`). The theorem `Papers.arxiv_2411_01420.subGaussianNorm_literal_noExp_false` (`Witnesses.lean`) confirms on the constant random variable $X \equiv 1$ that the literal set is unbounded below in $\mathbb{R}$ (containing every $t \le -1$), and even restricting to $t > 0$ gives $1/\sqrt{2} < 1$ rather than the true Orlicz $\psi_2$-norm $> 1$. We formalize the standard Orlicz $\psi_2$-norm as `Papers.arxiv_2411_01420.subGaussianNorm`.
3. **Generator norm hypothesis in Appendix A perturbation step (`main.tex:791`)**: In the analysis of Algorithm 2, `main.tex:791` applies Lemma 2.7 (`lem_conjugate_bound`, `main.tex:319`) to $A = (\lambda_j / n) M_j$ by stating $\|A\| \le 1$. However, for $N = 2 n^2$ and Fourier indices near the boundary of $R$ ($|l| = N$, $|\lambda_j| = \pi n$), one has $\|(\lambda_j / n) M_j\| = \pi > 1$ whenever $M_j \ne 0$, as verified by `Papers.arxiv_2411_01420.algo2_generator_norm_exceeds_one` (`Witnesses.lean`). Because Algorithm 2 assumes each $M_j$ is an orthogonal projector ($M_j^2 = M_j$), the exact identity $e^{-i\theta M_j} = I + (e^{-i\theta} - 1) M_j$ yields $\|e^{i\theta M_j} B e^{-i\theta M_j} - B - i\theta [M_j, B]\| \le 2 \theta^2 \|B\|$ unconditionally for all $\theta \in \mathbb{R}$ (`Papers.arxiv_2411_01420.norm_exp_conj_projector_sub_le` in `LowMemoryAnalysis.lean`), recovering the quadratic perturbation bound and completing Theorem A.3 (`thm_smpl_cmpl_low_mem`) without any truncation or norm cutoff.

## Verification

From the repository root, the package builds and passes all module-system, axiom, and linter checks via:

```bash
lake build
lake exe module-system Papers.arxiv_2411_01420
lake exe axioms --module Papers.arxiv_2411_01420
lake exe runLinter --no-build
```
