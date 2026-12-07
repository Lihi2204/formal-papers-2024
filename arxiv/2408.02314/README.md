# Quantum Clustering for Cybersecurity (`arXiv:2408.02314`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical framework of Walid El Maouaki, Nouhaila Innan,
Alberto Marchisio, Taoufik Said, Mohamed Bennai, and Muhammad Shafique, *"Quantum Clustering for
Cybersecurity"* (`arXiv:2408.02314`, IEEE QCE 2024).

## Source & Attribution

- **Title**: *Quantum Clustering for Cybersecurity*
- **Author(s)**: Walid El Maouaki, Nouhaila Innan, Alberto Marchisio, Taoufik Said, Mohamed Bennai, Muhammad Shafique
- **Copyright**: Copyright © 2024 Walid El Maouaki, Nouhaila Innan, Alberto Marchisio, Taoufik Said, Mohamed Bennai, Muhammad Shafique (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.02314 (`arXiv:2408.02314v1`); DOI: https://doi.org/10.1109/QCE60285.2024.10243
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization proves every mathematical definition, circuit derivation, algebraic identity,
algorithmic property, and evaluation-metric theorem in Sections II-A, II-B, II-C (II-C-1 and
II-C-2), and III-A of `main.tex` unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), directly on canonical `Mathlib`
(`EuclideanSpace`, `Matrix.PosSemidef`) and `Cslib.Quantum` (`Qubits`, `Gate`, `PlacedGate`,
`Circuit`, `ket`, `measureProb`, `prodState`, `condState`, `pureState`) carriers. The empirical
PennyLane simulation experiments on the 2022 CISA Known Exploited Vulnerabilities dataset (777
records, Section III-A–III-B, Table I, Figures 2–3) are empirical benchmark measurements outside
the scope of formal proof.

## Module Structure & Source Map

Root export module: `Papers/arxiv_2408_02314.lean` (`namespace Papers.arxiv_2408_02314`).

| Module | Source section (`main.tex`) | Key formalized definitions & theorems |
| :--- | :--- | :--- |
| `ClassicalClustering.lean` | §II-A (`L124–128`), §II-B (`L129–140`), §III-A (`L190–210`) | Gaussian affinity & graph Laplacian (`gaussianAffinity`, `weightedLaplacian`, `gaussianLaplacian_posSemidef`, `gaussianLaplacian_quadForm_eq_zero_iff`); Eq. (1) `euclideanDist_eq_dist`, Eq. (2) `wsse_eq_sum_points`; nearest-centroid & cluster-mean optimality (`wsse_le_of_isNearestAssignment`, `sum_norm_sub_sq_eq_mean_add`, `wsse_updateCentroids_le`); monotone WSSE descent & exact finite-step Lloyd convergence (`lloydObjective_step_le`, `exists_lloydStep_fixedPoint`); elbow monotonicity (`exists_wsse_eq_of_le`, `exists_wsse_eq_zero_of_le`); Silhouette bounds (`pointSilhouette_mem_Icc`, `meanSilhouette_mem_Icc`), Davies–Bouldin (`daviesBouldin_nonneg`, `daviesBouldin_eq_zero`), and ANOVA / Calinski–Harabasz equivalence (`tss_eq_bcss_add_partitionWSSE`, `calinskiHarabasz_le_iff_partitionWSSE_ge`). |
| `QuantumEncoding.lean` | §II-C (`L141–143, 169, 187`) | Amplitude encoding (`amplitudeEncode`, `amplitudeEncode_eq_sum_ket`, `norm_amplitudeEncode`, `inner_amplitudeEncode`, `dist_sq_eq_of_amplitudeEncode`); single-qubit and `N`-qubit angle encoding (`singleAngleState`, `angleGate`, `angleEncodeState`, `angleEncodeCircuit`, `run_angleEncodeCircuit`, `norm_angleEncodeState`, `angleEncodeCircuit_adjoint_mul`, `inner_angleEncodeState`, `norm_inner_angleEncodeState_sq`); `[0, π]` antipodal phase analysis (`singleAngleState_pi`, `pureState_singleAngleState_pi`, `angleEncode_antipodal_overlap`, `cos_sq_strictAnti_Icc`). |
| `QCSWAP.lean` | §II-C-1 (`L144–153, 171`) | General finite-dimensional SWAP test (`triState`, `hadamardAncillaUnitary`, `cswapUnitary`, `swapTestUnitary`) with exact 3-stage state evolution (`eval_hadamardAncillaUnitary_triState`, `eval_cswapUnitary_superposition`, `eval_swapTestUnitary_triState`) and exact ancilla measurement probabilities (`swapTest_ancillaZeroProb_eq`, `swapTest_ancillaOneProb_eq`, `swapTest_ancillaZeroProb_mem_Icc`, `swapTest_ancillaZeroProb_eq_half_iff`, `swapTest_ancillaZeroProb_eq_one_iff`); gate-level `(2 * N + 1)`-qubit `Cslib.Quantum.Circuit` realization (`fredkinGate`, `cswapRegisterCircuit`, `cswapTestCircuit`, `qcswapCircuit`, `qcswapAngleCircuit`, `qcswapCircuit_ancillaZeroProb`, `qcswapAngleCircuit_ancillaZeroProb`). |
| `QKernel.lean` | §II-C-2 (`L154–161, 171`) | Unitary quantum kernel (`quantumKernel`, `quantumKernel_eq_inner_adjoint`, `quantumKernel_eq_measureProb`, `quantumKernel_symm`, `quantumKernel_le_one`, `quantumKernel_self`), Mercer positive semidefiniteness (`quantumKernelMatrix_posSemidef`), induced Hilbert–Schmidt pseudometric triangle inequality (`quantumKernelDist_triangle`); `N`-qubit angle Qkernel circuit (`qkernelAngleCircuit`, `qkernelAngleCircuit_groundProb_eq`, `qkernelAngleCircuit_groundProb_eq_quantumKernel`); first-qubit marginal vs. ground-state analysis (`qkernelAngleCircuit_firstQubitZeroProb_eq`, `qkernelAngle_twoQubit_firstQubit_ne_kernel`); exact iteration-by-iteration equivalence of QCSWAPK-means and QkernelK-means (`cswapProb_eq_quantumKernel`, `qcswapCircuit_prob_eq_quantumKernel`, `qcswapAssign_eq_qkernelAssign`, `qcswapStep_eq_qkernelStep`, `qcswapIter_eq_qkernelIter`); unconditional non-degenerate joint witness (`nonvacuity_quantumClustering_twoFeature`). |

## Formalization Notes

1. **First-qubit measurement vs. all-zero ground-state measurement in 2-qubit QkernelK-means
   (`main.tex:171` vs. `main.tex:158–160`, `arXiv:2408.02314`)**:
   Section II-C-2 (`main.tex:158–160`) defines the quantum kernel as the probability of measuring
   the evolved state $U^\dagger(\vec{c}) U(\vec{x}) |0\rangle$ in the all-zero ground state
   $|0\rangle^{\otimes N}$, yielding $K(\vec{x}, \vec{c}) = \prod_{i=1}^N \cos^2(x_i - c_i)$ for
   $N$-qubit product angle encoding (`Papers.arxiv_2408_02314.qkernelAngleCircuit_groundProb_eq`).
   In the 2-feature experimental description (`main.tex:171`), the prose briefly states that *"we
   measure the first qubit to determine the similarity between data points"*. Formalization proves
   (`Papers.arxiv_2408_02314.qkernelAngleCircuit_firstQubitZeroProb_eq`) that measuring only the
   first qubit in $|0\rangle$ gives marginal probability $\cos^2(x_0 - c_0)$, independent of
   coordinates $i \ge 1$. The theorem
   `Papers.arxiv_2408_02314.qkernelAngle_twoQubit_firstQubit_ne_kernel` exhibits concrete
   2-feature vectors $\vec{x} = (0, 0)$ and $\vec{c} = (0, \pi / 2)$ in $[0, \pi]^2$ for which the
   first-qubit marginal probability is $1$ while the ground-state $|00\rangle$ kernel probability
   is $0$. Recovering the full quantum kernel $K(\vec{x}, \vec{c})$ on two qubits therefore
   requires measuring both qubits in $|00\rangle$, matching Section II-C-2 (`main.tex:158–160`).

2. **Antipodal phase identification on $[0, \pi]$ under full-angle encoding
   (`main.tex:142, 187`, `arXiv:2408.02314`)**:
   Section II-C (`main.tex:142`) writes single-qubit angle encoding as
   $|\psi(x)\rangle = \cos(x)|0\rangle + \sin(x)|1\rangle$ and normalizes features to $[0, \pi]$
   (`main.tex:142, 187`). Because $|\psi(\pi)\rangle = -|\psi(0)\rangle$
   (`Papers.arxiv_2408_02314.singleAngleState_pi`), the endpoints $0$ and $\pi$ represent the
   same pure density matrix (`Papers.arxiv_2408_02314.pureState_singleAngleState_pi`) and have
   unit squared overlap $K(0, \pi) = 1$ (`Papers.arxiv_2408_02314.angleEncode_antipodal_overlap`).
   Restricting angles to $[0, \pi / 2]$ (or using the half-angle Bloch convention
   $\cos(x/2)|0\rangle + \sin(x/2)|1\rangle$ on $[0, \pi]$) makes $\cos^2$ strictly decreasing in
   $|x - c|$ (`Papers.arxiv_2408_02314.cos_sq_strictAnti_Icc`).
