# Periodic Source Detection in Discrete Dynamical Systems via Space-Time Sampling

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Periodic Source Detection in Discrete Dynamical Systems via space-time sampling*
- **Author(s)**: Akram Aldroubi, Carlos Cabrelli, Ursula Molter
- **Copyright**: Copyright © 2024–2025 Akram Aldroubi, Carlos Cabrelli, Ursula Molter (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.06934 (`arXiv:2408.06934v1`, submitted 2024-08-13); published in *Expositiones Mathematicae* (2025), DOI: https://doi.org/10.1016/j.exmath.2025.125730
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete formalization in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of all definitions, lemmas, propositions, and theorems in Aldroubi, Cabrelli, and Molter (*Periodic Source Detection in Discrete Dynamical Systems via space-time sampling*, `arXiv:2408.06934v1`).

For a complex Hilbert space $\mathcal{H}$, a bounded linear contraction $A : \mathcal{H} \to_L \mathcal{H}$ with $\|A\| < 1$, a period $N \ge 1$, a closed subspace $\mathcal{W} \le \mathcal{H}$, and a Bessel sampling family $G = \{g_j\}_{j \in J} \subset \mathcal{H}$, the formalization characterizes when an unknown $N$-periodic source $w : \mathbb{N} \to \mathcal{W}$ driving

$$x(n + 1) = A x(n) + w(n)$$

can be stably recovered from space-time samples $y_{n,j} = \langle x(n), g_j \rangle$ ($n \ge 0$, $j \in J$) independently of the initial condition $x(0)$ via a bounded linear operator $R : \mathcal{M}_N \to_L \mathcal{W}^N$.

## Module Structure

- [`Papers/arxiv_2408_06934.lean`](Papers/arxiv_2408_06934/): Top-level import module re-exporting all five formalization modules.
- [`HilbertDFT.lean`](Papers/arxiv_2408_06934/HilbertDFT.lean) (Appendix A):
  - `HilbertPow` ($\mathcal{H}^N = \ell^2(\mathbb{Z}_N, \mathcal{H})$), `hilbertDFT` ($\mathcal{F}_N : \mathcal{H}^N \simeq_{\mathrm{li}} \mathcal{H}^N$, Proposition A.1 and Eq. (A.1)), `hilbertDFT_apply`, `hilbertDFT_symm_apply`, `inner_hilbertDFT`, `norm_hilbertDFT`.
  - `riesz_fourier_coeff` (uniqueness and Riesz-representation characterization of Fourier coefficients), `hilbertDFT_inner_basis`, `hasSum_hilbertDFT_basis` (orthonormal-basis decomposition), `hilbertDFT_mem_submodule`, and `dftMatrix` ($F_N$ and unitarity $F_N^* F_N = F_N F_N^* = I$, Eq. (A.2)).
- [`FramesAndResolvent.lean`](Papers/arxiv_2408_06934/FramesAndResolvent.lean) (Sections 1.1 and 3.5):
  - `SeqL2` ($\ell^2(J, \mathbb{C})$), `IsBesselSequence`, `IsFrame`, `IsDualFrame`, `analysisCLM`, `synthesisCLM`, and `IsFrame.exists_dualFrame` (invertibility of the frame operator and existence of canonical dual frames).
  - `resolventOp` ($T_s = (e^{2\pi i s / N} I - A)^{-1}$, Eq. (1.3)) and `isFrame_proj_adjoint_iff_isFrame_proj_image` (Lemma 3.4).
- [`SampleSpaces.lean`](Papers/arxiv_2408_06934/SampleSpaces.lean) (Section 1.1 and Appendix B):
  - `BoundedRowMatrix` ($\mathcal{B}(\ell^2, \ell^\infty)$, Definition 1.1) and `boundedRowMatrixEquivCLM` (isometric isomorphism $\mathcal{B}(\ell^2, \ell^\infty) \simeq_{\mathrm{li}} (\ell^2(J) \to_L \ell^\infty(\mathbb{N}))$).
  - `periodicLimitSubspace` ($\mathcal{M}_N$, Definition 1.2), `residueLimit`, `isClosed_periodicLimitSubspace` (Lemma B.1), `instCompleteSpacePeriodicLimitSubspace`, and `limitSynthesisOp` ($Q : \mathcal{M}_N \to_L \mathcal{H}^N$, Lemma B.2).
- [`PeriodicDynamics.lean`](Papers/arxiv_2408_06934/PeriodicDynamics.lean) (Sections 3.1–3.3 and Remark 2.1(1)):
  - `IsPeriodicSeq`, `IsDynSolution`, `periodicFold`, `periodicExtend`, `periodicSolution` ($x_p$), `hilbertDFT_periodicSolution` (Eq. (3.3)), and `existsUnique_periodicSolution` (Lemma 3.1).
  - `dynSolution_eq_sum` (Eq. (3.4)), `dynSolution_eq_transient_add_periodic` (Eq. (3.12)), `tendsto_dynSolution_residue`, `tendsto_inner_dynSolution_residue` (Eq. (3.13)), and `sampleMatrixSubspace` (Remark 2.1(1)).
- [`MainTheorem.lean`](Papers/arxiv_2408_06934/MainTheorem.lean) (Sections 2 and 3.3–3.5):
  - `IsSourceRecoveryOperator`, `IsFourierSourceRecoveryOperator`, `neces_frame_of_fourier_recovery` (Proposition 3.3).
  - `reconstructionOp` and `reconstructionOp_isSourceRecoveryOperator` (explicit bounded reconstruction operator $R : \mathcal{M}_N \to_L \mathcal{W}^N$), `sufficient_source_recovery_of_image_frame` (Theorem 3.2), `main_periodic_source_recovery_tfae` (Theorem 2.2), and `joint_domain_nonvacuity_example`.

## Formalization Notes

- **Generalizations beyond separability and countability**: The formalization does not require $\mathcal{H}$ to be separable or the sampling index set $J$ to be countable (including in `hilbertDFT`, `isClosed_periodicLimitSubspace`, and `main_periodic_source_recovery_tfae`), strictly generalizing the statements in the preprint.
- **Explicit standing hypothesis**: In `main_periodic_source_recovery_tfae` (Theorem 2.2), the standing assumption that $G = \{g_j\}_{j \in J}$ is a Bessel sequence (`IsBesselSequence g`), which is adopted globally in Section 1.1 and Remark 2.1(1) of the preprint, is stated explicitly as a hypothesis.
- **Proof-level refinements**:
  - In the sufficiency construction (`reconstructionOp` and `sufficient_source_recovery_of_image_frame`, Theorems 2.2 and 3.2), the discrete Fourier transform (`residueDFTOp`) is applied to the residue-limit sequences prior to dual-frame synthesis in $\mathcal{W}_s = T_s(\mathcal{W})$, directly using $\widehat{x_p}(s) \in T_s(\mathcal{W})$ to recover $\widehat{x_p}(s)$ and hence $\widehat{w}(s) = T_s^{-1}\widehat{x_p}(s)$.
  - In Proposition 3.3 (`neces_frame_of_fourier_recovery`), the lower frame bound carries the operator-norm factor $N / \|\widetilde{R}\|^2$, and the degenerate case $\mathcal{W} = \bot$ is handled directly.
  - In Lemma 3.4 (`isFrame_proj_adjoint_iff_isFrame_proj_image`), the lower frame bound for $\{P_{T\mathcal{V}} g_j\}$ is derived using $\|v\| = \|T^{-1} w\| \ge \|T\|^{-1} \|w\|$.
