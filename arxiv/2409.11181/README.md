# Inexact Riemannian Gradient Descent Method for Nonconvex Optimization

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sections 2–4 of Juan Zhou, Kangkang Deng, Hongxia Wang, and Zheng Peng,
*Inexact Riemannian Gradient Descent Method for Nonconvex Optimization* (`arXiv:2409.11181`),
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Inexact Riemannian Gradient Descent Method for Nonconvex Optimization*
- **Author(s)**: Juan Zhou, Kangkang Deng, Hongxia Wang, Zheng Peng
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2409.11181 (`arXiv:2409.11181v1`); arXiv math.OC (2024)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized scope**: All definitions, standing assumptions, auxiliary lemmas, convergence
  theorems, KL convergence rate theorems, and algorithmic applications (`RSAM` and `REG`) in
  Sections 2, 3, and 4 of `Manuscript.tex` (`arXiv:2409.11181`),
  exported through `Papers.arxiv_2409_11181`.
- **Out of formal scope**: Section 5 reports empirical Python/Pymanopt
  experiments for low-rank matrix completion and principal component analysis; those benchmarks,
  along with the informal motivational finite-difference remark (Example `\ref{grad-free}`), are
  not formalized. (Motivational Example `\ref{SAM}` is covered formally via `RSAM` in Section 4.1.)
- **Formalization notes**:
  - In Theorem `\ref{convergence iterates}` (`irgd_convergence_iterates`), the desingularizer
    summability condition uses the intended tail summand $t_i \epsilon_i$ (`tailSum (fun i ↦ t i * ε i) k`),
    matching the source proof rather than the subscript typo $t_k \epsilon_k$ inside Eq.
    `\eqref{desing condi}`, and works locally at a single cluster point via Attouch–Bolte ball
    trapping without requiring precompactness or completeness of $M$.
  - In Theorem `\ref{theo Alg-RGDr KL}`(ii) (`irgdr_kl_rates`), all exponent regimes $\theta \in (0, 1]$
    are covered: finite termination ($\theta = 1$), R-linear convergence ($\theta \in [1/2, 1)$),
    and for $\theta \in (0, 1/2)$ with $k \ge 1$ (matching the paper's 1-based $\mathbb{N}$), both
    the sharp Attouch–Bolte rate $O(k^{-\theta/(1 - 2\theta)})$ and the source's weaker literal
    bound $O(k^{-(1 - \theta)/(2\theta - 1)})$.

## Section-to-Module Mapping

| Source section / label | Module | Key declarations |
|:--- |:--- |:--- |
| Section 2, `\ref{RKL}`, `\ref{RKL:compact}`, Section 3 (`\ref{R-dist}`, `\ref{three sequences lemma}`, `\ref{stationary point lemma}`) | `Papers/arxiv_2409_11181/Prelims.lean` | `IsRetraction`, `IsVectorTransport`, `IsIsometricVectorTransport`, `HasRetractionDistBound`, `HasRKLAt`, `SatisfiesRKLOn`, `rkl_compact`, `rkl_compact_infDist`, `rkl_compact_quasiAdditive`, `tendsto_zero_of_three_sequences`, `exists_subseq_tendsto_and_norm_zero` |
| Canonical manifold instantiations (Sections 2–4) | `Papers/arxiv_2409_11181/ManifoldWitnesses.lean` | `euclidRetr`, `euclidTrans`, `isRetraction_euclid`, `isIsometricVectorTransport_euclid`, `hasRetractionDistBound_euclid`, `isRetraction_riemannianExp`, `hasRetractionDistBound_riemannianExp`, `sphereRadialRetr`, `sphereSchildTrans`, `isRetraction_sphereRadial`, `isIsometricVectorTransport_sphereSchild`, `hasRetractionDistBound_sphereRadial`, `riemannianDist_sphereRadialRetr_le` |
| Section 3.1, Algorithm `\ref{Alg-RGD}`, Assumptions `\ref{descent condition}`, `\ref{Lips def}`, `\ref{assu desi}`, Section 3.2 Algorithm `\ref{Alg-RGDr}` | `Papers/arxiv_2409_11181/Basic.lean` | `HasRetractionDescent`, `HasRetractionLipschitzGrad`, `IsIRGDSeq`, `IsIRGDrSeq`, `HasQuasiAdditiveDesingularizer`, `isDesingularizingOn_power`, `hasQuasiAdditiveDesingularizer_power`, `tailSum`, `eventually_le_of_limsup_lt`, `tendsto_nhds_of_cauchySeq_of_mapClusterPt` |
| Section 3.1: Lemma `\ref{descent lemma}`, Theorems `\ref{convergence Alg-RGD}`, `\ref{convergence iterates}` | `Papers/arxiv_2409_11181/IRGD.lean` | `irgd_descent_lemma`, `irgd_convergence`, `irgd_convergence_iterates`, `irgd_convergence_iterates_globalMin` |
| Section 3.2: unnumbered norm lemma, `\eqref{descent esti 1}`, Theorems `\ref{theo Alg-RGDr}`, `\ref{theo Alg-RGDr KL}` | `Papers/arxiv_2409_11181/IRGDr.lean` | `irgdr_norm_bounds`, `irgdr_descent`, `irgdr_convergence`, `irgdr_convergence_of_bddBelow`, `irgdr_kl_convergence`, `irgdr_kl_rates` |
| Section 4: Algorithms `\ref{RSAM}`, `\ref{REG}` and convergence theorems | `Papers/arxiv_2409_11181/Applications.lean` | `rsamDir`, `IsRSAMSeq`, `IsRSAMSeq.isIRGDSeq`, `rsam_convergence`, `rsam_convergence_iterates`, `rsam_convergence_iterates_globalMin`, `IsREGSeq`, `IsREGSeq.isIRGDrSeq`, `reg_convergence`, `reg_convergence_of_bddBelow`, `reg_convergence_kl`, `reg_convergence_kl_rates` |
| Joint non-vacuity on flat Euclidean space and curved unit 2-sphere | `Papers/arxiv_2409_11181/Witnesses.lean` | `euclidQuadObj`, `euclidRSAM_witness`, `euclidREG_witness`, `sphereHeight`, `sphereREG_witness`, `sphereRSAM_witness` |
| Public umbrella export | `Papers/arxiv_2409_11181.lean` | Re-exports all seven paper modules |
