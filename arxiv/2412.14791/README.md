# Average Case Tractability of Multivariate Approximation with Gevrey Type Kernels

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Wanting Lu and Heping Wang, *Average case tractability of multivariate approximation with Gevrey type kernels* (`arXiv:2412.14791`, DOI `10.1016/j.jco.2025.101957`).

## Source & Attribution

- **Title**: *Average case tractability of multivariate approximation with Gevrey type kernels*
- **Author(s)**: Wanting Lu, Heping Wang
- **Copyright**: Copyright © 2025 Wanting Lu, Heping Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.14791v1 (`arXiv:2412.14791v1`); DOI: https://doi.org/10.1016/j.jco.2025.101957; Journal of Complexity
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, operator-theoretic error characterizations, auxiliary lemmas, main theorems, and remarks in `main.tex` (`arXiv:2412.14791`).

## Module Map

All declarations live inside `namespace Papers.arxiv_2412_14791` and are re-exported by `Papers/arxiv-2412.14791.lean`.

| Module | Contents & Source Correspondence |
| --- | --- |
| `Papers/arxiv-2412.14791/Basic.lean` | Periodic Gevrey weights $\exp(-2\beta \lvert\mathbf{k}\rvert_p^\alpha)$, nonincreasing eigenvalue rearrangement $\lambda_{d,k}$, trace $\Lambda_d$, half-trace, and spectral error functions `spectralWorErr` and `spectralAvgErr` (Sections 2.1–2.2). |
| `Papers/arxiv-2412.14791/Tractability.lean` | `ErrorCriterion` (`ABS`/`NOR`), `infoComplexity`, all ALG-tractability and EXP-tractability notions, curse of dimensionality, EXP/UEXP and their exponents, implication hierarchies, congruence transfer lemmas, and abstract forms of Lemmas 3.2 and 3.3 (Sections 2.2–2.3, 3). |
| `Papers/arxiv-2412.14791/GevreyKernel.lean` | Real orthonormal Fourier basis on `UnitAddTorus (Fin d)`, periodic Gevrey kernel `gevreyKernel`, reproducing kernel Hilbert space `GevreySpace` ($G^{\alpha,\beta,p}(\mathbb{T}^d) = H(K_{d,\alpha,\beta,p})$), `L²` and `L∞` embeddings, and covariance integral operator `gevreyCovOp` (Sections 2.1–2.2). |
| `Papers/arxiv-2412.14791/LatticeCount.lean` | Exact $\ell_p^d$ lattice-ball counting bounds (`lemma_3_1`, Section 3 Lemma 3.1) and exact cardinality formula for worst-case information complexity. |
| `Papers/arxiv-2412.14791/GaussianMeasure.lean` | Zero-mean Gaussian probability measure `gevreyGaussianMeasure` on $C(\mathbb{T}^d, \mathbb{R})$ with covariance kernel `gevreyKernel`, induced Gaussian measure on $L^2(\mathbb{T}^d, \mathbb{R})$, centered covariance operator identity, and trace identity (Section 2.1). |
| `Papers/arxiv-2412.14791/ErrorChar.lean` | Nonadaptive linear-information algorithms (`NonadaptiveAlg`, `ComplexNonadaptiveAlg`), complex Gevrey RKHS `ComplexGevreySpace`, and spectral characterizations of `minWorstCaseError` and `minWorstCaseLInfError` (Section 2.2, Remark 2.5). |
| `Papers/arxiv-2412.14791/AvgCaseErrorChar.lean` | Average-case `L²` error `eAvgCaseError`, minimal average-case error `minAvgCaseError`, exact spectral characterization `minAvgCaseError_eq_spectralAvgErr`, and Remark 2.5 identity `minWorstCaseLInfError_eq_minAvgCaseError` (Section 2.1 eq. (2.2-0), Remark 2.5). |
| `Papers/arxiv-2412.14791/WorstCase.lean` | Complete worst-case algebraic/exponential tractability and exponential convergence classification on `spectralWorErr` (Lemma 2.1 parts (i)–(vii)). |
| `Papers/arxiv-2412.14791/AvgCaseAlg.lean` | Half-trace and trace bounds, Gevrey Lemmas 3.2–3.3, and average-case algebraic tractability classification on `spectralAvgErr` (Theorem 2.2 parts (i)–(iv), Section 3). |
| `Papers/arxiv-2412.14791/AvgCaseExp.lean` | Average-case exponential convergence, exact exponent $\alpha/d$, and EXP-tractability classification on `spectralAvgErr` (Theorem 2.3 parts (i)–(vi)). |
| `Papers/arxiv-2412.14791/MainResults.lean` | Headline statements of `lemma_2_1`, `theorem_2_2`, `theorem_2_3`, `remark_2_5_alg_tractability`, `remark_2_5_exp_tractability`, `lemma_3_2`, and `lemma_3_3` directly on operator-theoretic `minWorstCaseError`, `minAvgCaseError`, and `minWorstCaseLInfError`. |

## Main Results Index

- **Lemma 2.1** (`main.tex:620–649`): `Papers.arxiv_2412_14791.lemma_2_1`
- **Theorem 2.2** (`main.tex:671–698`): `Papers.arxiv_2412_14791.theorem_2_2`
- **Theorem 2.3** (`main.tex:704–731`): `Papers.arxiv_2412_14791.theorem_2_3`
- **Remark 2.5** (`main.tex:748–791`): `Papers.arxiv_2412_14791.minWorstCaseLInfError_eq_minAvgCaseError`, `Papers.arxiv_2412_14791.remark_2_5_alg_tractability`, `Papers.arxiv_2412_14791.remark_2_5_exp_tractability`
- **Lemma 3.1** (`main.tex:862–873`): `Papers.arxiv_2412_14791.lemma_3_1`
- **Lemma 3.2** (`main.tex:878–883`): `Papers.arxiv_2412_14791.lemma_3_2`
- **Lemma 3.3** (`main.tex:888–891`): `Papers.arxiv_2412_14791.lemma_3_3`

## Formalization Notes

None.
