# Existence of Solutions for Integro-Differential Equations with the Logarithmic Laplacian and Transport (`arXiv:2404.09019`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Yuming Chen and Vitali Vougalter, *Existence of solutions for a class of integro-differential equations with the logarithmic Laplacian and transport*, `arXiv:2404.09019` (*La Matematica*, 2024).

## Source & Attribution

- **Title**: *Existence of solutions for a class of integro-differential equations with the logarithmic Laplacian and transport*
- **Author(s)**: Yuming Chen, Vitali Vougalter
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2404.09019 (`arXiv:2404.09019v1`); DOI: https://doi.org/10.1007/s44007-024-00129-7; *La Matematica*
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: Covers all definitions, assumptions, lemmas, theorems, remarks, and proof estimates of `arXiv:2404.09019` (Sections 1–4, Assumptions 1–2, Theorems 3–4, Lemma 5, and Remark 6; introductory equations `(1.2)`–`(1.3)` summarize Lemmas 5–6 of the external motivational reference `[VV14]`).
- **Formalization notes**: One implicit classical regularity convention ($W^{1,\infty}_{\mathrm{loc}}(\mathbb{R})$ local absolute continuity in Assumption 2) is stated explicitly in `IsAdmissibleNonlinearity`; see `## Formalization Notes` below.

## Shared `PaperLib` Prerequisites

Reusable spectral, Fredholm, and Fourier-analytic theory added in `PaperLib/`:

- `PaperLib/Analysis/UnboundedOperator/Fredholm.lean`: unshifted Fredholm predicate `LinearPMap.IsFredholm` and Fredholm index `LinearPMap.index` over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, bridges over $\mathbb{C}$ to `LinearPMap.IsFredholmShift`, `LinearPMap.fredholmIndex`, `LinearPMap.essentialSpectrum`, and bounded `ContinuousLinearMap.IsFredholm`, similarity/unitary conjugation invariance, and multiplication-operator essential-spectrum characterization under null level sets (`MeasureTheory.mem_essentialSpectrum_l2MultOp_iff_mem_spectrum`, `MeasureTheory.mem_essentialSpectrum_mulRealLp_iff_mem_spectrum`).
- `PaperLib/Analysis/PDE/LogarithmicLaplacian/Symbol.lean`: radial Fourier multiplier symbol $\psi_{\ln}(\xi) = 2 \ln(2\pi \|\xi\|)$ (`PDE.logLaplacianSymbol`), logarithmic scaling, sign trichotomy, realization as $\left.\frac{d}{ds}\right|_{s=0} (2\pi \|\xi\|)^{2s}$, local $L^2$ integrability of the logarithmic singularity, and Schwartz multiplier square-integrability.
- `PaperLib/Analysis/PDE/LogarithmicLaplacian/RealMultiplier.lean`: $L^1 \cap L^2$ Fourier compatibility, Plancherel–Young $L^1 * L^2$ convolution formulas (`MeasureTheory.Lp.fourier_convolutionLp_complex`, `MeasureTheory.Lp.fourier_convolutionLp_real`), real-to-complex $L^2$ isometric bridge (`MeasureTheory.Lp.ofRealL2CLM`, `MeasureTheory.Lp.reL2CLM`), and reality preservation under Hermitian-symmetric multipliers.
- `PaperLib/Analysis/PDE/LogarithmicLaplacian/Operator.lean`: complex self-adjoint realization `PDE.logLaplacian` on $L^2(E, \mathbb{C})$ (Schwartz core inclusion, $\sigma(\ln(-\Delta)) = \sigma_{\mathrm{ess}}(\ln(-\Delta)) = \mathbb{R}$, $\sigma_p(\ln(-\Delta)) = \emptyset$) and closed symmetric real operator `PDE.realLogLaplacian` on $L^2(E, \mathbb{R})$ with concrete domain separation witnesses on $\mathbb{R}$.

## Paper Modules (`Papers/arxiv_2404_09019/`, `namespace Papers.arxiv_2404_09019`)

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| `AngularFourierSymbol.lean` | Eqs. `(1.5)`–`(1.6)`, `(2.2)`–`(2.4)` | `bochnerFourier_real_eq_integral`, `eLpNorm_bochnerFourier_real_top_le`, `norm_bochnerFourier_ofReal_l1_le`, `bochnerPlancherelEquivReal_convolutionLp_real`, `driftLogSymbol`, `driftLogLowerBound`, `driftLogLowerBound_pos`, `ae_driftLogLowerBound_le` |
| `DriftLogOperator.lean` | Eqs. `(1.4)`–`(1.5)` | `realLineDerivPMap`, `mem_realLineDerivPMap_domain_iff`, `bochnerPlancherelEquivReal_realLineDerivPMap_ae`, `driftLogLaplacian`, `complexDriftLogLaplacian`, `mem_driftLogLaplacian_domain_iff_complex`, `ofRealL2CLM_driftLogLaplacian`, `bochnerPlancherelEquivReal_driftLogLaplacian_ae` |
| `LinearSolvability.lean` | Eq. `(1.7)`, Eqs. `(2.5)`–`(2.6)`, Section 4 (`(4.1)`–`(4.3)`, Lemma 5, Remark 6) | `driftLogLaplacian_eq_iff_ae`, `eq_zero_of_driftLogLaplacian_eq_zero`, `driftLogInverseCLM`, `bochnerPlancherelEquivReal_driftLogInverseCLM_ae`, `norm_driftLogInverseCLM_le`, `norm_driftLogInverseCLM_convolutionLp_le`, `driftLogLinearSolution`, `existsUnique_driftLogLaplacian_eq`, `driftLogLinearSolution_ne_zero`, `existsUnique_ne_zero_driftLogLaplacian_eq` |
| `FredholmSpectrum.lean` | Section 1 Fredholm & essential-spectrum properties (`b ≠ 0` vs `b = 0`) | `pointSpectrum_complexDriftLogLaplacian`, `spectrum_complexDriftLogLaplacian`, `essentialSpectrum_complexDriftLogLaplacian`, `isClosed_driftLogLaplacian`, `isFredholmShift_zero_complexDriftLogLaplacian`, `isFredholm_driftLogLaplacian`, `index_driftLogLaplacian`, `zero_mem_essentialSpectrum_complexDriftLogLaplacian_zero`, `not_isFredholm_complexDriftLogLaplacian_zero` |
| `NemytskiiNonlinearity.lean` | Eqs. `(1.10)`, `(1.12)`, Assumption 2, Eqs. `(2.1)`, `(2.7)`–`(2.9)`, `(2.13)`, `(2.17)`–`(2.18)`, `(3.8)`, `(3.12)` | `l2ClosedBall`, `lInftyDerivClosedBall`, `IsAdmissibleNonlinearity`, `IsAdmissibleNonlinearity.derivLp`, `nemytskiiL2`, `norm_nemytskiiL2_add_le_of_mem_l2ClosedBall`, `norm_nemytskiiL2_add_sub_le`, `norm_nemytskiiL2_sub_le_norm_derivLp_sub`, `coeFn_convolutionLp_nemytskiiL2`, `isAdmissibleNonlinearity_sin`, `not_isAdmissibleNonlinearity_stepAtOne` |
| `PerturbedExistence.lean` | Eq. `(1.1)`, Assumption 1, Eqs. `(1.8)`–`(1.9)`, `(1.11)`, `(1.13)`–`(1.14)`, Theorem 3, Section 2 | `SolvesMainIntegroDiffEq`, `solvesMainIntegroDiffEq_iff_ae`, `ne_zero_of_solvesMainIntegroDiffEq`, `SolvesPerturbedEq`, `SolvesAuxiliaryEq`, `auxSolutionOp`, `auxBallMap`, `driftLogContractionFactor`, `driftLogContractionFactor_lt_one`, `contractingWith_auxBallMap`, `perturbedSolution`, `contractingWith_and_existsUnique_perturbedSolution`, `cumulativeSolution`, `cumulativeSolution_ne_zero`, `tendsto_norm_perturbedSolution_zero` |
| `SolutionContinuity.lean` | Theorem 4, Eqs. `(1.15)`–`(1.16)`, Section 3 (`(3.1)`–`(3.13)`), joint witness | `ae_norm_bochnerPlancherelEquivReal_auxSolutionOp_sub_le`, `norm_auxSolutionOp_sub_of_nonlinearity_le`, `one_sub_contractionFactor_mul_norm_perturbedSolution_sub_le`, `norm_perturbedSolution_sub_le`, `norm_cumulativeSolution_sub_le`, `exists_intendedDomain_joint_witness` |

## Formalization Notes

- **Local absolute continuity in Assumption 2 (`IsAdmissibleNonlinearity`)**: In `Papers/arxiv_2404_09019/NemytskiiNonlinearity.lean`, the predicate `IsAdmissibleNonlinearity` explicitly includes `∀ a b : ℝ, AbsolutelyContinuousOnInterval g a b` alongside $g(0) = 0$, $g \not\equiv 0$, and $g' \in D_M$ (equivalently $g \in W^{1,\infty}_{\mathrm{loc}}(\mathbb{R})$ with $\|g'\|_{L^\infty(\mathbb{R})} \le M$). This makes explicit the standard classical PDE regularity convention used in the paper's fundamental-theorem-of-calculus identities (Eqs. `(2.7)`, `(2.18)`, and Section 3) and rules out pathological jump functions on which Mathlib's totalized `deriv` returns $0$ (illustrated by `not_isAdmissibleNonlinearity_stepAtOne`). Strict positivity $M > 0$ is deduced automatically in `IsAdmissibleNonlinearity.pos_bound` from $g(0) = 0$ and the nontriviality of $g$.
