# FISTA Iterates Converge Linearly for Denoiser-Driven Regularization

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical convergence theory in **Arghya Sinha and Kunal N. Chaudhury**, *FISTA Iterates Converge Linearly for Denoiser-Driven Regularization* (`arXiv:2411.10808v1`).

## Formalization Notes

Source inspected: Arghya Sinha and Kunal N. Chaudhury, *FISTA Iterates Converge Linearly for Denoiser-Driven Regularization*, `arXiv:2411.10808v1` (submitted 2024-11-16), `manuscript.tex`.

### 1. Left-Endpoint Inclusion $\theta = 0$ in Lemma 3.3

- **Compiled source location (`arXiv:2411.10808v1`)**: Section 3.1, Lemma 3.3 (`manuscript.tex`, lines 468–476) and its proof (`manuscript.tex`, lines 507–511).
- **Statement in source**: For $\mathbf{W} \in \mathbb{S}^n$ and $\mathbf{A} \in \mathbb{R}^{m \times n}$ satisfying Assumption 1 ($\sigma(\mathbf{W}) \subset [0, 1]$ and $\ker(\mathbf{A}) \cap \mathrm{fix}(\mathbf{W}) = \{\mathbf{0}\}$), Lemma 3.3 defines
  $$\mathbf{P}_{\mu, \theta} = (\mathbf{I}_n + \mu \mathbf{A}^\top \mathbf{A})^{-1} (\theta \mathbf{W} + (1 - \theta)\mathbf{I}_n)$$
  and states that $\sigma(\mathbf{P}_{\mu, \theta}) \subset [0, 1)$ for all $\theta \in [0, 1]$ and $\mu > 0$. The proof (line 507) sets $\mathbf{W}_\theta := \theta \mathbf{W} + (1 - \theta)\mathbf{I}_n$ and uses the identity $\mathrm{fix}(\mathbf{W}_\theta) = \mathrm{fix}(\mathbf{W})$ to deduce $\mathrm{fix}(\mathbf{W}_\theta) \cap \mathrm{fix}(\mathbf{H}) = \{\mathbf{0}\}$.
- **Note**: Because $\mathbf{W}_\theta \mathbf{x} = \mathbf{x}$ is equivalent to $\theta (\mathbf{W}\mathbf{x} - \mathbf{x}) = \mathbf{0}$, the equality $\mathrm{fix}(\mathbf{W}_\theta) = \mathrm{fix}(\mathbf{W})$ requires $\theta \neq 0$. At the boundary value $\theta = 0$, $\mathbf{W}_0 = \mathbf{I}_n$ fixes all of $\mathbb{R}^n$ and $\mathbf{P}_{\mu, 0} = (\mathbf{I}_n + \mu \mathbf{A}^\top \mathbf{A})^{-1}$. Consequently, whenever $\ker(\mathbf{A}) \neq \{\mathbf{0}\}$ — as in underdetermined linear inverse problems such as pixel inpainting or superresolution — every nonzero $\mathbf{x} \in \ker(\mathbf{A})$ satisfies $\mathbf{P}_{\mu, 0} \mathbf{x} = \mathbf{x}$, so $1 \in \sigma(\mathbf{P}_{\mu, 0})$ and $\sigma(\mathbf{P}_{\mu, 0}) \not\subset [0, 1)$.
- **Formal counterexample**: `Papers.arxiv_2411_10808.not_complexSpectrum_redOperator_zero_subset_Ico` in `Papers/arxiv_2411_10808/Denoisers.lean` constructs the $2 \times 2$ symmetric positive definite, irreducible, positive-diagonal kernel $\mathbf{K} = \begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$, its symmetric `DSG-NLM` denoiser $\mathbf{W} = \mathbf{W}_{\mathtt{SYM}}(\mathbf{K}) \in \mathbb{S}^2$, and the single-pixel inpainting operator $\mathbf{A} = \begin{pmatrix} 1 & 0 \end{pmatrix} \in \mathbb{R}^{1 \times 2}$, verifying all standing and local hypotheses ($\sigma(\mathbf{W}) \subset [0, 1]$ and $\ker(\mathbf{A}) \cap \mathrm{fix}(\mathbf{W}) = \{\mathbf{0}\}$) and proving that $1 \in \sigma(\mathbf{P}_{1, 0})$.
- **Amended statement and downstream impact**: `Papers.arxiv_2411_10808.complexSpectrum_redOperator_subset_Ico` in `Papers/arxiv_2411_10808/SpectralOperators.lean` proves $\sigma(\mathbf{P}_{\mu, \theta}) \subset [0, 1)$ for all $\theta \in (0, 1]$ (`Set.Ioc 0 1`) and $\mu > 0$. Because `RED-APG` and $\alpha$-`RED-APG` (Algorithm 3.2, Theorem 3.5, and Corollary 3.6) set $\theta = 1 / L$ with $L \ge 1$ — so $\theta \in (0, 1]$ strictly — all downstream convergence theorems in the paper hold without modification.

## Source & Attribution

- **Title**: *FISTA Iterates Converge Linearly for Denoiser-Driven Regularization*
- **Author(s)**: Arghya Sinha, Kunal N. Chaudhury
- **Copyright**: Copyright © 2024 Arghya Sinha, Kunal N. Chaudhury (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.10808 (`arXiv:2411.10808v1`, submitted 2024-11-16); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

- **Analytical scope**: Sections 1–3 of `arXiv:2411.10808v1` — every mathematical definition, standing assumption, kernel denoiser construction (`NLM`, `DSG-NLM`, and Gaussian patch-affinity kernels), linear imaging forward model (inpainting, deblurring, and superresolution), iterative algorithm (`FISTA`, `PnP-FISTA`, $\alpha$-`PnP-FISTA`, `RED-APG`, $\alpha$-`RED-APG`, and `scaled-PnP-FISTA`), spectral proposition/lemma, and global linear iterate-convergence theorem/corollary — are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). No custom axioms or unproven conjecture hypotheses are used.
- **Empirical section**: Section 4 presents empirical image-restoration experiments on the Set12 dataset (comparing `DSG-NLM` against pretrained `DnCNN` and `DRUNet` neural denoisers and tabulating numerical power-method estimates of $\rho(\mathbf{R}_\infty)$) and contains no formal theorems. In `Papers/arxiv_2411_10808/Convergence.lean`, `intendedDomain_nonvacuity_benchmark4` provides a concrete 4-pixel ($2 \times 2$ grid) Gaussian patch-affinity kernel benchmark verifying joint satisfiability of all kernel and forward-model hypotheses across inpainting, 2D convolutional deblurring, and $2\times$-superresolution.
- **Formalization note**: Lemma 3.3 is formalized on $\theta \in (0, 1]$ (`Set.Ioc 0 1`) rather than $\theta \in [0, 1]$, accompanied by a counterexample at $\theta = 0$; because `RED-APG` and $\alpha$-`RED-APG` use $\theta = 1 / L \in (0, 1]$ for $L \ge 1$, Theorem 3.5 and Corollary 3.6 are unaffected. See `## Formalization Notes` for details.

## Section-to-Module Mapping

All paper declarations live in `namespace Papers.arxiv_2411_10808` and are exported through `Papers/arxiv_2411_10808.lean`:

| Paper Section & Results | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| §1.3 Notations; §2 Assumption 1; §3.1 Linear convergence, Lemma 3.1, & Eq. (3.1) | `Papers/arxiv_2411_10808/Spectral.lean` | `complexSpectrum`, `realSpectralRadius`, `fixedPointSubspace`, `symmMaxEigenvalue`, `gramMaxEigenvalue`, `IsAdmissibleDenoiser`, `ConvergesLinearlyTo`, `convergesLinearlyTo_iff_forall_norm`, `affineOrbit`, `existsUnique_convergesLinearlyTo_affineOrbit` |
| §3.1 Proposition 3.2, Lemma 3.3 (Eq. (3.4)), & Proposition 3.4 | `Papers/arxiv_2411_10808/SpectralOperators.lean` | `alphaCompanionMatrix`, `fistaCompanionMatrix`, `realSpectralRadius_fistaCompanionMatrix_lt_one`, `norm_toEuclideanLin_eq_iff_fixed`, `pnpOperator`, `redOperator`, `complexSpectrum_pnpOperator_subset_Ico_of_mem_Ioo`, `complexSpectrum_redOperator_subset_Ico` |
| §2 Background (Eqs. (2.2)–(2.4)), Proposition 2.1, & Proposition 2.2 | `Papers/arxiv_2411_10808/Denoisers.lean` | `nlmDegreeMatrix`, `nlmDenoiser`, `dsgNlmDenoiser`, `gaussianPatchAffinity`, `gaussianNlmKernel`, `kernelDenoiser_properties`, `fixedPointSubspace_nlmDenoiser`, `fixedPointSubspace_dsgNlmDenoiser`, `IsInpaintingOp`, `IsDeblurringOp`, `IsSuperresolutionOp`, `IsImagingForwardOp`, `isAdmissibleDenoiser_nlmDenoiser`, `isAdmissibleDenoiser_dsgNlmDenoiser`, `not_complexSpectrum_redOperator_zero_subset_Ico` |
| §1.1 `FISTA` (Eqs. (1.2a)–(1.2b)), `PnP-FISTA` (Eq. (1.3)), `RED-APG` (Eqs. (1.4a)–(1.4d)); §2 Quadratic loss (Eq. (2.1)); §3 Algorithms 3.1–3.2; §3.2 Theorem 3.5 | `Papers/arxiv_2411_10808/Algorithms.lean` | `quadLoss`, `gradient_quadLoss`, `proximalOp_quadLoss`, `fistaT`, `fistaAlpha`, `tendsto_fistaAlpha_one`, `fistaX`, `alphaPnpFistaX`, `pnpFistaX`, `alphaRedApgX`, `redApgX`, `existsUnique_convergesLinearlyTo_alphaPnpFista_of_mem_Ioo`, `existsUnique_convergesLinearlyTo_alphaRedApg` |
| §3.2 Corollary 3.6; §3.3 Nonsymmetric extension (Eqs. (3.9)–(3.11)), Corollary 3.7, & 4-pixel benchmark | `Papers/arxiv_2411_10808/Convergence.lean` | `existsUnique_convergesLinearlyTo_pnpFista_dsgNlm`, `existsUnique_convergesLinearlyTo_redApg_dsgNlm`, `weightedInner`, `weightedInner_nlmDegreeMatrix_nlmDenoiser_selfAdjoint`, `weightedGradient`, `weightedGradient_quadLoss`, `scaledPnpFistaX`, `existsUnique_convergesLinearlyTo_scaledPnpFista`, `scaledGramMaxEigenvalue_le_gramMaxEigenvalue`, `intendedDomain_nonvacuity_benchmark4` |
