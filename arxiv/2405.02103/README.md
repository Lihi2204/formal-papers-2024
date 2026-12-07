# Spectral Density of Complex Eigenvalues and Associated Mean Eigenvector Self-Overlaps at the Edge of Elliptic Ginibre Ensembles

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2405.02103v2` by Mark J. Crumpton and Tim R. Würfel, establishing the strong non-Hermiticity (SNH) and weak non-Hermiticity (WNH) edge scaling limits for the complex eigenvalue spectral density and associated mean eigenvector self-overlaps in the complex (`eGinUE`) and real (`eGinOE`) elliptic Ginibre ensembles.

## Formalization Notes

This document records verified mathematical discrepancies found in the compiled LaTeX source of Mark J. Crumpton and Tim R. Würfel, *Spectral density of complex eigenvalues and associated mean eigenvector self-overlaps at the edge of elliptic Ginibre ensembles*, `arXiv:2405.02103v2`.

### 1. Missing absolute value on $\operatorname{Im}(z)$ in Eq. (2.4) (`main.tex:192`)

- **Location**: Eq. (2.4) (`main.tex:192`) in `arXiv:2405.02103v2`.
- **Printed statement**:
  $$\rho_N^{(\mathrm{eGinOE},c)}(z) = \sqrt{\frac{2}{\pi}}\frac{\operatorname{Im}(z)}{1+\tau} \exp\!\left\{\frac{\operatorname{Im}(z)^2 - \operatorname{Re}(z)^2}{1+\tau}\right\} \operatorname{erfc}\!\left(\sqrt{\frac{2}{1-\tau^2}}|\operatorname{Im}(z)|\right) P_{N-2}.$$
- **Note**: The prefactor contains $\operatorname{Im}(z)$ instead of $|\operatorname{Im}(z)|$ (even though the argument of $\operatorname{erfc}$ already uses $|\operatorname{Im}(z)|$). Since $P_{N-2}(z, \tau) > 0$ for all $N \ge 2$, $\tau \in [0, 1)$, and $z \in \mathbb{C}$, the literal right-hand side is strictly negative whenever $\operatorname{Im}(z) < 0$. Consequently, in the strong non-Hermiticity edge scaling (Eq. (2.13)) with $\sin\theta < 0$ (which satisfies the standing hypothesis $|\sin\theta| \sim O(1)$ of Proposition 2.2), the literal formula converges to $-\rho_{\mathrm{SNH,edge}}^{(\mathrm{eGinOE},c)}(\eta) < 0$ rather than $+\rho_{\mathrm{SNH,edge}}^{(\mathrm{eGinOE},c)}(\eta)$, contradicting Proposition 2.2 (Eq. (2.15)) on the lower half of the elliptic droplet.
- **Formalized counterexamples (proved under standard Lean axioms)**:
  - `Papers.arxiv_2405_02103.rhoEGinOELiteral_neg_of_im_neg` (`AiryIdentities.lean`): for all $N \ge 2$, $\tau \in [0, 1)$, and $z \in \mathbb{C}$ with $\operatorname{Im}(z) < 0$, `rhoEGinOELiteral N τ z < 0`.
  - `Papers.arxiv_2405_02103.rhoEGinOELiteral_neg_at_neg_I` (`AiryIdentities.lean`): explicit witness `rhoEGinOELiteral 2 0 (-Complex.I) < 0`.
  - `Papers.arxiv_2405_02103.prop_rho_eGinOELiteral_SNH_edge_of_sin_neg` (`StrongNonHermiticity.lean`): for all $\tau \in [0, 1)$, $\eta \in \mathbb{R}$, and $\theta$ with $\sin\theta < 0$, the SNH edge limit of `rhoEGinOELiteral` equals `-rhoSNHEdge τ η < 0`.
- **Formalization**: Replace the leading factor $\operatorname{Im}(z)$ with $|\operatorname{Im}(z)|$ in `prefactorRhoOE` and `rhoEGinOE` (`Defs.lean`). The repaired density is non-negative and conjugation-symmetric across $\mathbb{C}$, agrees identically with literal Eq. (2.4) whenever $\operatorname{Im}(z) \ge 0$ (`rhoEGinOELiteral_eq_of_nonneg`), and satisfies Proposition 2.2 (Eq. (2.15)) and Corollary 2.4 (Eq. (2.19)) for all angles with $\sin\theta \ne 0$, as well as Proposition 2.6 (Eq. (2.24)) and Theorem 2.9 (Eq. (2.27)) for $y > 0$.

## Source & Attribution

- **Title**: *Spectral density of complex eigenvalues and associated mean eigenvector self-overlaps at the edge of elliptic Ginibre ensembles*
- **Author(s)**: Mark J. Crumpton, Tim R. Würfel
- **Copyright**: Copyright © 2024 Mark J. Crumpton, Tim R. Würfel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.02103 (`arXiv:2405.02103v2`); arXiv math-ph (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Starting Finite-$N$ Formulas**: As in Section 2.1 of the paper, the asymptotic analysis begins from the explicit finite-$N$ formulas for the complex eigenvalue densities $\rho_N^{(\mathrm{eGinUE},c)}$ and $\rho_N^{(\mathrm{eGinOE},c)}$ (Eqs. (2.3)–(2.5)) and mean eigenvector self-overlaps $\mathcal{O}_N^{(\mathrm{eGinUE},c)}$ and $\mathcal{O}_N^{(\mathrm{eGinOE},c)}$ (Eqs. (2.7)–(2.10)), together with the definitions of the bi-orthogonal overlap matrix (Eq. (1.2)) and elliptic Ginibre matrix densities (Eqs. (2.1)–(2.2)).
- **Formalization Note**: Eq. (2.4) in `arXiv:2405.02103v2` (`main.tex:192`) writes $\operatorname{Im}(z)$ rather than $|\operatorname{Im}(z)|$ in front of $\operatorname{erfc}(\sqrt{2/(1-\tau^2)}|\operatorname{Im}(z)|)$, which makes the literal expression strictly negative on the lower half-plane $\operatorname{Im}(z) < 0$ and causes its SNH edge limit to negate when $\sin\theta < 0$. We formalize both the repaired non-negative density (`rhoEGinOE`, agreeing identically with literal Eq. (2.4) for $\operatorname{Im}(z) \ge 0$) and counterexamples for the literal formula (`rhoEGinOELiteral_neg_of_im_neg`, `rhoEGinOELiteral_neg_at_neg_I`, `prop_rho_eGinOELiteral_SNH_edge_of_sin_neg`); see `## Formalization Notes`.
- **Non-formalized Content**: Numerical simulation histograms and plots (Figures 1–5), plotting normalizations (Eqs. (2.16) and (2.25)), and the informal open-problems discussion in Section 2.3 are not formalized.

## Module Structure

All declarations live in `namespace Papers.arxiv_2405_02103` and are re-exported by `Papers/arxiv_2405_02103.lean`.

| Module | Contents |
|:--- |:--- |
| `Defs.lean` | Bi-orthogonal overlap matrix (`biorthogonalOverlap`, Eq. (1.2)); `eGinUE` and `eGinOE` matrix JPDFs (Eqs. (2.1)–(2.2)); scaled probabilists' Hermite polynomials `scaledHermite`; finite-$N$ densities and self-overlaps (`rhoEGinUE`, `rhoEGinOE`, `rhoEGinOELiteral`, `overlapEGinUE`, `overlapEGinOE`, `auxPN`, `auxRN`, `auxTN`, Eqs. (2.3)–(2.10)) and exact Abel-summation identities; SNH/WNH edge scalings and limiting functions (Eqs. (2.11)–(2.27)). |
| `ComplexMehler.lean` | Gaussian integral representation of `scaledHermite` (Eq. (2.6)); complex Mehler identity; discrete probability distribution `snhProbMass` with exact moment generating function, characteristic function, and Chernoff tail bound. |
| `AiryIdentities.lean` | Airy ODE and integrability on $(0, \infty)$; Wronskian identity $\int_0^\infty (\mathrm{Ai}'(x+t)^2 - \mathrm{Ai}(x+t)\mathrm{Ai}''(x+t))\,dt = \int_0^\infty t\,\mathrm{Ai}(x+t)^2\,dt$; `erfc` tail asymptotics and shifted integral identity (Eq. (3.16)); Corollary 2.4 algebraic ratio (`weightedCondOverlapSNHEdge_eq_ratio`); Remark 2.5 ($\tau = 0$ reduction); strict inequality $1 < \mathbb{E}_{\mathrm{WNH,edge}}^{(\mathrm{eGinOE},c)}$; literal Eq. (2.4) counterexamples (`rhoEGinOELiteral_neg_of_im_neg`, `rhoEGinOELiteral_neg_at_neg_I`). |
| `ComplexHermiteEdge.lean` | Complex shifted Fourier integral representation for probabilists' Hermite polynomials (Eq. (3.1)); pointwise Airy scaling limit (`tendsto_wnhTerm_pointwise`) and uniform compact bound (`exists_wnhTerm_le_on_compact`) for the WNH edge summands `wnhTerm`. |
| `StrongNonHermiticityCLT.lean` | Central limit theorem via Lévy continuity (`tendsto_of_tendsto_charFun`) and uniform exponential Chernoff tail bound for the SNH edge probability distribution `snhProbMass`. |
| `StrongNonHermiticity.lean` | SNH edge limits: Proposition 2.2 (`prop_rho_eGinUE_SNH_edge`, `prop_rho_eGinOE_SNH_edge`, plus `prop_rho_eGinOELiteral_SNH_edge_of_sin_neg`), Theorem 2.3 (`thm_overlap_eGinUE_SNH_edge`, `thm_overlap_eGinOE_SNH_edge`), and Corollary 2.4 (`cor_weightedCondOverlap_eGinUE_SNH_edge`, `cor_weightedCondOverlap_eGinOE_SNH_edge`). |
| `WeakNonHermiticityMoments.lean` | Uniform WNH Chernoff right-tail bound, uniform second-moment bound (`exists_wnh_moment2_le`), and dominated-convergence limits of the zeroth and first WNH discrete moments (`tendsto_wnh_moment0`, `tendsto_wnh_moment1`). |
| `WeakNonHermiticity.lean` | WNH edge limits: Eq. (2.22) (`tendsto_rho_eGinUE_WNH_edge`), Proposition 2.6 (`prop_rho_eGinOE_WNH_edge`), Remark 2.7 (`rem_condOverlap_eGinUE_WNH_edge_tendsto_one`), Theorem 2.8 (`thm_shiftedCondOverlap_eGinUE_WNH_edge`), Theorem 2.9 (`thm_condOverlap_eGinOE_WNH_edge`), and Remark 2.10 (`rem_WNH_nonuniversality_condOverlap`). |

## Main Results Correspondence

| Paper Result (`arXiv:2405.02103v2`) | Lean Declaration (`Papers.arxiv_2405_02103.*`) |
|:--- |:--- |
| Proposition 2.2, Eq. (2.14) (`eGinUE` SNH edge density) | `prop_rho_eGinUE_SNH_edge` |
| Proposition 2.2, Eq. (2.15) (`eGinOE` SNH edge density) | `prop_rho_eGinOE_SNH_edge` |
| Theorem 2.3, Eq. (2.17) (`eGinUE` SNH edge self-overlap) | `thm_overlap_eGinUE_SNH_edge` |
| Theorem 2.3, Eq. (2.18) (`eGinOE` SNH edge self-overlap) | `thm_overlap_eGinOE_SNH_edge` |
| Corollary 2.4, Eq. (2.19) (SNH weighted conditional self-overlap) | `cor_weightedCondOverlap_eGinUE_SNH_edge`, `cor_weightedCondOverlap_eGinOE_SNH_edge` |
| Remark 2.5 ($\tau = 0$ classical Ginibre specialization) | `rhoSNHEdge_zero_tau`, `overlapSNHEdge_zero_tau` |
| Eq. (2.22) (`eGinUE` WNH edge density) | `tendsto_rho_eGinUE_WNH_edge` |
| Proposition 2.6, Eq. (2.24) (`eGinOE` WNH edge density) | `prop_rho_eGinOE_WNH_edge` |
| Remark 2.7 (`eGinUE` WNH conditional self-overlap $\to 1$) | `rem_condOverlap_eGinUE_WNH_edge_tendsto_one` |
| Theorem 2.8, Eq. (2.26) (`eGinUE` WNH shifted conditional self-overlap) | `thm_shiftedCondOverlap_eGinUE_WNH_edge` |
| Theorem 2.9, Eq. (2.27) (`eGinOE` WNH conditional self-overlap) | `thm_condOverlap_eGinOE_WNH_edge` |
| Remark 2.10 (WNH non-universality) | `rem_WNH_nonuniversality_condOverlap` |
