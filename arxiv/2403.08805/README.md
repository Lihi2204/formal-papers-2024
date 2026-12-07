# Properties of Shannon and Rényi Entropies of the Poisson Distribution

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical properties of the Shannon and Rényi entropies of the
Poisson distribution as functions of the intensity parameter $\lambda > 0$.

## Source & Attribution

- **Title**: *Properties of Shannon and Rényi entropies of the Poisson distribution as the functions
  of intensity parameter*
- **Author(s)**: Volodymyr Braiman, Anatoliy Malyarenko, Yuliya Mishura, and Yevheniia Anastasiia
  Rudyk
- **Copyright**: Copyright © 2024 Volodymyr Braiman, Anatoliy Malyarenko, Yuliya Mishura,
  Yevheniia Anastasiia Rudyk (retained under CC BY 4.0).
- **Source**: [arXiv:2403.08805](https://arxiv.org/abs/2403.08805) (`arXiv:2403.08805v1`, submitted
  2024-02-06; compiled TeX source `Poisson.tex`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legalcode:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: The original paper is provided as-is without warranties of any
  kind (see Section 5 of CC BY 4.0 at
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2403_08805.lean`,
  the modules under `Papers/arxiv_2403_08805/`, the supporting decreasing-rearrangement module
  `PaperLib/Order/Monotone/DecreasingRearrangement.lean`, and `README.md`) is an
  AI-generated mathematical formalization adapted from the source preprint `arXiv:2403.08805v1`. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, lemmas, and theorems in Sections 2–4 and Appendix A of
`arXiv:2403.08805v1` inside `namespace Papers.arxiv_2403_08805`, proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no custom axioms:

1. **Poisson weights, Shannon entropy, and Rényi entropy** (`PoissonEntropy.lean`): defines the
   Poisson weights $p_k(\lambda) = e^{-\lambda} \lambda^k / k!$, `poissonPMF`, the Shannon entropy
   $H_S(\lambda)$ and its series identity (Eq. (1)), the power-sum function $\psi(\alpha, \lambda)$
   (Eq. (4)), the Rényi entropy $H_R^\alpha(\lambda)$ (Eq. (3)), bridges to
   `ProbabilityTheory.poissonMeasure`, `InformationTheory.shannonEntropy`,
   `InformationTheory.pmfShannonEntropy`, and `InformationTheory.pmfRenyiEntropy`, and the limit
   $\lim_{\alpha \to 1} H_R^\alpha(\lambda) = H_S(\lambda)$.
2. **Derivatives and strict concavity of Shannon entropy** (`ShannonDerivatives.lean`):
   establishes termwise differentiation for $H_S'(\lambda)$ (Eq. (2)) and $H_S''(\lambda) < 0$ on
   $(0, \infty)$ and proves the strict concavity part of Section 2, Theorem 1.
3. **Asymptotic bound and strict monotonicity of Shannon entropy** (`ShannonMonotonicity.lean`):
   proves the asymptotic lower bound $\liminf_{\lambda \to \infty} e^{-\lambda} (\log
   \lambda)^{-1} \sum_{k=1}^\infty \frac{\lambda^k \log(k+1)}{k!} \ge 1$ (Appendix A, Lemma 3) and
   completes Section 2, Theorem 1 (positivity of $H_S'(\lambda)$ and strict increase of
   $H_S(\lambda)$ on $(0, \infty)$, together with strict monotonicity for `pmfShannonEntropy` and
   `shannonEntropy`).
4. **Karamata's inequality and decreasing-rearrangement partial sums** (`PoissonPartialSums.lean`):
   proves Appendix A, Lemma 4 (Karamata's inequality for antitone tuples), constructs the
   decreasing rearrangement $\{q_k(\lambda)\}_{k \ge 0}$ via `Sequence.decRearr`
   (`PaperLib/Order/Monotone/DecreasingRearrangement.lean`), and establishes Section 3, Lemma 1
   (strict decrease of partial sums $S_n(\lambda) = \sum_{k=0}^n q_k(\lambda)$ on $(0, \infty)$).
5. **Strict monotonicity of Rényi entropy** (`RenyiMonotonicity.lean`): proves Section 3, Theorem 2:
   $\psi(\alpha, \lambda)$ strictly increases on $(0, \infty)$ for $0 < \alpha < 1$ and strictly
   decreases on $(0, \infty)$ for $\alpha > 1$, so $H_R^\alpha(\lambda)$ strictly increases in
   $\lambda \in (0, \infty)$ for all $\alpha > 0$, $\alpha \ne 1$.
6. **By-product series inequalities** (`ByproductInequalities.lean`): differentiates $\psi(\alpha,
   \lambda)$ term by term in $\lambda > 0$ to obtain $\psi'_\lambda(\alpha, \lambda) = \alpha
   e^{-\alpha\lambda} R(\alpha, \lambda)$, verifies $R(1, \lambda) = 0$, deduces $R(\alpha,
   \lambda) \ge 0$ for $0 < \alpha < 1$ and $R(\alpha, \lambda) \le 0$ for $\alpha > 1$ from
   Theorem 2, and establishes Section 4, Lemma 2 (Eqs. (8) and (9)) along with termwise
   non-comparability (Section 4, Remark 1).

Section 5 of the preprint consists solely of numerical plots and 3D surfaces illustrating Theorem 2
and Lemma 2 and introduces no additional formal statements.

## Module Correspondence

| Source Section / Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Decreasing rearrangement $\{q_k\}$ | `PaperLib.Order.Monotone.DecreasingRearrangement` | `Sequence.decPerm`, `Sequence.decRearr`, `Sequence.decRearr_antitone`, `Sequence.sum_le_sum_range_decRearr`, `Sequence.tsum_comp_decRearr` |
| Section 2 (Eq. (1)), Section 3 (Eqs. (3)–(4)), Section 4 ($R$) | `Papers.arxiv_2403_08805.PoissonEntropy` | `poissonWeight`, `poissonPMF`, `poissonShannonEntropy`, `poissonPsi`, `poissonRenyiEntropy`, `tendsto_poissonRenyiEntropy_one`, `poissonRemainder` |
| Section 2 (Eq. (2), $H_S'' < 0$, Theorem 1 concavity) | `Papers.arxiv_2403_08805.ShannonDerivatives` | `hasDerivAt_poissonShannonEntropy`, `deriv_poissonShannonEntropy_eq_pnat`, `deriv_deriv_poissonShannonEntropy_neg`, `strictConcaveOn_poissonShannonEntropy` |
| Appendix A Lemma 3, Section 2 Theorem 1 monotonicity | `Papers.arxiv_2403_08805.ShannonMonotonicity` | `tsum_sub_sq_mul_poissonWeight`, `liminf_exp_neg_mul_inv_log_tsum_log_succ_ge_one`, `deriv_poissonShannonEntropy_pos`, `strictMonoOn_poissonShannonEntropy` |
| Appendix A Lemma 4, Section 3 Lemma 1 | `Papers.arxiv_2403_08805.PoissonPartialSums` | `karamata_convex`, `karamata_concave`, `poissonDecRearr`, `strictAntiOn_poissonPartialSum` |
| Section 3 Theorem 2 | `Papers.arxiv_2403_08805.RenyiMonotonicity` | `strictMonoOn_poissonPsi`, `strictAntiOn_poissonPsi`, `strictMonoOn_poissonRenyiEntropy`, `strictMono_pmfRenyiEntropy_poissonPMF` |
| Section 4 ($\psi'_\lambda$, $R(1, \lambda) = 0$, Lemma 2, Remark 1) | `Papers.arxiv_2403_08805.ByproductInequalities` | `hasDerivAt_poissonPsi`, `poissonRemainder_one`, `poissonRemainder_nonneg_of_lt_one`, `poissonRemainder_nonpos_of_one_lt`, `byproduct_ineq_of_lt_one`, `byproduct_ineq_of_one_lt` |
| Umbrella export | `Papers.arxiv_2403_08805` | Re-exports all six paper modules |

## Formalization Notes

- **Appendix lemma numbering**: In the compiled PDF of `arXiv:2403.08805v1` (`Poisson.tex`), the
  global `lemma` counter continues into Appendix A, so the two appendix lemmas compile as **Lemma 3**
  and **Lemma 4** (referred to informally in the body text of Sections 2 and 3 as "Lemma A.1" and
  "Lemma A.2"). This documentation uses the compiled numbers Lemma 3 and Lemma 4 throughout.

## Verification

From the repository root:

```bash
lake build
lake exe axioms --module Papers.arxiv_2403_08805
```
