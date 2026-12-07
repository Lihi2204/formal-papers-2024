# arXiv:2404.16881 — On uncertainty-penalized Bayesian information criterion

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: Pongpisit Thanasutives and Ken-ichi Fukui, *On uncertainty-penalized Bayesian information criterion*, `arXiv:2404.16881v1` (`main.tex`).

- **Section 2 (Linear dependence of $\tilde{A}$)**: In Section 2, the source prose states *"Since we do not assume $\tilde{A}$ to be linearly dependent"* when introducing the identical-column block $\tilde{A} = (\epsilon/(U_\xi+1), \dots, \epsilon/(U_\xi+1))$, where *"linearly independent"* is intended. In `Papers/arxiv_2404_16881/OverparamEquivalence.lean`, `overparamBlock_not_linearIndependent` confirms that for $u \ge 1$ the columns of $\tilde{A}$ are identical and hence linearly dependent, so linear independence is not needed for the UBIC–BIC equivalence.

## Source & Attribution

- **Title**: *On uncertainty-penalized Bayesian information criterion*
- **Author(s)**: Pongpisit Thanasutives, Ken-ichi Fukui
- **Copyright**: Copyright © 2024 Pongpisit Thanasutives, Ken-ichi Fukui (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.16881 (`arXiv:2404.16881v1`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This directory formalizes the mathematical definitions, overparameterized regression construction,
UBIC–BIC equivalence proof, asymptotic analysis, and ICOMP formulation from `arXiv:2404.16881v1`
(`main.tex`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero custom axioms and zero `sorry`s.

### Scope Notes

- **Likelihood & carriers**: The paper's regression likelihood $\mathcal{L}(\Phi, \xi)$ is
  formalized concretely on `Mathlib` matrices/vectors and `PaperLib`'s
  `ProbabilityTheory.olsObjective` using `ProbabilityTheory.gaussianPDFReal` (both fixed-variance
  `gaussianRegLogLik` and variance-profiled `profileGaussianLogLik`, with a proof of global variance
  MLE optimality `isMaxOn_gaussianRegLogLik_variance`), together with active-subspace maximum
  likelihood (`subspaceProfileLogLik`) and arbitrary prediction-factored log-likelihood functionals.
- **Rounding & intercept formalization**: Exact equality $\mathrm{UBIC}_{\Phi'}(\xi', u) =
  \mathrm{BIC}_{\tilde{\Phi}}(\hat{\xi})$ holds for integer uncertainty $u = \lfloor U \rceil$
  (`roundedU U`, following Section 2's explicit reassignment $\mathrm{U}_\xi \leftarrow \lfloor
  \mathrm{U}_\xi \rceil$). For unrounded real $U \ge 1$, `modelUbic_sub_modelBic_unrounded_eq`
  records the exact discrepancy $(U - \lfloor U \rceil)\log N$ (bounded by $\frac{1}{2}|\log N|$)
  and `tendsto_ubic_sub_bic_div_atTop_unrounded` proves per-sample convergence to $0$ as $N \to
  \infty$. Both the general intercept column $\Phi' = (\Phi \mid \epsilon)$ (`phiPrime`) and the
  all-ones intercept column $\Phi' = (\Phi \mid \mathbf{1})$ with nonzero scalar intercept
  (`phiPrimeConst`) are formalized. In Section 2, the prose remark *"Since we do not assume
  $\tilde{A}$ to be linearly dependent"* is intended as *"linearly independent"*;
  `overparamBlock_not_linearIndependent` verifies that the columns of $\tilde{A}$ are indeed
  linearly dependent for $u \ge 1$.
- **Section 3 (ICOMP & empirical Burgers' PDE experiment)**: `Criteria.lean` formalizes Bozdogan's
  maximal information complexity $C_1(F)$ (`bozdoganComplexity`, proved nonnegative and
  positive-scale invariant on `Matrix.PosDef`), `icomp`, `relativeIcomp`, and the monotone-complexity
  selection threshold (`modelIcomp_lt_iff_threshold`). The Burgers' PDE numerical plots in Figures 1
  and 2 (`Figure/icomp_comparison.pdf`, `Figure/ifim.pdf`) are empirical illustrations in the
  source preprint and are not numerically reproduced in Lean.

## Module Map

- [Papers/arxiv_2404_16881.lean](Papers/arxiv_2404_16881/): Top-level module re-exporting all
  definitions and theorems for `arXiv:2404.16881v1`.
- [Criteria.lean](Papers/arxiv_2404_16881/Criteria.lean): Support size $\|\xi\|_0$, Gaussian linear regression likelihood
  and variance-profiled MLE optimality, `bic`, `ubic`, `bozdoganComplexity`, `icomp`,
  `relativeIcomp`, and the monotone-complexity threshold.
- [OverparamEquivalence.lean](Papers/arxiv_2404_16881/OverparamEquivalence.lean): Intercept absorption (`phiPrime`,
  `phiPrimeConst`), overparameterized design block (`overparamBlock`, `phiTilde`, `xiHat`),
  active-subspace prediction invariance, $\mathrm{UBIC}_{\Phi'}(\xi', u) =
  \mathrm{BIC}_{\tilde{\Phi}}(\hat{\xi})$ equivalence theorems, rounding discrepancy, $N \to
  \infty$ asymptotic indifference, and the non-degenerate `Fin 4` × `Fin 2` witness.
- `## Formalization Notes`: Notes on source conventions and minor prose clarifications.
