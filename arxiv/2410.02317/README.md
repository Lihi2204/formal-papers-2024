# Polynomial Approximation of Noisy Functions (`arXiv:2410.02317v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Takeru Matsuda and Yuji Nakatsukasa, *"Polynomial approximation of noisy
functions"* (`arXiv:2410.02317v3`).

All definitions and theorems are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`s and no custom axioms or external axiomatized theorems.

## Source & Attribution

- **Title**: *Polynomial approximation of noisy functions*
- **Author(s)**: Takeru Matsuda, Yuji Nakatsukasa
- **Copyright**: Copyright © 2025 Takeru Matsuda, Yuji Nakatsukasa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.02317 (`arXiv:2410.02317v3`); DOI: https://doi.org/10.1007/s00211-025-01485-4; *Numerische Mathematik* (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical construction, lemma, and theorem in Sections 2–4 of
`noisy_chebfun_arxiv_v2.tex` is formalized in Lean 4 on canonical
`Mathlib`, `TauCeti`, and `PaperLib` types (`Polynomial`, `Matrix`, `EuclideanSpace`,
`Lagrange.lebesgueConstant`, `ProbabilityTheory.HasSubgaussianMGF`,
`ProbabilityTheory.HasSubexponentialParamMGF`).

Notable details of the source alignment:

- **Missing ancillary MATLAB file (`noisy_chebfun_arxiv_v2.tex:490`)**: The source includes
  `\verbatiminput{MallowsCp.m}`, which is absent from the arXiv source archive. Algorithm 2.1
  (`alg:noisy_interp`, `noisyChebtruncDegree`, `noisyChebtruncAlg`) and the simplified $O(N)$
  criterion (`Cpdefsimple`, `chebyshevMallowsCp`) are formalized directly from the mathematical
  equations in Sections 2.2–2.3.
- **Unbound threshold parameter in Theorem 4.4 (`thm:infnorm2`,
  `noisy_chebfun_arxiv_v2.tex:762-778`)**: Theorem 4.4 bounds the uniform error
  $\|p_n - f\|_\infty$ while displaying $t_* = \frac{\|\mathbf{s}(x)\|_2^2}{2 \max_i |s_i(x)|}
  \sqrt{\frac{N}{n+1}}$ with an unbound point $x$. Following the paper's reduction to the $(n+1)$
  Chebyshev–Lobatto evaluation nodes $y_k = \cos(k\pi/n)$, `Concentration.lean` formalizes both
  nodal-extremum regimes (`uniform_concentration_subexponential_of_le` for $0 \le t \le
  \min_k t_*(y_k)$ and `uniform_concentration_subexponential_of_gt` for $t > \max_k t_*(y_k)$),
  their interval-wide hypotheses over $[-1, 1]$ (`_of_forall_le`, `_of_forall_gt`), and the
  unified all-$t \ge 0$ tail bound `uniform_concentration_subexponential` with $\min(t^2, t)$.
- **Numerical experiments & discussion (Sections 5–6, `noisy_chebfun_arxiv_v2.tex:800-935`)**:
  Section 5 reports empirical MATLAB/Chebfun plots (`fig:coeffs0`, `fig:rungedeg`, `fig:runge2`,
  `fig:abs3deg`, `fig:spectral`, `fig:concent-hist`) and Section 6 discusses open directions;
  neither contains formal theorems.

## Formalization Notes

None.

## Module Map

### Paper Modules (`Papers.arxiv_2410_02317`)

- `Papers/arxiv_2410_02317.lean`: Root export module.
- `Papers/arxiv_2410_02317/WeightedLeastSquares.lean`: Section 2 weighted least-squares
  equivalence (`lem:equiv`), generalized Mallows' $C_p$ unbiasedness (`lem_Cp`), simplified $O(N)$
  coefficient-tail formulas (`Cpdef`, `Cpdefsimple`, $\hat{\sigma}^2$), and Algorithm 2.1
  (`NoisyChebtrunc`).
- `Papers/arxiv_2410_02317/VarianceAndBias.lean`: Section 3 unweighted least-squares smoother and
  Christoffel variance bounds (`eq:px`, `eq:varexact`, `eq:vars`), Chebyshev–Lobatto smoother
  $\ell_2$ and $L^\infty$ norm bounds (`norm_s`), variance bound (`eq:varsD`), MSE bias–variance
  decomposition, and uniform bias bound (`eq:bias`).
- `Papers/arxiv_2410_02317/Concentration.lean`: Section 4 pointwise and uniform ($L^\infty$)
  concentration bounds under independent sub-Gaussian (`thm:point`, `thm:infnorm`) and
  two-parameter sub-exponential (`thm:point2`, `thm:infnorm2`) noise via the Chebyshev–Lobatto
  Lebesgue constant (`ineq1`, `eq:deflebesgue`, `ineq2`), plus non-vacuity Gaussian and Laplace
  noise witnesses.

### Reusable `PaperLib` Modules

- `PaperLib/NumericalAnalysis/Approximation/ChebyshevLobatto.lean`: Discrete
  Chebyshev–Lobatto orthogonality, interpolant recovery, and the sharp Rivlin–Ehlich–Zeller
  Chebyshev–Lobatto Lebesgue constant bound.
- `PaperLib/Probability/Concentration/SubexponentialParam.lean`: Two-parameter $(\nu, \alpha)$
  sub-exponential MGF calculus and Bernstein-type concentration inequalities, plus a Laplace
  distribution bridge.
- `PaperLib/Statistics/LinearModel/MallowsCp.lean`: Unbiasedness of generalized weighted
  Mallows' $C_p$ for linear estimators under quadratic loss.
