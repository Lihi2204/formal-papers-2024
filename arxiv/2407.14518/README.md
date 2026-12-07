# Accurate Analysis of Sparse Random Projections (`arXiv:2407.14518v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Maciej Skórski's paper *"Accurate Analysis of Sparse Random Projections"* (TeX title: *"Modern Analysis of Sparse Random Projections"*), `arXiv:2407.14518v1`, verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

1. **Upper-tail domain condition in Lemma 2 (`\label{lemma:poiss}`, `main.tex`, Section 2, lines 191–194 of `arXiv:2407.14518v1`)**:
   - **Compiled source statement**: Lemma 2 states that for all $\lambda > 0$ and $\varepsilon > 0$,
     $$\mathbf{P}\{\mathsf{Poiss}(\lambda) \ge \varepsilon\} \le \mathrm{e}^{-\lambda}\left(\frac{\mathrm{e}\lambda}{\varepsilon}\right)^{\varepsilon}.$$
   - **Note**: In the Cramér–Chernoff derivation $\mathbf{P}\{X \ge \varepsilon\} \le \mathrm{e}^{-t\varepsilon}\mathbf{E}[\mathrm{e}^{tX}]$ with $t = \log(\varepsilon/\lambda)$, non-negativity of the tilt ($t \ge 0$) requires $\varepsilon \ge \lambda$. When $0 < \varepsilon < \lambda$, the optimal tilt $\log(\varepsilon/\lambda)$ is negative and bounds the lower tail $\mathbf{P}\{\mathsf{Poiss}(\lambda) \le \varepsilon\}$ rather than the upper tail. For instance, at $\lambda = 2$ and $\varepsilon = 1$,
     $$\mathbf{P}\{\mathsf{Poiss}(2) \ge 1\} = 1 - \mathrm{e}^{-2} \approx 0.8647 > 2\mathrm{e}^{-1} = \mathrm{e}^{-2}\left(\frac{2\mathrm{e}}{1}\right)^{1} \approx 0.7358.$$
   - **Impact on the paper's proof**: In Section 3.3 (`main.tex`, line 287), the lemma is applied with $\lambda = 2tr$ and $\varepsilon = r$ for $0 < t < \frac{1}{2}$, where $\lambda = 2tr < r = \varepsilon$, so the condition $\varepsilon \ge \lambda$ holds wherever it is used and Theorem 1 holds unconditionally as stated.
   - **Formalization**:
     - Counterexample (`Papers/arxiv_2407_14518/BennettPoisson.lean`): `Papers.arxiv_2407_14518.poissonMeasure_real_ge_counterexample` proves that at $\lambda = 2$ and $\varepsilon = 1$,
       $$\mathrm{e}^{-2}\left(\frac{2\mathrm{e}}{1}\right)^{1} < \mathbf{P}\{\mathsf{Poiss}(2) \ge 1\}.$$
     - Amended bound (`Papers/arxiv_2407_14518/BennettPoisson.lean`): `Papers.arxiv_2407_14518.poissonMeasure_real_ge_le` proves
       $$\mathbf{P}\{\mathsf{Poiss}(\lambda) \ge \varepsilon\} \le \mathrm{e}^{-\lambda}\left(\frac{\mathrm{e}\lambda}{\varepsilon}\right)^{\varepsilon}$$
       for all $0 < \lambda \le \varepsilon$, together with its specialization `Papers.arxiv_2407_14518.poissonMeasure_real_ge_le_of_lt_half` at $\lambda = 2tr, \varepsilon = r$ for $0 < t < \frac{1}{2}$ and $r > 0$.

2. **Notation notes in compiled formulas (`arXiv:2407.14518v1`)**:
   - **Algorithm 1 (`\label{alg:main}`, `main.tex`, lines 124–139) and Theorem 1 (`\label{thm:main}`, `main.tex`, line 109)**: Theorem 1 refers to a "$p = \frac{s}{m}$ fraction of non-zero elements in each row", while the Algorithm 1 pseudocode header outputs an $m \times n$ matrix $A$ with sparsity parameter $s$ and the loop text writes $i \in \{1 \ldots m\}$ for columns of length $n$. Section 3.1 (`main.tex`, lines 203–212) specifies $B = A^T A - I$ with $s$ nonzero entries of $\pm 1/\sqrt{s}$ in each of the $n$ columns (so each column has nonzero fraction $p = s/m$, and each entry is nonzero with probability $p$) and $B = \sum_{k=1}^m B_k$ over the $m$ rows; the formalization (`sparseJLTMatrix` in `Papers/arxiv_2407_14518/SparseMatrixModel.lean`) uses $m \times n$ matrices with $s$ nonzero entries in each column $j \in \{1, \ldots, n\}$.
   - **Equation (9) (`\label{eq:MGF_bound}`, `main.tex`, line 231)**: The middle expression uses $|t|$ in $\mathbf{E}\mathrm{e}^{|t| \sum_k x^T B'_k x}$ while the right-hand side writes $t \cdot \frac{Z_1 + \cdots + Z_m}{s}$; using $|t|$ on the right-hand side (`mgf_quadraticForm_le_surrogate_pow` in `Papers/arxiv_2407_14518/Majorization.lean`) preserves validity for both $t \ge 0$ and $t < 0$ (as used for the two-sided tail bound in `main.tex`, line 351).

## Source & Attribution

- **Title**: *Accurate Analysis of Sparse Random Projections* (TeX title: *Modern Analysis of Sparse Random Projections*)
- **Author(s)**: Maciej Skórski
- **Copyright**: `\Copyright{Maciej Skorski}` (`Copyright © 2024 Maciej Skórski`)
- **Source**: https://arxiv.org/abs/2407.14518 (`arXiv:2407.14518v1`); arXiv `cs.DS` / `math.ST` / `stat.TH` (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Summary

This formalization covers every mathematical definition, construction, intermediate lemma, and Theorem 1 in the compiled document `main.tex` (lines 88–383, stopping at `\end{document}`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Bennett rate function, Poisson tail bound, and sub-Poisson Cramér–Chernoff method** (`Papers.arxiv_2407_14518.BennettPoisson`):
   - Defines the normalized Bennett rate function `bennettH u = ((1 + u) * log (1 + u) - u) / (u ^ 2 / 2)` and relates it to `ProbabilityTheory.bennettRate` and `ProbabilityTheory.bennettPhi`.
   - Establishes the Poisson upper-tail bound `poissonMeasure_real_ge_le` for `0 < lam ≤ eps` (repairing the missing `eps ≥ lam` hypothesis in Lemma 2, alongside the counterexample `poissonMeasure_real_ge_counterexample` at `lam = 2, eps = 1`; see `## Formalization Notes`).
   - Proves the sub-Poisson Cramér–Chernoff bound (`measureReal_ge_le_exp_neg_bennettH_of_mgf_at`, `measureReal_ge_le_exp_neg_bennettH`) and optimal tilt admissibility (`optimalTilt_pos_and_le_half_log`), as well as the numerical Poisson majorization at `K = 50` (`poissonMajorantPsi_le_bennettPhi`).
2. **Sparse Johnson–Lindenstrauss matrix model and row-surrogate space** (`Papers.arxiv_2407_14518.SparseMatrixModel`):
   - Formalizes the finite uniform probability space `SparseJLTOutcome m n s` / `sparseJLTMeasure m n s` for Algorithm 1, the `m × n` sparse projection matrix `sparseJLTMatrix s`, the linear operator `sparseJLTLinearMap s : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)`, and the exact off-diagonal quadratic form decomposition `norm_sq_sparseJLTLinearMap_sub`.
   - Constructs the independent Bernoulli–Rademacher row-surrogate product model (`RowSurrogateOutcome`, `rowSurrogateMeasure`, `iidRowSurrogateMeasure`) and proves MGF factorization (`mgf_sum_singleRowZ_div`).
3. **Step 1: I.I.D. moment and MGF majorization** (`Papers.arxiv_2407_14518.Majorization`):
   - Proves that sampling without replacement of `s`-subsets per column is dominated by independent `Bernoulli(s / m)` trials (`card_powersetCard_superset_div_le`, `integral_prod_rowSelected_le`).
   - Establishes Rademacher monomial parity cancellation and domination (`integral_prod_signedRow_eq_zero_of_odd`, `integral_prod_signedRow_nonneg`, `integral_prod_signedRow_le_surrogate`), raw moment majorization (`moment_quadraticForm_nonneg`, `moment_quadraticForm_le_surrogate`), and the MGF bound (`mgf_quadraticForm_le_surrogate_pow`).
4. **Step 2: Single-row raw moments** (`Papers.arxiv_2407_14518.SingleRowMoments`):
   - Proves central binomial and doubled multinomial bounds (`two_pow_le_centralBinom`, `multinomial_two_mul_le`) and derives the raw moment bounds for the single-row surrogate quadratic form `singleRowZ x` (`integral_singleRowZ_eq_zero`, `integral_singleRowZ_sq_le`, `integral_singleRowZ_pow_le`).
5. **Step 3: Single-row Poisson MGF majorization** (`Papers.arxiv_2407_14518.SingleRowMGF`):
   - Combines the moment series with `poissonMajorantPsi_le_bennettPhi` to prove `mgf_singleRowZ_le_one_add_psi` and `mgf_singleRowZ_le_exp_bennettPhi` at `K = 50`.
6. **Step 4 & Main Theorem** (`Papers.arxiv_2407_14518.SparseJLMain`):
   - Aggregates the single-row MGF bound (`log_mgf_sum_singleRowZ_div_le`) and derives two-sided sub-Poisson tail bounds (`sparseJLT_quadForm_ge_le`, `sparseJLT_quadForm_le_neg_le`).
   - Proves Theorem 1 both on the explicit sparse JLT space (`sparseJLT_nearly_isometric`) and in coupled existential form (`exists_sparseJLT_nearly_isometric`), together with a concrete dimensionality-reducing (`n = 200000 > m = 150000`) joint-satisfiability theorem on a non-axis-aligned vector (`sparseJLT_joint_hypotheses_inhabited`).

## Section-to-Module Map

| Compiled TeX Item (`main.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1.1, Theorem 1 | `Papers/arxiv_2407_14518/SparseJLMain.lean` | `sparseJLT_nearly_isometric`, `exists_sparseJLT_nearly_isometric`, `sparseJLT_joint_hypotheses_inhabited` |
| Section 1.1, Algorithm 1 | `Papers/arxiv_2407_14518/SparseMatrixModel.lean` | `SparseJLTOutcome`, `sparseJLTMeasure`, `sparseJLTMatrix`, `sparseJLTLinearMap` |
| Section 2, Lemma 2 | `Papers/arxiv_2407_14518/BennettPoisson.lean` | `poissonMeasure_real_ge_le`, `poissonMeasure_real_ge_le_of_lt_half`, `poissonMeasure_real_ge_counterexample` |
| Section 3.1, Step 1 | `Papers/arxiv_2407_14518/SparseMatrixModel.lean`, `Papers/arxiv_2407_14518/Majorization.lean` | `norm_sq_sparseJLTLinearMap_sub`, `integral_prod_rowSelected_le`, `moment_quadraticForm_nonneg`, `moment_quadraticForm_le_surrogate`, `mgf_quadraticForm_le_surrogate_pow` |
| Section 3.2, Step 2 | `Papers/arxiv_2407_14518/SingleRowMoments.lean` | `two_pow_le_centralBinom`, `multinomial_two_mul_le`, `integral_singleRowZ_eq_zero`, `integral_singleRowZ_sq_le`, `integral_singleRowZ_pow_le` |
| Section 3.3, Step 3 | `Papers/arxiv_2407_14518/BennettPoisson.lean`, `Papers/arxiv_2407_14518/SingleRowMGF.lean` | `poissonMajorantPsi`, `poissonMajorantPsi_le_bennettPhi`, `mgf_singleRowZ_le_one_add_psi`, `mgf_singleRowZ_le_exp_bennettPhi` |
| Section 3.4 & Appendix A | `Papers/arxiv_2407_14518/BennettPoisson.lean`, `Papers/arxiv_2407_14518/SparseJLMain.lean` | `bennettH`, `measureReal_ge_le_exp_neg_bennettH`, `optimalTilt_pos_and_le_half_log`, `log_mgf_sum_singleRowZ_div_le`, `sparseJLT_quadForm_ge_le`, `sparseJLT_quadForm_le_neg_le` |
