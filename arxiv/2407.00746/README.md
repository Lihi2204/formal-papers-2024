# Structured Sketching for Linear Systems (`arXiv:2407.00746v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the mathematical theory from Johannes J. Brust and Michael A. Saunders, *"Structured Sketching for Linear Systems"* (`arXiv:2407.00746v1`, submitted 2024-06-30; compiled source `article.tex`, manuscript revision dated 2024-06-28).

## Formalization Notes

The notes below record statement discrepancies and typographical issues identified while formalizing the compiled LaTeX source (`article.tex`, `arXiv:2407.00746v1`, submitted 2024-06-30, manuscript revision dated 2024-06-28). For each item, the Lean formalization proves both the repaired mathematical theorem and a finite-dimensional counterexample satisfying all standing assumptions of the printed text.

### Summary of Notes

| Section / Source Location (`arXiv:2407.00746v1`) | Printed Form | Amended Form | Counterexample & Repaired Lean Declarations |
|:--- |:--- |:--- |:--- |
| Sec. 1.2, weighted Kaczmarz update (`eq:kaczmarzB`, `article.tex:173–179`, `arXiv:2407.00746v1`) | Valid for any symmetric full-rank $B$ | Requires $a_{i_k*} \cdot (B^{-1} a_{i_k*}) \ne 0$ when $B$ is indefinite | [`weightedKaczmarz_indefinite_denom_zero_counterexample`](Papers/arxiv_2407_00746/Kaczmarz.lean), [`row_dotProduct_weightedKaczmarzUpdate`](Papers/arxiv_2407_00746/Kaczmarz.lean), [`weightedKaczmarzUpdate_eq_weightedMinNormSol`](Papers/arxiv_2407_00746/Kaczmarz.lean) |
| Sec. 2, saddle-point system (`eq:saddle`, `article.tex:259–261`, `arXiv:2407.00746v1`) | Unique solution whenever symmetric $B$ is nonsingular and $A^T S_k$ has full rank | Requires invertibility of the Schur complement $S_k^T A B^{-1} A^T S_k$ (automatic for SPD $B$) | [`plssSaddle_indefinite_singular_counterexample`](Papers/arxiv_2407_00746/Foundations.lean), [`isUnit_plssSaddleMatrix`](Papers/arxiv_2407_00746/Foundations.lean), [`existsUnique_plssSaddle_mulVec`](Papers/arxiv_2407_00746/Foundations.lean), [`isUnit_schur_of_posDef_fullRank`](Papers/arxiv_2407_00746/Foundations.lean) |
| Sec. 2.4, weighted update orthogonality (`eq:orthW`, `article.tex:363–366`, `arXiv:2407.00746v1`) | $p_i^T W^{-1} p_j = p_i^T B p_j = 0$ for $1 \le i \le j \le k$ | Strict index inequality $1 \le i < j \le k$ | [`plssUpdate_self_weighted_ne_zero_counterexample`](Papers/arxiv_2407_00746/Foundations.lean), [`dotProduct_plssUpdate_orthog`](Papers/arxiv_2407_00746/Foundations.lean), [`dotProduct_plssUpdate_prefixCols_orthog`](Papers/arxiv_2407_00746/Foundations.lean) |
| Sec. 2.5, short-recurrence update (`eq:pkShortW`, `article.tex:425, 440, 443`, `arXiv:2407.00746v1`) | $y_k$ in lines 425, 440 and $\gamma_{k-1} = 1 / (1 - \omega_{k-1}^2 / (\theta_{k-1} \phi_{k-1}))$ | $y_{k-1} = A^T r_{k-1}$ and $\gamma_{k-1} = (\theta_{k-1} / \omega_{k-1}) \beta_{k-1}$ as in the Section 3 notation (`eq:notation`, line 528) | [`plssRes_sec25_gamma_literal_fails_fin_two`](Papers/arxiv_2407_00746/ResidualRecurrence.lean), [`plssResGamma`](Papers/arxiv_2407_00746/ResidualRecurrence.lean), [`plssResSeq_properties`](Papers/arxiv_2407_00746/ResidualRecurrence.lean) |
| Sec. 2.6, PLSS Kaczmarz update (`eq:plssKZ`, `article.tex:494–499`, `arXiv:2407.00746v1`) | $y_{k-1} = A^T r_{k-1}$ inside the PLSS Kaczmarz formula (`eq:plssKZ`), and unguarded storage of scaled $p_t = \eta_{t-1} d_{t-1}$ in $P_{k-1}$ | $y_{k-1} = a_{i_k*}^T = A^T e_{i_k}$ and nonzero intermediate selected residual $(r_t)_{i_{t+1}} \ne 0$ for $t + 1 < K$ | [`plssKaczmarz_literal_ne_weightedMinNormSol_counterexample`](Papers/arxiv_2407_00746/Kaczmarz.lean), [`plssKaczmarzSeq_zero_selected_residual_counterexample`](Papers/arxiv_2407_00746/PlssKaczmarz.lean), [`plssKaczmarzUpdate_eq_weightedMinNormSol`](Papers/arxiv_2407_00746/Kaczmarz.lean), [`plssKaczmarzSeq_properties`](Papers/arxiv_2407_00746/PlssKaczmarz.lean) |
| Sec. 3.1, constrained least-squares problem (`eq:consls`, `article.tex:561`, `arXiv:2407.00746v1`) | Unique minimizer when $A S_k$ and $B$ have full rank (and $B \succeq 0$) | Requires $A^T S_k$ (and SPD $B$) to have full rank | [`plssSaddle_fullRank_AS_singular_counterexample`](Papers/arxiv_2407_00746/Foundations.lean), [`isLeast_half_weightedNormSq_plssUpdate_of_posDef_fullRank`](Papers/arxiv_2407_00746/Foundations.lean) |
| Sec. 3.4, line 843; Fig. 2, line 899; Alg. 4, line 917 (`arXiv:2407.00746v1`) | $S_k$ without transpose (line 843); $p_k = \beta_{k-1} p_{k-1} + \gamma_{k-1} r_{k-1}$ (line 899); `plss(0, b, A, ε₀)` (line 917) | $S_k^T$ on rightmost factor; $y_{k-1} = A^T r_{k-1}$ in update; `plss(0, r₀, A, ε₀)` | [`plssUpdate_normalWeight_eq`](Papers/arxiv_2407_00746/GeneralSystems.lean), [`plss_fig2_literal_fails_fin_two`](Papers/arxiv_2407_00746/GeneralSystems.lean), [`alg4_step1_literal_rhs_fails`](Papers/arxiv_2407_00746/GeneralSystems.lean), [`plssAlg4Seq_residual_tendsto_zero`](Papers/arxiv_2407_00746/GeneralSystems.lean), [`exists_alg4_seq_tendsto_zero`](Papers/arxiv_2407_00746/GeneralSystems.lean) |

---

### Detailed Notes

#### 1. Weighted Kaczmarz Denominator for Symmetric Indefinite Weights (Section 1.2, `arXiv:2407.00746v1`)
- **Source (`article.tex:173–179`, `eq:kaczmarzB`, `arXiv:2407.00746v1`)**: States that for any symmetric full-rank square matrix $B$ and single-row sketch $S_k = e_{i_k}$, the update $p_k = \frac{b_{i_k} - a_{i_k*}^T x_{k-1}}{\|a_{i_k*}\|^2_{B^{-1}}} B^{-1} a_{i_k*}^T$ is a valid solution of $S_k^T A p_k = S_k^T r_{k-1}$.
- **Note**: When $B$ is symmetric full-rank (`IsUnit B`) but indefinite, a nonzero row $a_{i_k*}$ can be $B^{-1}$-isotropic ($a_{i_k*}^T B^{-1} a_{i_k*} = 0$), even when $A$ is invertible and $b_{i_k} - a_{i_k*}^T x_{k-1} \ne 0$. In that case the $1 \times 1$ Schur complement $S_k^T A B^{-1} A^T S_k = 0$ is singular and no multiple $c B^{-1} a_{i_k*}^T$ satisfies the sketched equation. Adding the explicit non-degeneracy hypothesis $a_{i*} \cdot (B^{-1} a_{i*}) \ne 0$ (which holds automatically whenever $B \succ 0$ and $a_{i*} \ne 0$) restores exact validity (`weightedKaczmarzUpdate_eq_weightedMinNormSol`, `weightedKaczmarz_indefinite_denom_zero_counterexample` on `Fin 2`).

#### 2. Saddle-Point Solvability for Symmetric Indefinite Weights (Section 2, `arXiv:2407.00746v1`)
- **Source (`article.tex:259–261`, `eq:saddle`, `arXiv:2407.00746v1`)**: States that for an arbitrary nonsingular symmetric matrix $B$, the saddle-point system (`eq:saddle`) has a unique solution when $A^T S_k$ has full rank.
- **Note**: While symmetric positive definiteness of $B$ together with full column rank of $A^T S_k$ guarantees invertibility of the Schur complement $S_k^T A B^{-1} A^T S_k$ (`isUnit_schur_of_posDef_fullRank`), for symmetric indefinite $B$ the Schur complement can still vanish or become singular. On `Fin 2` with $B = \mathrm{diag}(1, -1)$, $A = I$, and $S = [1, 1]^T$, $A^T S$ has full column rank yet the saddle-point matrix is singular, leaving the system inconsistent for $r_0 = [1, 0]^T$ and non-unique for $r = 0$ (`plssSaddle_indefinite_singular_counterexample`). The sharp necessary and sufficient condition for general invertible $B$ is invertibility of $S_k^T A B^{-1} A^T S_k$ (`isUnit_plssSaddleMatrix`, `existsUnique_plssSaddle_mulVec`).

#### 3. Strict Index Inequality in Weighted Update Orthogonality (Section 2.4, `arXiv:2407.00746v1`)
- **Source (`article.tex:363–366`, `eq:orthW`, `arXiv:2407.00746v1`)**: Displays $p_i^T W^{-1} p_j = p_i^T B p_j = 0$ for $1 \le i \le j \le k$.
- **Note**: Line 374 of the derivation verifies $E_i^T S_k^T A p_k = 0$ for strict indices $1 \le i < k$; when $i = j$, $p_i^T B p_i$ is in general nonzero (and strictly positive when $B \succ 0$ and $p_i \ne 0$). On `Fin 2` with $B = A = I$, $S = e_1$, and $r = e_1$, $p_1^T B p_1 = 1 \ne 0$ (`plssUpdate_self_weighted_ne_zero_counterexample`). Formalized for strict $i < j$ in `dotProduct_plssUpdate_orthog` and `dotProduct_plssUpdate_prefixCols_orthog`.

#### 4. Residual-Recurrence Indices and $\gamma_{k-1}$ Scaling (Section 2.5, `arXiv:2407.00746v1`)
- **Source (`article.tex:425, 440, 443`, `eq:pkShortW`, `arXiv:2407.00746v1`)**: Displays $p_k = \beta_{k-1} p_{k-1} + \gamma_{k-1} W y_k$, $\phi_{k-1} = y_k^T W y_k$, and $\gamma_{k-1} = 1 / (1 - \omega_{k-1} \omega_{k-1} / (\theta_{k-1} \phi_{k-1}))$, alongside $y_{k-1} = A^T r_{k-1}$ (line 430).
- **Note**: Consistent with the Section 3 notation (`eq:notation`, line 528) and Algorithms 1–2 (lines 628 and 711), lines 425 and 440 refer to $y_{k-1} = A^T r_{k-1}$, and the scalar coefficient is $\gamma_{k-1} = (\theta_{k-1} / \omega_{k-1}) \beta_{k-1} = \theta_{k-1} \omega_{k-1} / (\theta_{k-1} \phi_{k-1} - \omega_{k-1}^2)$. Whenever $\omega_{k-1} \ne \phi_{k-1}$, the literal line 443 formula differs from $\gamma_{k-1}$, fails to match the explicit update formula (`eq:pLong`), and breaks residual orthogonality (`plssRes_sec25_gamma_literal_fails_fin_two`).

#### 5. Selected-Row Vector and Nonzero Intermediate Selected Residuals in PLSS Kaczmarz (Section 2.6, `arXiv:2407.00746v1`)
- **Source (`article.tex:494–499`, `eq:plssKZ`, `arXiv:2407.00746v1`)**: Lists $y_{k-1} = A^T r_{k-1}$ in the defining block for $d_{k-1} = W y_{k-1} - P_{k-1} G_{k-1}^{-1} P_{k-1}^T y_{k-1}$, and stores the scaled updates $p_t = \eta_{t-1} d_{t-1}$ as the columns of $P_{k-1}$ with $G_{k-1} = \mathrm{diag}(\phi_1, \dots, \phi_{k-1})$, $\phi_t = p_t^T B p_t$.
- **Note**: First, matching the derivation from $S_k = [S_{k-1} \mid e_{i_k}]$, the vector being $B$-orthogonalized is the selected row $y_{k-1} = a_{i_k*}^T = A^T e_{i_k}$; using $A^T r_{k-1}$ produces a different update even for $A = B = I$ on `Fin 3` (`plssKaczmarz_literal_ne_weightedMinNormSol_counterexample`). Second, in the multi-step recurrence, storing scaled $p_t = \eta_{t-1} d_{t-1}$ in $P_{k-1}$ requires nonzero intermediate selected residual entries $(r_t)_{i_{t+1}} \ne 0$ for $t + 1 < K$: if $(r_t)_{i_{t+1}} = 0$ at an intermediate step, then $\eta_t = 0$, $p_{t+1} = 0$, $\phi_{t+1} = 0$, and $\mathrm{Range}(P_{t+1})$ shrinks so later steps fail to match `plssUpdate`, even when $B = W = I$, $A$ is nonsingular, and every prefix Schur complement is invertible (`plssKaczmarzSeq_zero_selected_residual_counterexample` on `Fin 2`). Under nonzero intermediate selected residuals, full multi-step equivalence holds by induction (`plssKaczmarzSeq_properties`, `plssKaczmarzSeq_posDef_properties`).

#### 6. Transpose in Constrained Minimization Uniqueness (Section 3.1, `arXiv:2407.00746v1`)
- **Source (`article.tex:561`, `eq:consls`, `arXiv:2407.00746v1`)**: States that when $A S_k$ and $B$ have full rank (and $B \succeq 0$), $p_k$ is the unique minimizer of the constrained least-squares problem (`eq:consls`).
- **Note**: For $A \in \mathbb{R}^{m \times n}$ and $S_k \in \mathbb{R}^{m \times k}$, $A S_k$ is only dimensionally conformable when $m = n$; the constraint matrix in the constrained least-squares problem (`eq:consls`) is $S_k^T A$, so the intended full-column-rank matrix is $A^T S_k$ (matching line 260). Even for square $A$ with $B = I$ and full-column-rank $A S$, $A^T S$ can vanish, rendering the saddle-point system (`eq:saddle`) singular and the constrained least-squares problem (`eq:consls`) infeasible (`plssSaddle_fullRank_AS_singular_counterexample`).

#### 7. Section 3.4 Typographic Notes (Normal Weight, Figure 2, and Algorithm 4, `arXiv:2407.00746v1`)
- **Normal-weight formula (`article.tex:843`, `arXiv:2407.00746v1`)**: Prints $p_k = A^{-1} S_k (S_k^T S_k)^{-1} S_k r_{k-1}$, omitting the transpose on the rightmost $S_k$. The exact formula is $A^{-1} S_k (S_k^T S_k)^{-1} S_k^T r_{k-1}$ (`plssUpdate_normalWeight_eq`).
- **Figure 2 (`article.tex:899`, `fig:plss`, `arXiv:2407.00746v1`)**: Prints $p_k = \beta_{k-1} p_{k-1} + \gamma_{k-1} r_{k-1}$ instead of $p_k = \beta_{k-1} p_{k-1} + \gamma_{k-1} y_{k-1}$ with $y_{k-1} = A^T r_{k-1}$ for `B = I`. Using $r_{k-1}$ breaks residual orthogonality and finite termination on nonsymmetric $2 \times 2$ systems (`plss_fig2_literal_fails_fin_two`), whereas $y_{k-1} = A^T r_{k-1}$ matches `plssResSeq 1 1` (`plssResSeq_identity_add_two_p`).
- **Algorithm 4 (`article.tex:917`, `alg:plssAA`, `arXiv:2407.00746v1`)**: Writes `Solve A p₁ = r₀ using plss(0, b, A, ε₀)`, passing `b` rather than `r₀`. When $x_0 \ne 0$, solving $A p_1 = b$ moves away from an already exact solution (`alg4_step1_literal_rhs_fails`), whereas passing $r_0$ guarantees inner-outer residual convergence (`plssAlg4Seq_residual_tendsto_zero`, `exists_alg4_seq_tendsto_zero`).

## Source & Attribution

- **Title**: *Structured Sketching for Linear Systems*
- **Author(s)**: Johannes J Brust, Michael A Saunders
- **Copyright**: Copyright © 2024 Johannes J Brust, Michael A Saunders (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.00746 (`arXiv:2407.00746v1`, v1 submitted 2024-06-30); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint (`arXiv:2407.00746v1`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**: Formalizes every mathematical definition, algebraic derivation, equivalence, orthogonality theorem, finite-termination result, Krylov/Conjugate Gradient correspondence, convergence bound, and Dolan–Moré / extended performance-profile property across Sections 1–5 (`arXiv:2407.00746v1`), including Algorithms 1–4, Figure 1 (`fig:quad`), Figure 2 (`fig:plss`), and the performance-profile theory in Section 4.1. Sections 3.1.3 (Table 1) and 4.1–4.3 (Tables 2–3 and Figures 3–5) report empirical MATLAB/Python runtime and residual benchmarks on test and SuiteSparse matrices alongside the Section 4.1 performance-profile definitions.
- **Statement notes**: Minor typographic and hypothesis discrepancies observed during formalization (together with explicit finite-dimensional counterexamples and repaired Lean statements) are documented in `## Formalization Notes`.

## Shared Upstream Carriers

- `PaperLib.Analysis.Matrix.WeightedNorm` (`Matrix.weightedNorm`, `Matrix.weightedNorm_one`, `Matrix.weightedNorm_sq_of_posSemidef`)
- `PaperLib.NumericalAnalysis.LinearAlgebra.WeightedMinNorm` (`Matrix.weightedMinNormSol`, `Matrix.weightedMinNormSolPinv`, `Matrix.isLeast_weightedNormSq_weightedMinNormSolPinv`, `Matrix.eq_weightedMinNormSolPinv_iff_weightedNormSq_eq`)
- `PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares` (`Matrix.IsLeastSquaresSol`, `Matrix.isLeastSquaresSol_iff_normal_mulVec`)
- `PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.ConjugateGradient` (`Matrix.cgIterate`, `Matrix.existsUnique_cgIterate_orthog`, `Module.End.krylovSubspace`)
- `PaperLib.Optimization.MonotoneEquation.DiscreteRate` (`MonotoneEquation.minSolverCost`, `MonotoneEquation.perfRatio`, `MonotoneEquation.perfProfile`)

## Module Layout (`namespace Papers.arxiv_2407_00746`)

| Module | Paper Sections | Contents |
|:--- |:--- |:--- |
| [Papers/arxiv-2407.00746.lean](Papers/arxiv_2407_00746/) | — | Top-level module re-exporting all six components |
| [Foundations.lean](Papers/arxiv_2407_00746/Foundations.lean) | Sec. 1, 1.1–1.2, 2, 2.1–2.2, 2.4–2.5, 3, 3.1, 3.3, Fig. 1 | `residual`, `weightedNormSq`, `weightedNorm` and `Matrix.weightedNorm` bridges, `plssSaddleMatrix`, `plssUpdate`, `plssIterate`, saddle-point uniqueness and failure for indefinite $B$, square/rectangular finite termination, $B$-orthogonality of updates, quadratic stationarity, Sketch-and-Project and SPD minimization, indefinite unboundedness |
| [Kaczmarz.lean](Papers/arxiv_2407_00746/Kaczmarz.lean) | Sec. 1.2, 2.6 | `kaczmarzUpdate`, `weightedKaczmarzUpdate`, variational optimality, `infinite_weightedKaczmarzUpdates`, single-step `plssKaczmarzGram`, `plssKaczmarzDir`, `plssKaczmarzUpdate`, and equivalence with `Matrix.weightedMinNormSol` |
| [PlssKaczmarz.lean](Papers/arxiv_2407_00746/PlssKaczmarz.lean) | Sec. 2.6 | Expanding identity-column sketch `plssKaczmarzSketch`, multi-step `plssKaczmarzSeq` and `plssKaczmarzDirMatrix`, inductive proof of `plssKaczmarzSeq_properties` and `plssKaczmarzSeq_posDef_properties`, square finite termination, and non-breakdown counterexample |
| [ResidualRecurrence.lean](Papers/arxiv_2407_00746/ResidualRecurrence.lean) | Sec. 2, 2.2, 2.5, 3 | `PlssResState`, `plssResSeq`, `plssResSketch`, residual and $B$-update orthogonality, full-update and saddle-point equivalence, SPD non-breakdown and finite termination in $\le \min(m, n)$ steps |
| [SymmetricAlgorithms.lean](Papers/arxiv_2407_00746/SymmetricAlgorithms.lean) | Sec. 3.1.1, 3.1.2, 3.2, 3.3 (Algs. 1–3) | `plssAlg1Seq` ($B = A^{-1}$), `plssAlg2Seq` ($B = A$), equivalence with `plssResSeq` and `Matrix.cgIterate`, normal-equation least squares, indefinite breakdown and restart properties |
| [GeneralSystems.lean](Papers/arxiv_2407_00746/GeneralSystems.lean) | Sec. 3.2, 3.4 (Alg. 4, Fig. 2), 4.1 | Normal-equations PLSS termination, $B = A^T A$ one-step exact termination, Figure 2 first-hitting `plssIdentityStopStep` / `plssIdentitySolve` and Algorithm 4 `plssAlg4Seq` factorial outer decay and convergence, performance profiles (`perfRatio`, `extendedPerfRatio`, `perfProfile`) and `MonotoneEquation.DiscreteRate` bridge |

## Verification

Built and verified on Lean `v4.36.0`:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2407_00746'
lake exe axioms --module 'Papers.arxiv_2407_00746'
```
