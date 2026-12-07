# Formalization of `arXiv:2404.00655v1`: Characterizing GSVD by Singular Value Expansion of Linear Operators and Its Computation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Characterizing GSVD by singular value expansion of linear operators and its computation*
- **Author(s)**: Haibo Li
- **Copyright**: Copyright © 2024 Haibo Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.00655 (`arXiv:2404.00655v1`); SIAM Journal on Matrix Analysis and Applications
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all compiled mathematical definitions, lemmas, propositions, theorems, algorithms, and analytical matrix-pair constructions in Sections 1–6 of `manuscript.tex` (`arXiv:2404.00655v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms or megatheorems.

- **Non-theorem empirical boundary**: The MATLAB R2023b floating-point numerical experiments and convergence/rounding-error plots in Section 6 (including the external SuiteSparse `well1850` dataset matrix in Example 2 and Figures 1–5) are empirical experiments outside the formal algebraic claims; the exact-arithmetic GSVD factorizations of Examples 1, 3, and 4 are proved in Lean (`diag_orth_scaled_gsvd_regular` and `diag_orth_scaled_gsvd_nonregular`).
- **Source statement discrepancies**: Three localized statement/typographical discrepancies in `arXiv:2404.00655v1` are repaired in the formalized statements and accompanied by compiling Lean counterexamples in [Formalization Notes](#formalization-notes). In Theorem 5.4, the displayed un-squared Chebyshev bound Eq. (5.10) remains true in exact arithmetic alongside the sharp squared Kaniel–Paige–Saad bound under the standard spectral-separation and non-orthogonality hypotheses.

## Module Map

- [Papers/arxiv-2404.00655.lean](Papers/arxiv_2404_00655/): root entry point re-exporting all paper modules.
- [Defs.lean](Papers/arxiv_2404_00655/Defs.lean): block-partitioned GSVD factors (`sigmaA`, `sigmaL`, `factorCA`, `factorSL`, `gsvdCos`, `gsvdSin`, `gsvdVal`, `PaperGSVD`), $M$-weighted inner product and seminorm (`mInner`, `mNorm`), projectors (`rangeProj`, `kerProj`), $M$-orthonormality (`IsMOrthonormalCols`), Hilbert-space adjoint (`inducedOpAdjointVec`), SVE predicate (`IsSVE`), and constructive `gGKB` sequences/matrices (`ggkbState`, `ggkbU`, `ggkbAlpha`, `ggkbV`, `ggkbBeta`, `ggkbUMat`, `ggkbVMat`, `ggkbBidiag`).
- [GSVDCharacterization.lean](Papers/arxiv_2404_00655/GSVDCharacterization.lean): Sections 1–3.1 (`Theorem 1.1` `exists_paperGSVD`, `Proposition 2.1` `PaperGSVD.range_X₂_eq_ker_M` & `PaperGSVD.exists_proj_X`, Eq. (2.7) `PaperGSVD.mul_pinv_eq_svd_of_fullColRank_L`, and `Lemmas 3.1–3.3` `mInner_isInnerProduct_on_range`, `matrix_rep_op_and_adjoint`, `pinv_eq_mul_transpose_of_isMOrthonormalCols`).
- [SVECharacterization.lean](Papers/arxiv_2404_00655/SVECharacterization.lean): Section 3.2 (`IsSVE.subspace_identities`, `Theorem 3.1` `exists_sve`, `PaperGSVD.X₁_isMOrthonormalCols`, `Theorem 3.2` `PaperGSVD.isSVE_A`, and `Theorem 3.3` `PaperGSVD.isSVE_L`).
- [GolubKahanTermination.lean](Papers/arxiv_2404_00655/GolubKahanTermination.lean): Section 4 (`Eq. (4.3)` `pinv_mulVec_isMinNormLeastSquares`, `Algorithm 1` & `Remark 4.1` `ggkb_mem_range`, `ggkb_step_relations`, `ggkb_threeTerm_V`, `ggkb_matrix_relations`, `ggkb_coord_equiv`, `Proposition 4.1` `ggkb_orthonormal_and_krylov`, `Lemma 4.1` `vectorDegree_eq_sInf` & `vectorDegree_eq_numNonzeroProj`, and `Theorem 4.1` `exists_ggkb_terminate`, `ggkbTermIdx_le_min`, & `ggkbTermIdx_eq_numNonzeroProj`).
- [GSVDApprox.lean](Papers/arxiv_2404_00655/GSVDApprox.lean): Section 5.1 & Algorithm 2 (`approxGSVDS`, `approxGSVDPA`, `approxGSVDX`, `gsvdResidualNorm`, `ggkbGSVDApproxList`, `Theorem 5.1` `sve_approx_residuals`, `Theorem 5.2` `gsvd_approx_residual`, and Eq. (5.8) `gsvd_approx_rel_residual_bound`).
- [GSVDExactTermination.lean](Papers/arxiv_2404_00655/GSVDExactTermination.lean): Theorem 5.3 (`ggkbGSVD_exact_at_termination` and `ggkbGSVD_exact_at_ggkbTermIdx`).
- [GSVDConvergence.lean](Papers/arxiv_2404_00655/GSVDConvergence.lean): Section 5.2, Theorem 5.4 (`ggkbGSVD_ritz_convergence`), proving both the sharp squared and displayed un-squared Kaniel–Paige–Saad Chebyshev convergence bounds via symmetric Lanczos reduction and `PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.KanielPaigeSaad`.
- [GSVDExamplesAndErrata.lean](Papers/arxiv_2404_00655/GSVDExamplesAndErrata.lean): Section 6 regular/nonregular test pairs (`diag_orth_scaled_gsvd_regular`, `diag_orth_scaled_gsvd_nonregular`), joint-satisfiability witnesses (`PaperGSVD.exists_isSVE_A_and_L`, `exists_ggkbGSVD_ritz_convergence_fin_three`), and the three errata counterexamples (`erratum_trivial_pL_counterexample`, `erratum_lem_deg_rhs_counterexample`, `erratum_thm_conv_chebyshev_exponent_counterexample`).
- [Formalization Notes](#formalization-notes): detailed mathematical notes and counterexample references for source statement discrepancies.

## Formalization Notes

All discrepancies below refer strictly to the compiled text of `manuscript.tex` (`arXiv:2404.00655v1`). Every counterexample and repaired statement is verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Trivial Left Vector Identity in Eq. (2.3)

- **Source location**: `manuscript.tex:228-231` (Eq. (2.3)), following `Theorem 1.1` (Eq. (1.1c)).
- **Discrepancy**: For the trivial generalized singular vectors indexed by $i = r + 1, \dots, n$, Eq. (2.3) asserts $L^\top p_{L,i} = \mathbf{0}$ alongside $A x_i = \mathbf{0}$, $L x_i = \mathbf{0}$, and $A^\top p_{A,i} = \mathbf{0}$. However, in the Paige–Saunders block form of Eq. (1.1c), $\Sigma_L \in \mathbb{R}^{p \times r}$ places its $p - r + q_1 = p - (q_2 + q_3)$ zero rows at the *top* (indices $1, \dots, p - q_2 - q_3$), whereas its bottom $q_3$ rows hold the identity block $I_{q_3}$ (indices $p - q_3 + 1, \dots, p$). When $p = n > r$ and $q_3 > 0$, index $i = r + 1$ can satisfy $p - (q_2 + q_3) < r + 1 \le p$, where the $i$-th column of $P_L$ corresponds to a nonzero row of $S_L$ and hence $L^\top p_{L,i} \neq \mathbf{0}$.
- **Lean counterexample**: `Papers.arxiv_2404_00655.erratum_trivial_pL_counterexample` in [GSVDExamplesAndErrata.lean](Papers/arxiv_2404_00655/GSVDExamplesAndErrata.lean), taking $m = n = p = 2$, $A = 0$, $L = \begin{pmatrix} 0 & 0 \\ 1 & 0 \end{pmatrix}$, $r = q_3 = 1$, $P_L = I_2$, and showing $L^\top p_{L,2} = (1, 0)^\top \neq \mathbf{0}$.
- **Formalization**: `PaperGSVD.mulVec_col_X_trivial` establishes $A x_i = \mathbf{0}$ and $L x_i = \mathbf{0}$ for $r + 1 \le i \le n$, while `PaperGSVD.transpose_mulVec_col_trivial` establishes the sharp left-nullspace identities $A^\top p_{A,i} = \mathbf{0}$ for $q_1 + q_2 + 1 \le i \le m$ and $L^\top p_{L,i} = \mathbf{0}$ for $1 \le i \le p - (q_2 + q_3)$.

### 2. Vector Degree Right-Hand Side in Lemma 4.1

- **Source location**: `manuscript.tex:758-768` (`Lemma 4.1`, Eqs. (4.10)–(4.11)).
- **Discrepancy**:
  1. Eq. (4.10) omits the nonzero condition $p \neq 0$ from $\{k : \exists p \in \mathcal{P}_k \text{ s.t. } p(C)v = \mathbf{0}\}$ (without $p \neq 0$, the zero polynomial makes the minimum $0$ for every $C$ and $v$).
  2. Eq. (4.11) writes $\mathrm{deg}_{A M^\dag A^\top}(b) = \mathrm{deg}_{M^\dag A^\top A}(M^\dag A^\top b) = l$, where $l$ is the total number of distinct positive cosines $c_i$ in $\Sigma_A$ (introduced in `Theorem 4.1`, `manuscript.tex:752`). Both the proof (`manuscript.tex:775-810`) and `Theorem 4.1` instead equate these degrees to $s$, the number of distinct positive eigenvalues of $A M^\dag A^\top$ onto whose eigenspaces $b$ has a nonzero orthogonal projection $\mathcal{P}_{\mathcal{G}_i} b \neq \mathbf{0}$. Furthermore, when $b \notin \mathcal{R}(A M^\dag A^\top)$, $b$ has a nonzero nullspace component $w_0 \neq \mathbf{0}$ for $A M^\dag A^\top$, so $\mathrm{deg}_{A M^\dag A^\top}(b) = s + 1$ rather than $s$, whereas $\mathrm{deg}_{M^\dag A^\top A}(M^\dag A^\top b) = s$ holds unconditionally.
- **Lean counterexample**: `Papers.arxiv_2404_00655.erratum_lem_deg_rhs_counterexample` in [GSVDExamplesAndErrata.lean](Papers/arxiv_2404_00655/GSVDExamplesAndErrata.lean), taking $m = n = p = 2$, $A = \mathrm{diag}(1, 1/2)$, $L = \mathrm{diag}(0, \sqrt{3}/2)$, and $b = (1, 0)^\top$, where $l = 2$ distinct positive cosines exist yet $\mathrm{deg}_{A M^\dag A^\top}(b) = s = 1 \neq 2$.
- **Formalization**: `vectorDegree_eq_sInf` enforces $p \neq 0$, and `vectorDegree_eq_numNonzeroProj` proves $\mathrm{deg}_{M^\dag A^\top A}(M^\dag A^\top b) = s$ unconditionally and $\mathrm{deg}_{A M^\dag A^\top}(b) = s$ when $b \in \mathcal{R}(A M^\dag A^\top)$ and $s + 1$ when $b \notin \mathcal{R}(A M^\dag A^\top)$.

### 3. Chebyshev Exponent Typo in Theorem 5.4

- **Source location**: `manuscript.tex:995`, inside `Theorem 5.4`.
- **Discrepancy**: In the explicit radical expression defining the $j$-th Chebyshev polynomial $C_j(t)$ ($|t| \ge 1$), the exponent is printed as $k$ instead of $j$:
  $$C_j(t) = \frac{1}{2}\bigl[(t + \sqrt{t^2 - 1})^k + (t + \sqrt{t^2 - 1})^{-k}\bigr].$$
- **Lean counterexample**: `Papers.arxiv_2404_00655.erratum_thm_conv_chebyshev_exponent_counterexample` in [GSVDExamplesAndErrata.lean](Papers/arxiv_2404_00655/GSVDExamplesAndErrata.lean), taking $j = 1$, $k = 3$, and $t = 2$, where the printed right-hand side exceeds $27/2$ while $C_1(2) = 2$.
- **Formalization**: `ggkbGSVD_ritz_convergence` uses `(Polynomial.Chebyshev.T ℝ ((k - (i.1 + 1) : ℕ) : ℤ)).eval (1 + 2 * γ_i)` (with exponent $k - i$ in 1-based indexing). As a formalization note on Eq. (5.10) (`manuscript.tex:991`), the displayed un-squared upper bound remains valid in exact arithmetic alongside the sharp squared Kaniel–Paige–Saad bound (because $x^2/(1 + x^2) \le \min(x^2, x)$ for $x \ge 0$), and both bounds are proved under the standard spectral-separation and non-orthogonality hypotheses.
