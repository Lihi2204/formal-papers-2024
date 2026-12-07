# Mixed Precision FGMRES-Based Iterative Refinement for Weighted Least Squares

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Erin Carson and Eda Oktay, *Mixed Precision FGMRES-Based Iterative
Refinement for Weighted Least Squares* (`arXiv:2401.03755v2`, dated 2024-01-08; compiled source
`main_arxiv_new.tex`).

## Scope

Every mathematical derivation in Sections 1, 3, and 4 of `main_arxiv_new.tex` is formalized and
proved in `namespace Papers.arxiv_2401_03755` strictly under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axiom pillars.
Section 2 recalls prior non-weighted GMRES-LSIR bounds from Carson–Higham–Pranesh (2020), which
are recovered here as the `D = I` specialization in `LeftQRPrecond.lean`. In Section 3, the
preprint's first-order asymptotics (dropping $\mathcal{O}(u_f^2)$ terms and writing $\lesssim$)
are formalized rigorously via exact Neumann-series bounds with explicit $(1 - \|A^\dagger\|_2\|E\|_2)^{-2}$
and $(1 + \beta)/(1 - \beta)$ factors and an abstract QR backward-error parameter $\gamma \ge 0$
($\|E\|_F \le \gamma \|A\|_F$). Section 5 consists of MATLAB numerical experiments and plots, and
Section 6 is a prose conclusion; neither contains additional formal theorem statements.

Minor discrepancies identified in Section 4 (an omitted `1` eigenvalue in the spectrum formula of
`M_b^{-1/2} Ã M_b^{-1/2}`, the resulting restriction needed for eq. (15) when `m > n` and
`σ_n(Â) > √2`, a block/scalar transcription error in the displayed exact-Schur formula for
`M_b⁻¹ Ã`, and transpose typos in `Â`) are documented in [Formalization Notes](#formalization-notes) together with
formally proved counterexamples and sharp amended theorems under standard Lean axioms.

## Module Map

- [`Papers/arxiv_2401_03755/Defs.lean`](Papers/arxiv_2401_03755/Defs.lean): Frobenius norm `frobeniusNorm`, `∞`-norm and
  2-norm condition numbers `condInfty` / `condTwo`, core paper matrices (`augmentedMatrix`,
  `leftQRPrecond`, `leftQRPrecondInv`, `errorBlockMatrix`, `weightedPinv`, `weightScaleBound`,
  `blockDiagPrecond`, `splitPrecondSystem`), matrix norm inequalities, eq. (10)
  (`linftyOpNorm_fromBlocks_le`), Neumann-series inverse bound (`linftyOpNorm_inv_one_add_le`),
  and the Kato–Szyld oblique projection bound (`spectralNorm_one_sub_le_of_mul_self`).
- [`Papers/arxiv_2401_03755/WeightedLeastSquares.lean`](Papers/arxiv_2401_03755/WeightedLeastSquares.lean): Section 1
  weighted least squares objective (`wlsObjective`), normal equations equivalence
  (`isWLSSolution_iff_normalEquations`), augmented system equivalence
  (`augmentedMatrix_mulVec_iff`, `isWLSSolution_iff_augmentedMatrix`), invertibility and unique
  solvability under full column rank (`isUnit_augmentedMatrix`, `existsUnique_isWLSSolution`),
  exact iterative refinement step (Algorithm 1), and a concrete `3 × 2` non-vacuity example.
- [`Papers/arxiv_2401_03755/LeftQRPrecond.lean`](Papers/arxiv_2401_03755/LeftQRPrecond.lean): Section 3 left QR
  preconditioner `M_l` and explicit inverse (`leftQRPrecond_inv_eq`), perturbation expansion
  (`leftQRPrecondInv_mul_augmentedMatrix`, `leftQRPrecondInv_mul_errorBlockMatrix`), weighted
  pseudoinverse bound eq. (9) (`spectralNorm_weightedPinv_le_sqrt_condTwo`), oblique projection
  and four Frobenius block bounds, combined `∞`-norm bounds eqs. (11)–(12)
  (`linftyOpNorm_leftQRPrecondInv_mul_errorBlockMatrix_le_exact`,
  `linftyOpNorm_leftQRPrecondInv_mul_errorBlockMatrix_le_of_pinv_alpha`,
  `sqrt_add_mul_pinv_mul_frobenius_le_condInfty`,
  `linftyOpNorm_leftQRPrecond_inv_mul_errorBlockMatrix_le`), rigorous Neumann-series condition
  number bound eq. (13) (`condInfty_leftQRPrecond_inv_mul_augmentedMatrix_le`), unweighted
  `D = I` specializations recovering Section 2 eq. (5) / Section 3 line 279
  (`linftyOpNorm_leftQRPrecond_inv_mul_errorBlockMatrix_one_le`,
  `condInfty_leftQRPrecond_inv_mul_augmentedMatrix_one_le`), and a `3 × 2` joint non-vacuity
  witness (`exists_leftQRPrecond_witness`).
- [`Papers/arxiv_2401_03755/BlockSplitPrecond.lean`](Papers/arxiv_2401_03755/BlockSplitPrecond.lean): Section 4
  block-diagonal split preconditioner `M_b`, symmetric congruence
  (`blockDiagPrecond_split_congruence`), spectral equivalence singular-value bounds
  (`spectralEquiv_iff_norm_splitScaledMatrix`, `singularValue_sq_bounds_of_spectralEquiv`),
  complete eigenvalue characterization (`splitPrecondSystem_eigenvalue_eq_iff`), exact
  Schur-complement left-preconditioned formula, minimal polynomial, eigenvalues, and
  diagonalizability (`blockDiagPrecond_inv_mul_augmentedMatrix_exact`,
  `exactLeftPrecond_annihilating_poly`, `exactLeftPrecond_eigenvalues`,
  `exactLeftPrecond_isDiagonalizable`), sharp repaired and conditional eq. (15) bounds
  (`condInfty_splitPrecondSystem_le_sharp`, `condInfty_splitPrecondSystem_le_of_le_sqrt_two`,
  `condInfty_splitPrecondSystem_exact_schur`), formally verified counterexamples for `## Formalization Notes`,
  and a `3 × 2` joint non-vacuity witness.

## Formalization Notes

The following discrepancies were noted during formalization of Erin Carson and Eda Oktay,
*Mixed Precision FGMRES-Based Iterative Refinement for Weighted Least Squares*
(`arXiv:2401.03755`, `main_arxiv_new.tex`). Items 1–3 below are
verified by formally proved counterexamples and amended theorems under standard Lean axioms in
`Papers/arxiv_2401_03755/BlockSplitPrecond.lean`; Item 4 records minor typographical slips in
Sections 3–4.

### 1. Omitted eigenvalues `1` and `0` in the spectrum of `M_b^{-1/2} Ã M_b^{-1/2}` (`main_arxiv_new.tex:326–329`)

**Source statement.** Section 4 writes
$$\operatorname{sp}(M_b^{-1/2}\widetilde{A}M_b^{-1/2}) = \frac{1}{2}\left(1 \pm \sqrt{1 + 4\sigma_k^2(\widehat{A})}\right) \quad \text{for } k = 1, \dots, n - r,$$
where $\operatorname{rank}(\widehat{A}) = n - r$ and $0 < \sigma_{n-r}(\widehat{A}) \le \cdots \le \sigma_1(\widehat{A})$.

**Discrepancy.** Because $M_b^{-1/2}\widetilde{A}M_b^{-1/2} = \begin{bmatrix} I_m & \widehat{A} \\ \widehat{A}^T & 0 \end{bmatrix}$ has size $(m + n) \times (m + n)$, the displayed $2(n - r)$ values omit the eigenvalue $1$ with multiplicity $m - (n - r)$ (corresponding to $(u, 0)$ with $u \in \ker(\widehat{A}^T)$, always present when $m > n - r$) and the eigenvalue $0$ with multiplicity $r$ (corresponding to $(0, w)$ with $w \in \ker(\widehat{A})$, present when $r > 0$).

**Counterexample and repair.** For $m = 2$, $n = 1$, $\alpha = 1$, $D = I_2$, $A = \begin{bmatrix} 1 \\ 0 \end{bmatrix}$, and $\widehat{C} = \begin{bmatrix} 1/25 \end{bmatrix}$, we have $\widehat{A} = \begin{bmatrix} 5 \\ 0 \end{bmatrix}$ ($\operatorname{rank} = 1$, $\sigma_1(\widehat{A}) = 5$), and $1$ is an eigenvalue of $M_b^{-1/2}\widetilde{A}M_b^{-1/2}$ that is distinct from $\frac{1}{2}(1 \pm \sqrt{101})$. This is formalized in `Papers.arxiv_2401_03755.counterexample_cond_block_bound`, and the complete spectrum characterization is proved in `Papers.arxiv_2401_03755.splitPrecondSystem_eigenvalue_eq_iff`.

### 2. Unrestricted condition number bound eq. (15) (`main_arxiv_new.tex:340–344`)

**Source statement.** Equation (15) (`eq:cond_block`) states
$$\kappa_\infty(M_b^{-1/2}\widetilde{A}M_b^{-1/2}) \le \frac{\lvert 1 + \sqrt{1 + 4\sigma_1^2(\widehat{A})}\rvert}{\lvert 1 - \sqrt{1 + 4\sigma_{n-r}^2(\widehat{A})}\rvert}(n + m).$$

**Discrepancy.** First, invertibility of $M_b^{-1/2}\widetilde{A}M_b^{-1/2}$ requires full column rank ($r = 0$, proved in `Papers.arxiv_2401_03755.isUnit_splitPrecondSystem_iff`). Second, when $m > n$ and $\sigma_n(\widehat{A}) > \sqrt{2}$, the eigenvalue $1$ satisfies $1 < \frac{1}{2}(\sqrt{1 + 4\sigma_n^2(\widehat{A})} - 1)$, so $\|(M_b^{-1/2}\widetilde{A}M_b^{-1/2})^{-1}\|_2 = 1$ rather than $2 / (\sqrt{1 + 4\sigma_n^2(\widehat{A})} - 1)$, and the displayed upper bound can be strictly violated.

**Counterexample.** Using the same full-column-rank instance $m = 2$, $n = 1$, $\alpha = 1$, $D = I_2$, $A = \begin{bmatrix} 1 \\ 0 \end{bmatrix}$, $\widehat{C} = \begin{bmatrix} 1/25 \end{bmatrix}$ ($\sigma_1(\widehat{A}) = 5 > \sqrt{2}$), the matrix $S = M_b^{-1/2}\widetilde{A}M_b^{-1/2} = \begin{bmatrix} 1 & 0 & 5 \\ 0 & 1 & 0 \\ 5 & 0 & 0 \end{bmatrix}$ satisfies $\|S\|_\infty = 6$, $\|S^{-1}\|_\infty = 1$, and $\kappa_\infty(S) = 6$, whereas the right-hand side of eq. (15) is $3 \cdot \frac{1 + \sqrt{101}}{\sqrt{101} - 1} < 4 < 6$. Formalized in `Papers.arxiv_2401_03755.counterexample_cond_block_bound`.

**Adjusted formulation.** For all full-column-rank $\widehat{A} \in \mathbb{R}^{m \times n}$ ($m, n \ge 1$),
$$\kappa_\infty(M_b^{-1/2}\widetilde{A}M_b^{-1/2}) \le (n + m)\,\frac{1 + \sqrt{1 + 4\sigma_1^2(\widehat{A})}}{\min\!\left(2,\,\sqrt{1 + 4\sigma_n^2(\widehat{A})} - 1\right)}$$
(`Papers.arxiv_2401_03755.condInfty_splitPrecondSystem_le_sharp`). Whenever $\sigma_n(\widehat{A}) \le \sqrt{2}$ or $m = n$ (in particular, whenever $\widehat{C} = \alpha^{-1} A^T D A$ is exact, giving $\sigma_k(\widehat{A}) = 1 \le \sqrt{2}$), the original formula eq. (15) holds verbatim (`Papers.arxiv_2401_03755.condInfty_splitPrecondSystem_le_of_le_sqrt_two` and `Papers.arxiv_2401_03755.condInfty_splitPrecondSystem_exact_schur`).

### 3. Exact Schur-complement left-preconditioned matrix formula (`main_arxiv_new.tex:333–336`)

**Source statement.** For $\widehat{C} = \alpha^{-1} A^T D A$, Section 4 prints
$$M_b^{-1}\widetilde{A} = \begin{bmatrix} I & \alpha^{-1} A^T D \\ \alpha^{-1} A(A^T D A)^{-1} & 0 \end{bmatrix}.$$

**Discrepancy.** Direct multiplication of $M_b^{-1} = \operatorname{diag}(\alpha^{-1} D,\, \alpha (A^T D A)^{-1})$ with $\widetilde{A} = \begin{bmatrix} \alpha D^{-1} & A \\ A^T & 0 \end{bmatrix}$ yields
$$M_b^{-1}\widetilde{A} = \begin{bmatrix} I_m & \alpha^{-1} D A \\ \alpha (A^T D A)^{-1} A^T & 0 \end{bmatrix}.$$
In the printed display, the $(1,2)$ and $(2,1)$ blocks have transposed/reordered factors (incompatible dimensions whenever $m \ne n$) and $\alpha^{-1}$ instead of $\alpha$ in the $(2,1)$ block. Even for $m = n = 1$ with $\alpha = 2$, $D = [1]$, $A = [1]$, the true matrix $\begin{bmatrix} 1 & 1/2 \\ 2 & 0 \end{bmatrix}$ has eigenvalues $\frac{1 \pm \sqrt{5}}{2}$, whereas the printed formula gives $\begin{bmatrix} 1 & 1/2 \\ 1/2 & 0 \end{bmatrix}$, which has eigenvalues $\frac{1 \pm \sqrt{2}}{2}$.

**Counterexample and repair.** The $1 \times 1$ counterexample is proved in `Papers.arxiv_2401_03755.counterexample_left_precond_block_formula`; the corrected block formula, annihilating polynomial $(T - I)(T^2 - T - I) = 0$, eigenvalues $\{1, \frac{1 \pm \sqrt{5}}{2}\}$, and diagonalizability are proved in `Papers.arxiv_2401_03755.blockDiagPrecond_inv_mul_augmentedMatrix_exact`, `exactLeftPrecond_annihilating_poly`, `exactLeftPrecond_eigenvalues`, and `exactLeftPrecond_isDiagonalizable`.

### 4. Minor typographical slips in Sections 3–4 (`main_arxiv_new.tex:233, 309, 322, 346`)

- Section 3, line 233 writes $(QDQ)^{-1} Q^T D$ in running text where lines 235 and 242 correctly write $(Q^T D Q)^{-1} Q^T D$ (formalized as `Papers.arxiv_2401_03755.weightedPinv` in `Defs.lean` and analyzed in `LeftQRPrecond.lean`).
- Section 4, lines 309 and 346 write $(\alpha D^{-1})^{-1/2} A^T \widehat{C}^{-1/2}$ and $\widehat{A} = \frac{1}{\sqrt{\alpha}} D^{1/2} A^T \widehat{C}^{-1/2}$; the factor $A^T$ should be $A$ (matching the $(2,1)$ block $\widehat{C}^{-1/2} A^T (\alpha D^{-1})^{-1/2} = \widehat{A}^T$ on line 310; formalized in `Papers.arxiv_2401_03755.blockDiagPrecond_split_congruence` and `splitScaledMatrix_eq_sqrt` in `BlockSplitPrecond.lean`).
- Section 4, line 322 writes $(B^T (\alpha D^{-1})^{-1} A y, y)$ instead of $(A^T (\alpha D^{-1})^{-1} A y, y)$ (formalized in `Papers.arxiv_2401_03755.spectralEquiv_iff_norm_splitScaledMatrix` in `BlockSplitPrecond.lean`).

## Source & Attribution

- **Title**: *Mixed Precision FGMRES-Based Iterative Refinement for Weighted Least Squares*
- **Author(s)**: Erin Carson, Eda Oktay
- **Copyright**: Copyright © 2024 Erin Carson, Eda Oktay (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.03755v2 (`arXiv:2401.03755v2`); arXiv math.NA
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
