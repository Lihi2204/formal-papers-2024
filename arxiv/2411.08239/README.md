# Exact Eigenvalues and Eigenvectors for Some $n$-Dimensional Matrices (`arXiv:2411.08239`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Quanling Deng, *Exact Eigenvalues and Eigenvectors for Some n-Dimensional Matrices* (`arXiv:2411.08239`, compiled source `gmevp.tex`).

## Formalization Notes

The notes below record mathematical discrepancies between literal printed formulas in Quanling Deng, *Exact Eigenvalues and Eigenvectors for Some n-Dimensional Matrices* (`arXiv:2411.08239`, `gmevp.tex`) and the corresponding verified formulas formalized in `Papers/arxiv_2411_08239/`. All counterexamples below are formalized and machine-checked under standard Lean axioms in [`Papers/arxiv_2411_08239/Errata.lean`](Papers/arxiv_2411_08239/Errata.lean).

---

### 1. Section 2.1 Remark 2.3: Bottom-Right Indexing Offset in Eq. (2.5)

- **Source location**: `gmevp.tex`, Section 2.1, Remark 2.3, Eq. (2.5) (lines 326–334), contrasted with the explicit displays immediately following it (lines 339–370).
- **Note**: The second branch of Eq. (2.5) prints
  $$H^{(\alpha,m)}_{n-j+1, n-k+1} = \alpha_{j+k+1}, \qquad k = 1, \dots, m - j, \quad j = 1, \dots, m - 1.$$
  Evaluating at $j = k = 1$ gives $H^{(\alpha,m)}_{n,n} = \alpha_3$, whereas the explicit matrix display on lines 348–352 and the $m = 3$ display of $T^{(\alpha,3)} + H^{(\alpha,3)}$ on lines 366–368 have bottom-right corner entry $\alpha_0 + \alpha_1$ (hence $H^{(\alpha,m)}_{n,n} = \alpha_1$) and $m$ non-zero anti-diagonals matching the Neumann ghost reflection $x_{j, 2n+1-k} = x_{j,k}$:
  $$H^{(\alpha,m)}_{n-j+1, n-k+1} = \alpha_{j+k-1}, \qquad k = 1, \dots, m - j + 1, \quad j = 1, \dots, m.$$
- **Counterexample (`erratum_eq_h2_literal_ne_display`)**: For $n = 4$, $m = 3$, and $\alpha_k = k$, literal Eq. (2.5) (`hankelSetMixedLiteral 4 3 α`) gives entry $3$ at `(3, 3)` (1-based `(4, 4)`), whereas the display matrix (`hankelSetMixed 4 3 α`) gives $1$.
- **Formalization**: [`hankelSetMixed`](Papers/arxiv_2411_08239/Matrices.lean) implements the ghost-reflection formula $H^{(\alpha,m)}_{n-j+1, n-k+1} = \alpha_{j+k-1}$ for $k = 1, \dots, m - j + 1$.

---

### 2. Section 2.1 Remark 2.3: Unshifted Eigenvalue Frequency in Eq. (2.6)

- **Source location**: `gmevp.tex`, Section 2.1, Remark 2.3, Eq. (2.6) (lines 379–383).
- **Note**: For the mixed Dirichlet–Neumann eigenvector $x_{j,k} = C \sin((j - 1/2)\pi (k - 1/2) h)$ with $h = 1/n$ ($j, k = 1, \dots, n$), Eq. (2.6) prints the eigenvalue with unshifted frequency $l j \pi h$:
  $$\lambda_j^{\mathrm{lit}} = \frac{\alpha_0 + 2 \sum_{l=1}^m \alpha_l \cos(l j \pi h)}{\beta_0 + 2 \sum_{l=1}^m \beta_l \cos(l j \pi h)}.$$
  Because the ghost reflections $x_{j, 1-k} = -x_{j,k}$ and $x_{j, 2n+1-k} = x_{j,k}$ hold for the half-integer frequency $(j - 1/2)\pi h$, shifting $k \mapsto k \pm l$ yields $2\cos(l (j - 1/2)\pi h) x_{j,k}$ rather than $2\cos(l j \pi h) x_{j,k}$.
- **Counterexample (`erratum_eq_set22_unshifted_freq`)**: For $n = 2$, $m = 1$, $\alpha = (2, 1)$, and $\beta = (1, 0)$ (so $B = I_2$ is invertible), literal Eq. (2.6) at $j = 1$ gives $\lambda_1^{\mathrm{lit}} = 2$, whereas $(A x_1)_1 = \sin(\pi/8) + \sin(3\pi/8) \ne 2 \sin(\pi/8)$. The true eigenvalue is $\lambda_1 = 2 + 2\cos(\pi/4) = 2 + \sqrt{2}$.
- **Formalization**: [`eigValSetMixed`](Papers/arxiv_2411_08239/ToeplitzHankel.lean) uses the shifted frequency $(j_0 + 1/2)\pi / n$ (in 0-based `j₀ : Fin n`), and [`remark_setMixed`](Papers/arxiv_2411_08239/ToeplitzHankel.lean) establishes the generalized eigenpair, eigenbasis, and spectral exhaustiveness.

---

### 3. Section 2.2 Theorem 2.4: Quadratic Coefficients, Division by Zero, and Degenerate Eigenvector Ratio in Eq. (2.8)

- **Source location**: `gmevp.tex`, Section 2.2, Theorem 2.4, Eq. (2.8) (lines 423–432) and proof (lines 439–478).
- **Discrepancies**:
  1. **Missing $\lambda$ in off-diagonal pencil $A - \lambda B$**: In $(A - \lambda B)\mathbf{x} = \mathbf{0}$, the off-diagonal entries are $\alpha_1 - \lambda \beta_1$ rather than $\alpha_1 - \beta_1$. Writing $\alpha_1 - \beta_1$ omits the $-c_j \beta_1^2 \lambda^2$ and $+2 c_j \alpha_1 \beta_1 \lambda$ terms (where $c_j = 2 + 2\cos(j\pi h)$) from the quadratic characteristic equation
     $$(\beta_0 \beta_2 - c_j \beta_1^2)\lambda^2 - (\alpha_0 \beta_2 + \alpha_2 \beta_0 - 2 c_j \alpha_1 \beta_1)\lambda + (\alpha_0 \alpha_2 - c_j \alpha_1^2) = 0,$$
     and omits the $\lambda$ factor in the eigenvector ratio $\frac{\alpha_1 - \lambda \beta_1}{\beta_2 \lambda - \alpha_2}$.
  2. **Division by $2\beta_0\beta_2 = 0$**: Even when $B = G^{(\beta)}$ is invertible, $\beta_0 \beta_2$ can vanish (for example, when $\beta_0 = \beta_2 = 0$ and $\beta_1 \ne 0$). Invertibility of $B$ instead guarantees $\beta_0 \beta_2 - c_j \beta_1^2 \ne 0$ for every $j = 1, \dots, m$.
  3. **Vanishing denominator $\beta_2 \lambda - \alpha_2 = 0$**: When $\beta_2 \lambda - \alpha_2 = 0$, the ratio $\frac{\alpha_1 - \lambda \beta_1}{\beta_2 \lambda - \alpha_2}$ is undefined (and in Lean division by zero yields $0$, which fails to produce a valid eigenvector whenever $\alpha_0 - \lambda \beta_0 \ne 0$).
- **Counterexamples**:
  - `erratum_eq_set3_missing_lambda`: For $n = 2$, $\alpha = (1, 1, 1)$, and $\beta = (2, 1, 2)$, $\det B = 3 \ne 0$ while literal Eq. (2.8) yields $\lambda^{\mathrm{lit}} = 1/2$, which is not a generalized eigenvalue of $(A, B)$ for any $x \ne 0$ (the true eigenvalues are $0$ and $2$).
  - `erratum_eq_set3_zero_beta0`: For $n = 2$, $\alpha = (1, 2, 3)$, and $\beta = (0, 1, 0)$, $\det B = -1 \ne 0$ while $2\beta_0\beta_2 = 0$ causes literal Eq. (2.8) to evaluate via division by zero to $0$, which is not an eigenvalue of $(A, B)$.
  - `erratum_eq_set3_denom_zero`: For $n = 2$, $\alpha = (1, 0, 0)$, and $\beta = (1, 0, 1)$, $B = I_2$ is invertible and $\lambda = 0$ is an eigenvalue, while $\beta_2 \lambda - \alpha_2 = 0$ causes literal Eq. (2.8) to produce $x^{\mathrm{lit}} = (\sin(\pi/3), 0)^T \ne 0$ with $A x^{\mathrm{lit}} \ne 0$.
- **Formalization**: [`eigValSet3Plus`](Papers/arxiv_2411_08239/AltTridiag.lean) / [`eigValSet3Minus`](Papers/arxiv_2411_08239/AltTridiag.lean) solve the full Schur quadratic equation (with leading coefficient guaranteed nonzero by [`altTridiagQuadA_ne_zero_of_isUnit`](Papers/arxiv_2411_08239/AltTridiag.lean)), [`eigVecSet3Norm`](Papers/arxiv_2411_08239/AltTridiag.lean) gives the normalized eigenvector whenever $\beta_2 \lambda - \alpha_2 \ne 0$, and [`eigVecSet3`](Papers/arxiv_2411_08239/AltTridiag.lean) provides a total 4-branch eigenvector valid across all parameter regimes ([`thm_set3`](Papers/arxiv_2411_08239/AltTridiag.lean)).

---

### 4. Section 3.1 Corollary 3.1: Quadratic Coefficients and Eigenvector Ratio in Eq. (3.2)

- **Source location**: `gmevp.tex`, Section 3.1, Corollary 3.1, Eq. (3.2) (lines 576–585).
- **Note**: For the non-symmetric row-alternating tridiagonal pencil $(G^{(\alpha)}, G^{(\beta)})$, Eq. (3.2) inherits the same omissions as Eq. (2.8): it writes $\alpha_1 - \beta_1$ and $\alpha_3 - \beta_3$ instead of $\alpha_1 - \lambda \beta_1$ and $\alpha_3 - \lambda \beta_3$, omits $-c_j \beta_1 \beta_3 \lambda^2$ and $+c_j (\alpha_1 \beta_3 + \alpha_3 \beta_1)\lambda$ from the quadratic equation
  $$(\beta_0 \beta_2 - c_j \beta_1 \beta_3)\lambda^2 - \bigl(\alpha_0 \beta_2 + \alpha_2 \beta_0 - c_j (\alpha_1 \beta_3 + \alpha_3 \beta_1)\bigr)\lambda + (\alpha_0 \alpha_2 - c_j \alpha_1 \alpha_3) = 0,$$
  divides by $2\beta_0\beta_2$ (which can vanish when $B$ is invertible), and divides by $\beta_2 \lambda - \alpha_2$ without handling $\beta_2 \lambda - \alpha_2 = 0$.
- **Counterexample (`erratum_eq_set4_missing_lambda`)**: For $n = 2$, $\alpha = (1, 1, 1, 1)$, and $\beta = (2, 1, 2, 1)$, $B$ is invertible while literal Eq. (3.2) gives $\lambda^{\mathrm{lit}} = 1/2$, which is not a generalized eigenvalue of $(A, B)$.
- **Formalization**: [`eigValSet4Plus`](Papers/arxiv_2411_08239/AltTridiag.lean), [`eigValSet4Minus`](Papers/arxiv_2411_08239/AltTridiag.lean), [`eigVecSet4Norm`](Papers/arxiv_2411_08239/AltTridiag.lean), [`eigVecSet4`](Papers/arxiv_2411_08239/AltTridiag.lean), and [`thm_set4`](Papers/arxiv_2411_08239/AltTridiag.lean).

---

### 5. Section 3.2 Theorem 3.2: Modulus Inside Square Root and $\alpha_1 = 0$ in Eq. (3.4)

- **Source location**: `gmevp.tex`, Section 3.2, Theorem 3.2, Eq. (3.4) (lines 635–641) and proof (lines 688–698).
- **Discrepancies**:
  1. **Modulus $|\cdot|$ inside square root**: The odd/even row consistency equation in the proof is $(b/a)^2 = \alpha_3 / \alpha_1$. Taking $b/a = \sqrt{|\alpha_3 / \alpha_1|}$ and $\lambda_j = \alpha_0 + 2\sqrt{|\alpha_1 \alpha_3|}\cos(j\pi h) + 2\alpha_2\cos(2j\pi h)$ holds only when $\alpha_1, \alpha_3 > 0$ (up to sign choice of the square root); when $\alpha_1, \alpha_3 < 0$ the sign of the $\cos(j\pi h)$ term is negated, and when $\alpha_1 \alpha_3 < 0$ or $\alpha_1, \alpha_3 \in \mathbb{C} \setminus \mathbb{R}_{>0}$ the ratio $b/a$ must satisfy $(b/a)^2 = \alpha_3 / \alpha_1$ in $\mathbb{C}$ with $\lambda_j = \alpha_0 + 2 (b/a)\alpha_1 \cos(j\pi h) + 2\alpha_2\cos(2j\pi h)$.
  2. **Division by $\alpha_1 = 0$**: Theorem 3.2 omits the hypothesis $\alpha_1 \ne 0$. When $\alpha_1 = 0$ and $\alpha_3 \ne 0$, $\alpha_3 / \alpha_1$ is undefined, and setting $x_{j,2k} = 0$ fails the even-indexed rows whenever $\cos(j\pi h) \ne 0$.
- **Counterexamples**:
  - `erratum_eq_set5_neg_real_modulus`: For $n = 4$ and $\alpha = (0, -1, 0, -4)$, literal Eq. (3.4) gives $\lambda_1^{\mathrm{lit}} = +4\cos(\pi/5)$ and $x_1^{\mathrm{lit}} \ne 0$, whereas $A x_1^{\mathrm{lit}} = -4\cos(\pi/5) x_1^{\mathrm{lit}} \ne \lambda_1^{\mathrm{lit}} x_1^{\mathrm{lit}}$.
  - `erratum_eq_set5_alpha1_zero`: For $n = 4$ and $\alpha = (0, 0, 0, 1)$, literal Eq. (3.4) gives $\lambda_1^{\mathrm{lit}} = 0$ and $x_{1,2k}^{\mathrm{lit}} = 0$, failing $(A x_1^{\mathrm{lit}})_2 = 0$.
- **Formalization**: [`eigValSet5`](Papers/arxiv_2411_08239/AltBanded.lean), [`eigVecSet5`](Papers/arxiv_2411_08239/AltBanded.lean), and [`thm_set5`](Papers/arxiv_2411_08239/AltBanded.lean) formalize the complex principal-root formula for all $\alpha_1 \ne 0$; [`thm_set5_pos`](Papers/arxiv_2411_08239/AltBanded.lean) recovers the literal positive-real formula when $\alpha_1, \alpha_3 > 0$; and [`eigVecSet5Total`](Papers/arxiv_2411_08239/AltBanded.lean) / [`thm_set5_total`](Papers/arxiv_2411_08239/AltBanded.lean) cover all $(\alpha_1, \alpha_3) \in \mathbb{C}^2$ including $\alpha_1 = 0$.

---

### 6. Section 3.3 Corollary 3.4: Modulus Inside Square Root and Nonvanishing Hypotheses in Eq. (3.12)

- **Source location**: `gmevp.tex`, Section 3.3, Corollary 3.4, Eq. (3.12) (lines 741–749).
- **Note**: Similarly to the pentadiagonal case (Theorem 3.2), literal Eq. (3.12) in Corollary 3.4 writes $\sqrt{|\hat{\alpha}_1/\alpha_1|}$ and $\sqrt{|\alpha_{2l-1}\hat{\alpha}_{2l-1}|}$ and states the proportionality condition as ratios $\hat{\alpha}_{2l-1}/\alpha_{2l-1} = \hat{\alpha}_1/\alpha_1$ without requiring $\alpha_{2l-1} \ne 0$ (or $\alpha_1 \ne 0$). For negative or complex parameters, replacing $\hat{\alpha}_{2l-1}/\alpha_{2l-1}$ by its modulus fails the odd-row compatibility condition.
- **Counterexample (`erratum_eq_set6_neg_real_modulus`)**: For $n = 4$, $m = 2$, $\alpha = (0, -1, 0, 0)$, and $\hat{\alpha} = (0, -4, 0, 0)$, literal Eq. (3.12) produces $\lambda_1^{\mathrm{lit}} = +4\cos(\pi/5)$, failing $A x_1^{\mathrm{lit}} = \lambda_1^{\mathrm{lit}} x_1^{\mathrm{lit}}$.
- **Formalization**: [`thm_set6`](Papers/arxiv_2411_08239/AltBanded.lean) uses the complex principal square root $r = \operatorname{Complex.sqrt}(\hat{\alpha}_1 / \alpha_1)$ and cross-multiplication $\alpha_1 \hat{\alpha}_l = \hat{\alpha}_1 \alpha_l$ for odd $1 \le l \le m$ with $\alpha_1 \ne 0$; [`thm_set6_of_div_eq`](Papers/arxiv_2411_08239/AltBanded.lean) states the quotient form under $\alpha_{2l-1} \ne 0$; and [`thm_set6_pos`](Papers/arxiv_2411_08239/AltBanded.lean) recovers the literal positive-real formula.

## Source & Attribution

- **Title**: *Exact Eigenvalues and Eigenvectors for Some n-Dimensional Matrices*
- **Author(s)**: Quanling Deng
- **Copyright**: Copyright © 2024 Quanling Deng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.08239 (`arXiv:2411.08239v1`); arXiv math.SP (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate ghost-folding and Schur-complement reductions, main eigenpair theorems, eigenvector bases, spectral exhaustiveness results, non-vacuity witnesses, and formalization notes counterexamples are formalized and proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

Where literal printed formulas in `gmevp.tex` require boundary-index, frequency-shift, pencil-$\lambda$, or complex-branch repairs, the formalization proves the amended theorems in full generality and provides machine-checked counterexamples to the literal printed expressions in [`Papers/arxiv_2411_08239/Errata.lean`](Papers/arxiv_2411_08239/Errata.lean) (documented in `## Formalization Notes`).

## Module Map

| Module | Source Correspondence | Main Declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_2411_08239.lean`](Papers/arxiv_2411_08239/) | Umbrella re-export | Re-exports all six submodules below |
| [`Papers/arxiv_2411_08239/Matrices.lean`](Papers/arxiv_2411_08239/Matrices.lean) | Eqs. (2.1), (2.2), (2.5), (2.7), (3.1), (3.3), (3.11) | `symmBandedToeplitz`, `hankelSet1`, `antiHankelSet2`, `hankelSetMixed`, `altSymmTridiag`, `altTridiag`, `altPentadiag`, `altBanded`, `modeSet1`, `modeSet2`, `modeMixed`, `modeAltEven`, `modeAltOdd`, `modeSet5`, orthogonality, linear independence, `symmBandedToeplitz_sub_hankelSet1_mulVec` |
| [`Papers/arxiv_2411_08239/GhostFolding.lean`](Papers/arxiv_2411_08239/GhostFolding.lean) | Proof reductions for Sections 2.1, 2.2, and 3.1 | `symmBandedToeplitz_sub_antiHankelSet2_mulVec`, `symmBandedToeplitz_add_hankelSetMixed_mulVec`, `eigValSet1_denom_ne_zero`, `eigValSet2_denom_ne_zero`, `eigValSetMixed_denom_ne_zero`, `altTridiagSchurCoeff`, `altTridiag_mulVec_modeAltEven`, `altTridiag_quad_coeff_ne_zero_of_isUnit` |
| [`Papers/arxiv_2411_08239/ToeplitzHankel.lean`](Papers/arxiv_2411_08239/ToeplitzHankel.lean) | Section 2.1: Theorem 2.1, Corollary 2.2, Remark 2.3 (Eqs. (2.5)–(2.6)) | `eigValSet1`, `eigVecSet1`, `eigBasisSet1`, `thm_set1`, `mem_range_eigValSet1_of_mulVec_eq`, `eigVecSet2`, `eigBasisSet2`, `thm_set2`, `mem_range_eigValSet2_of_mulVec_eq`, `eigValSetMixed`, `eigVecSetMixed`, `eigBasisSetMixed`, `remark_setMixed`, `mem_range_eigValSetMixed_of_mulVec_eq` |
| [`Papers/arxiv_2411_08239/AltTridiag.lean`](Papers/arxiv_2411_08239/AltTridiag.lean) | Sections 2.2 & 3.1: Theorem 2.4, Corollary 3.1 | `altTridiag_mulVec_modeAltOdd`, `eigValSet4Plus`, `eigValSet4Minus`, `eigVecSet4Norm`, `eigVecSet4`, `eigBasisSet4`, `thm_set4`, `mem_eigVals_set4_of_mulVec_eq`, `eigValSet3Plus`, `eigValSet3Minus`, `eigVecSet3Norm`, `eigVecSet3`, `eigBasisSet3`, `thm_set3`, `mem_eigVals_set3_of_mulVec_eq` |
| [`Papers/arxiv_2411_08239/AltBanded.lean`](Papers/arxiv_2411_08239/AltBanded.lean) | Sections 3.2 & 3.3: Theorem 3.2, Corollary 3.4 | `altBanded_mulVec_modeSet5`, `altPentadiag_mulVec_modeSet5`, `eigValSet5`, `eigVecSet5`, `eigVecSet5Total`, `thm_set5`, `thm_set5_total`, `thm_set5_pos`, `thm_set5_basis`, `eigValSet6`, `eigVecSet6`, `thm_set6`, `thm_set6_of_div_eq`, `thm_set6_pos`, `thm_set6_basis` |
| [`Papers/arxiv_2411_08239/Errata.lean`](Papers/arxiv_2411_08239/Errata.lean) | Counterexamples to literal formulas in `gmevp.tex` | `erratum_eq_h2_literal_ne_display`, `erratum_eq_set22_unshifted_freq`, `erratum_eq_set3_missing_lambda`, `erratum_eq_set3_zero_beta0`, `erratum_eq_set3_denom_zero`, `erratum_eq_set4_missing_lambda`, `erratum_eq_set5_neg_real_modulus`, `erratum_eq_set5_alpha1_zero`, `erratum_eq_set6_neg_real_modulus` |
