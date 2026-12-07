# A Complete Pair of Solvents of a Quadratic Matrix Pencil

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **V. G. Kurbatov and I. V. Kurbatova**, *"A complete pair of solvents of a quadratic matrix pencil"*, [`arXiv:2405.07210v1`](https://arxiv.org/abs/2405.07210) (submitted 12 May 2024).

## Formalization Notes

All references below are to the compiled LaTeX source (`RO.tex`) of V. G. Kurbatov and I. V. Kurbatova, *"A complete pair of solvents of a quadratic matrix pencil"*, [`arXiv:2405.07210v1`](https://arxiv.org/abs/2405.07210) (submitted 12 May 2024).

---

### 1. Converse of Proposition 19 (`RO.tex`, Section 4, lines 754–755)

- **Source statement (`arXiv:2405.07210v1`, lines 754–755)**:
  > *"Conversely. If there exists a Jordan representation of the matrix $\mathcal C$ such that each Jordan chain (corresponding to this Jordan representation) is contained either in $\mathcal M_1$ or in $\mathcal M_2$, then the subspaces $\mathcal M_1$ and $\mathcal M_2$ are invariant under $\mathcal A$ and yield the decomposition of the space $\mathbb C^{2n}$ into the direct sum $\mathbb C^{2n}=\mathcal M_1\oplus\mathcal M_2$."*
  (Also note that $\mathcal A$ in line 754 is a typographical slip for $\mathcal C$.)

- **Note**:
  Requiring only that every chain of the Jordan basis lies in $\mathcal M_1 \cup \mathcal M_2$—without requiring $\mathcal M_1$ and $\mathcal M_2$ to be the linear spans of two complementary subfamilies of the Jordan chains—does not imply either invariance or direct-sum complementarity. Specifically, consider the $2 \times 2$ companion matrix
  $$\mathcal C_1 = \begin{pmatrix} 0 & 1 \\ -2 & 3 \end{pmatrix}$$
  ($n = 1$, $B = (-3)$, $C = (2)$) with distinct eigenvalues $\lambda_1 = 1$, $\lambda_2 = 2$ and eigenvectors $h_1 = (1, 1)^{\mathsf{T}}$, $h_2 = (1, 2)^{\mathsf{T}}$:
  1. Taking $\mathcal M_1 = \mathbb C^2$ and $\mathcal M_2 = \mathrm{span}\{h_1\}$ (a proper $1$-dimensional subspace), every chain of $\{h_1, h_2\}$ lies in $\mathcal M_1 \cup \mathcal M_2$ and both subspaces are $\mathcal C_1$-invariant, yet $\mathcal M_1 \cap \mathcal M_2 = \mathrm{span}\{h_1\} \neq \{0\}$ so $\mathbb C^2 \neq \mathcal M_1 \oplus \mathcal M_2$. (In $\mathbb C^4$ for $n = 2$ with distinct-eigenvalue eigenvectors $h_1, h_2, h_3, h_4$, taking the proper subspaces $\mathcal M_1 = \mathrm{span}\{h_1, h_2, h_3\}$ and $\mathcal M_2 = \mathrm{span}\{h_1\}$ makes both $\mathcal C_1$-invariant with every chain in $\mathcal M_1 \cup \mathcal M_2$ while $\mathcal M_1 \cap \mathcal M_2 \neq \{0\}$.)
  2. Taking $\mathcal M_1 = \mathbb C^2$ and $\mathcal M_2 = \mathrm{span}\{h_1 + h_2\}$, every chain lies in $\mathcal M_1 \cup \mathcal M_2$, yet $\mathcal M_2$ is not $\mathcal C_1$-invariant because $\mathcal C_1(h_1 + h_2) = h_1 + 2 h_2 \notin \mathrm{span}\{h_1 + h_2\}$ (and in $\mathbb C^4$ with $\mathcal M_1 = \mathrm{span}\{h_1, h_2, h_3\}$ and $\mathcal M_2 = \mathrm{span}\{h_1 + h_4\}$, $\mathbb C^4 = \mathcal M_1 \oplus \mathcal M_2$ holds with proper subspaces while $\mathcal M_2$ fails to be $\mathcal C_1$-invariant).

- **Lean counterexample & sharp amended theorem**:
  - Counterexamples on $\mathcal C_1 = \begin{pmatrix} 0 & 1 \\ -2 & 3 \end{pmatrix}$: [`erratum_choice_of_M_converse_counterexample`](Papers/arxiv_2405_07210/CompletePairsAndSymmetries.lean#L584).
  - Repaired partition converse (matching the algorithm described at line 804 of `RO.tex`, where the set of Jordan chains is partitioned into two parts and $\mathcal M_1, \mathcal M_2$ are defined as their spans): [`invariant_and_isCompl_of_jordanChainBasis_partition`](Papers/arxiv_2405_07210/CompletePairsAndSymmetries.lean#L513).

---

### 2. Displayed Factorization Sign in Example 2 (`RO.tex`, Section 4, line 780)

- **Source statement (`arXiv:2405.07210v1`, lines 763–785)**:
  Example 2 introduces the pencil $L(\lambda) = \lambda^2 \mathbf 1 - J$ with $J = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$ (line 765), and then writes at line 780:
  $$\lambda^2 \mathbf 1 + J = (\lambda \mathbf 1 + X)(\lambda \mathbf 1 - X),$$
  concluding at line 784 that $X^2 = J$.

- **Note**:
  For $B = \mathbf 0$ and $C = -J$, a right solvent satisfies $X^2 - J = \mathbf 0$, i.e., $X^2 = J$, and Theorem 4 yields
  $$\lambda^2 \mathbf 1 - J = (\lambda \mathbf 1 + X)(\lambda \mathbf 1 - X).$$
  The plus sign in $\lambda^2 \mathbf 1 + J$ at line 780 is a sign typo in the intermediate displayed equation (the target equation $X^2 = J$ in line 784 and the nonexistence conclusion are unaffected).

- **Lean formalization**:
  Proved in [`not_exists_isRightSolvent_jordanTwo`](Papers/arxiv_2405_07210/CompletePairsAndSymmetries.lean#L772) via Bézout factorization ([`isFactorization_neg_add_of_isRightSolvent`](Papers/arxiv_2405_07210/Basic.lean#L262)).

---

### 3. Sign of the Unique Right Solvent in Example 3 (`RO.tex`, Section 4, line 801)

- **Source statement (`arXiv:2405.07210v1`, lines 789–802)**:
  For the scalar differential equation $x''(t) + 2x'(t) + x(t) = f(t)$ ($1 \times 1$ matrices $B = (2)$, $C = (1)$), line 801 states:
  > *"Nevertheless, one right solvent exists, it is $X = 1$; therefore, by Theorem 4, the pencil possesses a factorization."*

- **Note**:
  The right solvent equation is $X^2 + B X + C = X^2 + 2X + 1 = (X + 1)^2 = \mathbf 0$. Thus $X = (-1)$ is the unique right solvent (yielding $L(\lambda) = (\lambda + 1)^2$), whereas $X = (1)$ gives $1^2 + 2 \cdot 1 + 1 = 4 \neq 0$ and is not a right solvent.

- **Lean counterexample & amended theorem**:
  - Disproof at $X = (1)$: [`counterexample3_not_isRightSolvent_one`](Papers/arxiv_2405_07210/CompletePairsAndSymmetries.lean#L846).
  - Uniqueness of $X = (-1)$ and nonexistence of a complete pair: [`counterexample3_isRightSolvent_iff`](Papers/arxiv_2405_07210/CompletePairsAndSymmetries.lean#L820) and [`counterexample3_not_exists_isCompletePair`](Papers/arxiv_2405_07210/CompletePairsAndSymmetries.lean#L856).

## Source & Attribution

- **Title**: *A complete pair of solvents of a quadratic matrix pencil*
- **Author(s)**: V. G. Kurbatov, I. V. Kurbatova
- **Copyright**: Copyright © 2024 V. G. Kurbatov, I. V. Kurbatova (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.07210 (`arXiv:2405.07210v1`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Formalized theory**: All definitions, theorems, propositions, lemmas, corollaries, remarks, and mathematical examples across Sections 1–5 of `arXiv:2405.07210v1`:
  1. Quadratic matrix pencils $L(\lambda) = \lambda^2 \mathbf{1} + \lambda B + C$, resolvent $R_\lambda$, resolvent set $\rho(B, C)$, spectrum $\sigma(B, C)$, left and right solvents, linear factorizations, Bézout's factorization theorem, Krein–Langer and Perov resolvent identities, and Liouville's disjoint-spectrum completeness theorem.
  2. Riesz–Dunford functional calculus $\psi(f)$ and $\chi(f)$ via contour integration, limits at infinity and initial values $U(0) = \mathbf{0}$, $U'(0) = \mathbf{1}$, companion-matrix exponential representation, global unique existence and variation-of-constants solution formulas for $x''(t) + B x'(t) + C x(t) = f(t)$, and Perov's complete-pair reduction.
  3. Companion matrix $\mathcal{C}_1$, its resolvent and spectrum, Jordan chains for matrices, pencils, and right solvents, exponential-polynomial differential-equation equivalence, invariant-subspace characterization of right solvents, characterization of $\mathcal{A}$-invariant subspaces as spans of Jordan chains (including non-maximal prefixes), construction $X = X_2 X_1^{-1}$, non-invertibility obstructions, and condition numbers including Van Loan's bound $\nu(X, t) \ge t \lVert X \rVert$.
  4. Direct-sum invariant-subspace characterization of complete pairs, Jordan-chain basis splitting and its sharp partition converse (with Lean counterexamples to the unpartitioned converse), nonexistence examples (nilpotent Jordan block and double-root scalar pencil), $\binom{2n}{n}$ splitting enumeration, quotient-space parametrization of equal-size Jordan blocks, maximum condition number, reality of solvents under conjugation closure, and four-fold gyroscopic spectral symmetries.
- **Scope boundary on Section 5 numerical runs**: Examples 4, 5, and 6 (and Figures 1–8) report empirical floating-point computations carried out in Wolfram Mathematica (comparing 16-digit and 100-digit evaluations of $U(1)$). The formalization proves the exact structural theorems underlying those examples—condition-number definitions and inequalities, reality of solvents constructed from conjugate-closed eigenvector families for real/Hermitian pencils, and invariance of gyroscopic spectra under $\lambda \mapsto \overline{\lambda}$, $\lambda \mapsto -\lambda$, and $\lambda \mapsto -\overline{\lambda}$—while leaving floating-point numerical runs unformalized.

## Module Architecture

| Module | Sections | Lines | Summary |
|:--- |:--- |:---: |:--- |
| [`Papers/arxiv_2405_07210.lean`](Papers/arxiv_2405_07210/) | — | 71 | Top-level public umbrella module |
| [`Papers/arxiv_2405_07210/Basic.lean`](Papers/arxiv_2405_07210/Basic.lean) | §§1–2 | 1,033 | Quadratic pencils, solvents, factorizations, resolvent identities, Liouville completeness, $\mathcal{C}_1$ resolvent/spectrum, `colSpan`, Jordan chains |
| [`Papers/arxiv_2405_07210/CompanionAndODE.lean`](Papers/arxiv_2405_07210/CompanionAndODE.lean) | §§1–2 | 1,324 | Contour integrals $\psi(f), \chi(f)$, $U(0)=\mathbf{0}, U'(0)=\mathbf{1}$, companion exponential, second-order IVP solution, Perov formulas |
| [`Papers/arxiv_2405_07210/JordanAndSubspaces.lean`](Papers/arxiv_2405_07210/JordanAndSubspaces.lean) | §§2–3 | 1,301 | Jordan chains and exponential polynomials, $\mathcal{C}_1$-invariant subspaces, $X = X_2 X_1^{-1}$, singular $X_1$ example, $\varkappa(A)$ and $\nu(X, t) \ge t\lVert X\rVert$ |
| [`Papers/arxiv_2405_07210/CompletePairsAndSymmetries.lean`](Papers/arxiv_2405_07210/CompletePairsAndSymmetries.lean) | §§4–5 | 1,483 | Complete pairs via $\mathcal{M}_1 \oplus \mathcal{M}_2$, chain-splitting forward/converse/counterexample, nonexistence examples, $\binom{2n}{n}$ count, quotient space, real & gyroscopic symmetries |

## Paper-to-Lean Correspondence

| Source (`arXiv:2405.07210v1`) | Lean Declaration(s) | Module | Notes |
|:--- |:--- |:--- |:--- |
| Section 1, Definition 1 (pencil, $R_\lambda$, $\rho$, $\sigma$) | `quadPencil`, `pencilResolvent`, `pencilResolventSet`, `pencilSpectrum` | `Basic.lean` | With `_def` and `@[simp]` API |
| Section 1, Eqs. (3)–(6) ($\psi(f), \chi(f), U(t), U'(t)$) | `psiCycle`, `chiCycle`, `psi`, `chi`, `propagatorU`, `propagatorU'`, `psi_eq_psiCycle`, `chi_eq_chiCycle` | `CompanionAndODE.lean` | Contour-independent holomorphic calculus |
| Section 1, Proposition 1 | `propagatorU_zero`, `propagatorU'_zero`, `tendsto_pencilResolvent_cocompact`, `tendsto_smul_pencilResolvent_cocompact`, `tendsto_sq_smul_pencilResolvent_cocompact` | `CompanionAndODE.lean` | $U(0) = \mathbf{0}$, $U'(0) = \mathbf{1}$, $\infty$-limits |
| Section 1, Theorem 2 | `existsUnique_secondOrder_ode_solution`, `exp_smul_companionMatrix_eq` | `CompanionAndODE.lean` | Global unique IVP solution and $x, x'$ formulas |
| Section 1, Definitions 2–3 (solvent, factorization) | `IsRightSolvent`, `IsLeftSolvent`, `IsFactorization`, `isRightSolvent_and_isLeftSolvent_of_isFactorization` | `Basic.lean` | With `_def` lemmas |
| Section 1, Proposition 3 | `pencilSpectrum_eq_union_of_isFactorization` | `Basic.lean` | $\sigma(B, C) = \sigma(X) \cup \sigma(Y)$ |
| Section 1, Theorem 4 | `isFactorization_neg_add_of_isRightSolvent` | `Basic.lean` | Bézout factorization |
| Section 1, Definition 4 | `IsCompletePair`, `IsCompletePair.symm` | `Basic.lean` | Complete pair of right solvents |
| Section 1, Lemma 5 | `sq_sub_sq_add_mul_sub_eq_zero_of_isRightSolvent` | `Basic.lean` | $(X^2 - Z^2) + B(X - Z) = \mathbf{0}$ |
| Section 1, Proposition 6 | `pencilResolvent_mul_sub_eq_inv_sub_inv` | `Basic.lean` | Krein–Langer resolvent identity |
| Section 1, Theorem 7 | `perov_factorization_and_resolvent` | `Basic.lean` | Complete-pair factorization and partial fractions |
| Section 1, Corollary 8 | `pencilSpectrum_eq_union_of_isCompletePair` | `Basic.lean` | $\sigma(B, C) = \sigma(X) \cup \sigma(Z)$ |
| Section 1, Theorem 9 | `isCompletePair_of_disjoint_spectrum` | `Basic.lean` | Liouville completeness criterion |
| Section 1, Theorem 10 | `psi_eq_of_isCompletePair`, `chi_eq_of_isCompletePair`, `psiCycle_eq_of_isCompletePair`, `chiCycle_eq_of_isCompletePair` | `CompanionAndODE.lean` | Splitting of $\psi(f)$ and $\chi(f)$ |
| Section 1, Corollary 11 | `propagatorU_eq_of_isCompletePair`, `propagatorU'_eq_of_isCompletePair` | `CompanionAndODE.lean` | $U(t)$ and $U'(t)$ via $e^{Xt}$ and $e^{Zt}$ |
| Section 2, Companion matrix $\mathcal{C}_1$ & Remark 1 | `companionMatrix`, `secondOrder_ode_iff_companion_ode` | `Basic.lean`, `CompanionAndODE.lean` | First-order companion reduction |
| Section 2, Proposition 12 & Corollary 13 | `resolventSet_companionMatrix`, `spectrum_companionMatrix`, `resolvent_companionMatrix_eq`, `pencilResolvent_eq_corner_resolvent_companionMatrix` | `Basic.lean` | Companion resolvent and spectrum |
| Section 2, Eq. (13) & Definition 5 | `IsMatrixJordanChain`, `IsMaximalMatrixJordanChain`, `IsPencilJordanChain` | `Basic.lean` | Matrix and pencil Jordan chains |
| Section 2, Remark 2 | `jordanExpPoly`, `isPencilJordanChain_iff_expPoly_solves_ode` | `JordanAndSubspaces.lean` | Exponential-polynomial ODE solutions |
| Section 2, Proposition 14 | `companionChainLift`, `isPencilJordanChain_iff_companionMatrix` | `JordanAndSubspaces.lean` | Companion chain lift |
| Section 2, Proposition 15 | `isPencilJordanChain_of_isRightSolvent` | `JordanAndSubspaces.lean` | Solvent Jordan chains are pencil Jordan chains |
| Section 3, Theorem 16 | `isRightSolvent_iff_invariant_colSpan` | `CompletePairsAndSymmetries.lean` | $\mathcal{C}_1$-invariance of $\mathrm{span}\binom{\mathbf{1}}{X}$ |
| Section 3, Proposition 17 & Remark 3 | `invariant_iff_span_jordanChains`, `span_jordanChainPrefix_invariant`, `IsMatrixJordanChain.prefix` | `JordanAndSubspaces.lean` | Invariant subspaces and non-maximal prefixes |
| Section 3, $X = X_2 X_1^{-1}$ & Example 1 | `isRightSolvent_mul_inv_of_invariant`, `not_eq_colSpan_fromRows_one_of_not_isUnit`, `example_X1_not_invertible` | `JordanAndSubspaces.lean` | $X = X_2 X_1^{-1}$ and singular $X_1$ example |
| Section 3, Condition numbers & Van Loan bound | `condNumber`, `expCondNumber`, `vanLoan_expCondNumber_ge` | `JordanAndSubspaces.lean` | $\nu(X, t) \ge t \lVert X \rVert$ |
| Section 4, Theorem 18 | `isCompletePair_iff_invariant_and_isCompl` | `CompletePairsAndSymmetries.lean` | $\mathbb{C}^{2n} = \mathcal{M}_1 \oplus \mathcal{M}_2$ |
| Section 4, Proposition 19 | `exists_jordanChainBasis_of_invariant_isCompl`, `invariant_and_isCompl_of_jordanChainBasis_partition`, `erratum_choice_of_M_converse_counterexample` | `CompletePairsAndSymmetries.lean` | Forward, sharp partition converse, and counterexample (see `## Formalization Notes`) |
| Section 4, Example 2 | `not_exists_isRightSolvent_jordanTwo` | `CompletePairsAndSymmetries.lean` | No right solvent for $\lambda^2 \mathbf{1} - J$ (see `## Formalization Notes`) |
| Section 4, Example 3 | `counterexample3_isHermitian`, `counterexample3_isRightSolvent_iff`, `counterexample3_not_isRightSolvent_one`, `counterexample3_not_exists_isCompletePair` | `CompletePairsAndSymmetries.lean` | Unique right solvent $X = -1$ (see `## Formalization Notes`) |
| Section 4, Splitting count & Remark 4 | `card_splitting_subsets`, `even_choose_two_mul`, `card_unordered_splitting_pairs`, `isMatrixJordanChain_of_quotient_ne_zero`, `quotient_linearIndependent_iff_jordanChains` | `CompletePairsAndSymmetries.lean` | $\binom{2n}{n}$ splittings and $\ker(N^r)/\ker(N^{r-1})$ |
| Section 5, Examples 4, 5, 6 | `matrixCondNumber`, `pairMaxCondNumber`, `conjMatrix`, `conjVec`, `real_solvent_of_conj_invariant`, `real_completePair_of_span_conjVec_closed`, `pencilSpectrum_gyroscopic_symm`, `spectrum_companionMatrix_gyroscopic_symm` | `CompletePairsAndSymmetries.lean` | $\varkappa_{\max}$, real solvents, and 4-fold gyroscopic symmetry |
