# Formalization of *The Pascal Matrix, Commuting Tridiagonal Operators and Fourier Algebras* (`arXiv:2407.21680`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record discrepancies encountered between literal statements in the compiled source `main.tex` (W. Riley Casper & Ignacio Zurrián, *The Pascal Matrix, Commuting Tridiagonal Operators and Fourier Algebras*, `arXiv:2407.21680`, DOI `https://doi.org/10.1016/j.laa.2025.09.023`) and their formalized versions. Every item below refers strictly to the compiled source paper and is backed by both a compiling Lean 4 counterexample on canonical carriers and an amended theorem proved under standard Lean axioms.

---

### 1. Definition 2.1 (`main.tex`, lines 430–434)

- **Source statement**: A function $\psi : \mathbb{N} \times \mathbb{N} \to \mathbb{R}$ is called bispectral if there exist difference operators $L(x, \delta_x)$ and $R(y, \delta_y)$ and complex-valued functions $f(x)$ and $g(y)$ on $\mathbb{N}$ satisfying
  $$L(x, \delta_x) \cdot \psi(x, y) = g(y)\psi(x, y) \quad\text{and}\quad R(y, \delta_y) \cdot \psi(x, y) = f(x)\psi(x, y).$$
- **Note**: Unlike the classical Duistermaat–Grünbaum definition (cited in `[DG]`), no non-constancy or non-scalar-action condition is imposed on $L, R, f, g$. Choosing $L = 0$, $R = 0$, $f = 0$, and $g = 0$ satisfies both equations for *every* kernel $\psi : \mathbb{N} \times \mathbb{N} \to \mathbb{R}$, including $\psi = 0$ and constant functions.
- **Lean counterexample (`Papers/arxiv-2407.21680/Bispectrality.lean`)**:
  - `isBispectralKernel_every` proves `∀ ψ : ℕ → ℕ → ℝ, IsBispectralKernel ψ`.
- **Amended formulation (`Papers/arxiv-2407.21680/Bispectrality.lean`)**:
  - `IsNontriviallyBispectralKernel` adds the non-scalar conditions `∀ c : ℂ, ∃ x y, ((actLeftKernel L ψ x y : ℝ) : ℂ) ≠ c * (ψ x y : ℂ)` and `∀ c : ℂ, ∃ x y, ((actRightKernel M ψ x y : ℝ) : ℂ) ≠ c * (ψ x y : ℂ)`.
  - `not_isNontriviallyBispectralKernel_zero` and `not_isNontriviallyBispectralKernel_const_one` show that `0` and `(x, y) ↦ 1` fail the strengthened definition, while `isNontriviallyBispectralKernel_pascalKernel` verifies it for the Pascal kernel $\psi(x, y) = \binom{x}{y}$.

---

### 2. Equation (2.3) (`main.tex`, lines 547–550)

- **Source statement**:
  $$\sum_{y \in \mathbb{N}} (-1)^y \binom{x}{y} \binom{y}{x'} = \begin{cases} 1, & x = x', \\ 0, & \text{otherwise.} \end{cases}$$
- **Note**: When $x = x'$, the only nonzero term in the sum is $y = x$, which evaluates to $(-1)^x$, not $1$. Thus the diagonal entry carries a factor $(-1)^x$. Equivalently, including $(-1)^{x'}$ inside the summand as $(-1)^{y + x'}$ yields $\delta_{x, x'}$.
- **Lean counterexamples (`Papers/arxiv-2407.21680/FourierAlgebra.lean`)**:
  - `not_literal_orthogonal_finset` and `not_literal_orthogonal_tsum` refute the literal equality over $\mathbb{R}$ at $x = x' = 1$, where the sum equals $-1 \neq 1$.
- **Amended theorems**:
  - `Nat.sum_alternating_choose_mul_choose` (`PaperLib/LinearAlgebra/Matrix/PascalMatrix.lean`), `hasSum_alternating_choose_mul_choose`, and `tsum_alternating_choose_mul_choose` (`Papers/arxiv-2407.21680/FourierAlgebra.lean`) establish the exact identity $\sum_{y=0}^\infty (-1)^y \binom{x}{y}\binom{y}{x'} = (-1)^x \delta_{x, x'}$.
  - `Nat.sum_alternating_add_choose_mul_choose`, `hasSum_alternating_add_choose_mul_choose`, and `tsum_alternating_add_choose_mul_choose` prove $\sum_{y=0}^\infty (-1)^{y + x'} \binom{x}{y}\binom{y}{x'} = \delta_{x, x'}$.

---

### 3. Equations (2.4)–(2.5) (`main.tex`, lines 557–560)

- **Source statement**: For intertwined operators $L \cdot \psi = R \cdot \psi$,
  $$a_\ell(x) = \sum_{k=-n}^n \sum_{y=0}^\infty (-1)^y b_k(y) \binom{y}{x+\ell} \binom{x}{y+k}, \qquad b_\ell(y) = \sum_{j=-m}^m \sum_{x=0}^\infty (-1)^x a_j(x) \binom{y+\ell}{x} \binom{x+j}{y}.$$
- **Note**: Applying the corrected orthogonality identity from Item 2 introduces $(-1)^{x+\ell}$ on the right-hand side for $a_\ell(x)$ and $(-1)^{y+\ell}$ on the right-hand side for $b_\ell(y)$; both sign factors are omitted in lines 558–559 (line 552 also writes $\delta_u^k$ for $\delta_y^k$ as a typographical slip).
- **Lean counterexamples (`Papers/arxiv-2407.21680/FourierAlgebra.lean`)**:
  - `not_literal_coeff_inversion_left` takes $L = M = 1$ (identity operator, bandwidth $n = 0$), $\ell = 0$, and $x = 1$, where $a_0(1) = 1$ while the unsigned right-hand side evaluates to $-1$.
  - `not_literal_coeff_inversion_right` takes $L = M = 1$ (bandwidth $m = 0$), $\ell = 0$, and $y = 1$, where $b_0(1) = 1$ while the unsigned right-hand side evaluates to $-1$.
- **Amended theorems (`Papers/arxiv-2407.21680/FourierAlgebra.lean`)**:
  - `diffOpCoeff_left_eq_sum`, `diffOpCoeff_left_eq_tsum`, `diffOpCoeff_right_eq_sum`, and `diffOpCoeff_right_eq_tsum` restore `(-1) ^ ((x : ℤ) + ℓ).toNat` and `(-1) ^ ((y : ℤ) + ℓ).toNat` respectively.

---

### 4. Equation (2.6) (`main.tex`, lines 570–574)

- **Source statement**:
  $$\sum_{x=0}^\infty (-1)^x x^n \binom{y+\ell}{x} \binom{x}{y} = \sum_{0 \le i_1 \le \dots \le i_\ell \le n-\ell} \left(\prod_{j=0}^\ell (y+j)^{i_{j+1}-i_j+1}\right), \qquad i_0 = 1,\; i_{\ell+1} = n - \ell.$$
- **Note**: As a specialization of Equation (2.5) to $L = x^n$ and $M = b_\psi(x^n)$, the identity inherits the omitted sign factor $(-1)^{y+\ell}$ on the left-hand side.
- **Lean counterexamples (`Papers/arxiv-2407.21680/FourierAlgebra.lean`)**:
  - `not_literal_fubar_finset` and `not_literal_fubar_tsum` evaluate both sides at $n = 0$, $\ell = 0$, $y = 1$: the left-hand sum equals $\sum_{x=0}^1 (-1)^x \binom{1}{x}\binom{x}{1} = -1$, whereas the right-hand sum equals $1^0 = 1$.
- **Amended theorems (`Papers/arxiv-2407.21680/FourierAlgebra.lean`)**:
  - `sum_alternating_pow_choose_mul_choose` and `tsum_alternating_pow_choose_mul_choose` establish the identity with the prefactor `(-1) ^ (y + ℓ)` on the left-hand side over any commutative ring and over $\mathbb{R}$ as an infinite sum.

## Source & Attribution

- **Title**: *The Pascal Matrix, Commuting Tridiagonal Operators and Fourier Algebras*
- **Author(s)**: W. Riley Casper, Ignacio Zurrián
- **Copyright**: Copyright © 2026 W. Riley Casper, Ignacio Zurrián (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.21680 (`arXiv:2407.21680v2`); DOI: https://doi.org/10.1016/j.laa.2025.09.023; *Linear Algebra and its Applications* (Publication Date: 2026-01-01)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes the mathematical definitions, constructions, proofs, and theorems of W. Riley Casper and Ignacio Zurrián's paper (`main.tex`) inside `namespace Papers.arxiv_2407_21680` and exports them through `Papers/arxiv-2407.21680.lean`.

- **Axiom status**: Every declaration across all modules in `Papers/arxiv-2407.21680/` and its shared Pascal-matrix dependencies is proved strictly **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` and zero extra axioms.
- **Formalized scope**:
  - **Section 1 (Introduction)**: Main Theorem on commutation of the semi-infinite symmetric Pascal matrix $T$ with the Jacobi matrices $J, \widetilde{J}$ and of the finite $N \times N$ Pascal matrix $T_N$ with $J_N$; classification of finite-bandwidth matrix pairs $(A, B)$ satisfying $A \Psi = \Psi B$ and characterization of finite-order linear relations among binomial coefficients; simple spectrum of $J_N$ and shared eigenbases with $T_N$; involution action of the binomial transform on $J_N$-eigenvectors.
  - **Section 2 (Bispectrality and Fourier algebras)**: discrete difference operators on $\mathbb{N} \to R$, semi-infinite matrix representation $\pi(L)$, transpose $*$-anti-involution, bispectrality definition (with non-scalar nondegeneracy repair), bispectrality of $\psi(x, y) = \binom{x}{y}$ (Theorem 2.2), matrix intertwining equivalence, bispectral and Fourier subalgebras, generalized Fourier anti-isomorphism $b_\psi$ (Lemma 2.4) and generator images, alternating binomial orthogonality and coefficient inversion (with sign repairs), power expansion of $(y + (y + 1)\delta_y)^n$ and its alternating binomial identity, and full Fourier-algebra generator/polynomial structure (Theorem 2.5 via the Helou–Sellers binomial determinant).
  - **Section 3 (Matrices commuting with Pascal's matrix)**: LU factorization $T = \Psi \Psi^{\mathsf{T}}$ (Equation (3.1)), Fourier-algebra commutation criterion (Theorem 3.1), explicit lifts $L, \widetilde{L}$ and their Fourier images, semi-infinite Pascal–Jacobi commutation (Theorem 3.2), finite truncation commutation (Theorem 3.3), dual commuting pair $(b_\psi(J_N), S_N)$ with $S_N = \Psi_N^{\mathsf{T}} \Psi_N = \Lambda_N T_N^{-1} \Lambda_N$ (Proposition 3.4 and Equations (3.2)–(3.3)).
  - **Section 4 (Spectra and the binomial transform)**: similarity identity $\Psi_N^{-1} J_N \Psi_N = -\Lambda_N J_N \Lambda_N + (N^2 - 1) I_N$ (Equation (4.1)), spectral reflection of $J_N$ under $B_N = \Psi_N \Lambda_N$ (Theorem 4.1), odd-$N$ middle eigenvalue $(N^2 - 1)/2$ (Corollary 4.2), reciprocal eigenvalue symmetry $\lambda \mapsto \lambda^{-1}$ and positivity for $T_N$ (Corollary 4.3), eigenvalue $1$ of $T_N$ for odd $N$ (Remark 4.4), explicit $\pm 1$-eigenbasis of $B_N$ with trace determination of the odd-$N$ middle eigenvalue $c = 1$ (Proposition 4.5), and the rational three-term recurrence for the odd-$N$ middle eigenvector (Equation (4.2)), lifted to every characteristic-zero field.
  - **Section 5 (Numerical diagonalization — theoretical spectral claims)**: simple spectrum of $J_N$ and shared orthonormal eigenbasis pairing between $J_N$ and $T_N$ (`main.tex`, lines 951–955).
- **Explicit omissions**:
  - The Section 5 empirical numerical experiment (Figure 1, lines 957–996), comparing 64-bit LAPACK/NumPy floating-point eigenvectors against 200-digit `mpmath` computations at $N = 15$, is an experimental benchmark rather than a theorem and is omitted.
  - The unproved prose remark in Section 5 (line 966) asserting that $T_N$ itself has simple spectrum is not assumed or formalized (the shared-eigenbasis argument only requires simple spectrum of $J_N$, which is proved unconditionally).
  - Uncompiled draft material inside `comment` blocks (`main.tex`, lines 904–946 and 1001–1052) and `%`-commented lines are excluded from the compiled source scope and omitted.

## Shared Mathematical Foundations

Paper-independent carriers and combinatorial prerequisites are formalized in:

- `PaperLib.LinearAlgebra.Matrix.PascalMatrix`: alternating binomial orthogonality (`Nat.sum_alternating_choose_mul_choose`, `Nat.sum_alternating_add_choose_mul_choose`), involutive sequence and finite-matrix binomial transforms (`Function.binomialTransformSeq`, `Matrix.binomialTransformMatrix`), finite Pascal matrices (`Matrix.lowerPascal`, `Matrix.upperPascal`, `Matrix.symmPascal`, `Matrix.dualPascal`, `Matrix.altSignDiag`) with LU factorization, positivity/positive-definiteness (`Matrix.posDef_symmPascal`), and signed dual inversion (`Matrix.dualPascal_eq_altSignDiag_mul_inv_symmPascal`), together with semi-infinite row-finite/column-finite matrix multiplication (`Matrix.semiInfMul`), finite-bandwidth subalgebras (`Matrix.finiteBandwidthSubalgebra`), and semi-infinite Pascal matrices (`Matrix.lowerPascalInf`, `Matrix.symmPascalInf`, `Matrix.altSignDiagInf`, `Matrix.binomialTransformInf`).
- `PaperLib.LinearAlgebra.Determinant.ShiftedBinomial`: Helou–Sellers shifted-binomial determinant `Matrix.det_shiftedBinomialPoly` ($\det\bigl(\binom{x + \delta + j}{i}\bigr)_{0 \le i, j < n} = 1$) and unique polynomial solution `Polynomial.existsUnique_poly_of_sum_mul_choose_eq`.

## Module Structure & Source Correspondence

All paper-specific declarations live inside `namespace Papers.arxiv_2407_21680`:

| Module | Source sections & items | Key Lean declarations |
|:--- |:--- |:--- |
| `Papers/arxiv-2407.21680.lean` | Root export module | Re-exports all six paper modules |
| `Papers/arxiv-2407.21680/JacobiMatrices.lean` | Sec. 1, Sec. 3.1 ($J, \widetilde{J}, J_N$), Sec. 4–5 simple spectrum & shared eigenbasis (lines 312–338, 650–747, 852–859, 951–955) | `pascalJacobiInf`, `pascalCubicJacobiInf`, `pascalJacobiPencilInf`, `pascalJacobi`, `finrank_eigenspace_pascalJacobi_eq_one_iff`, `pascalJacobiSortedEig`, `strictMono_pascalJacobiSortedEig`, `squarefree_charpoly_pascalJacobi`, `pascalJacobiSortedBasis`, `orthonormalEigenbasis_shared_of_commute_pascalJacobi`, `commute_pascalJacobi_symmPascal_three_witness` |
| `Papers/arxiv-2407.21680/DifferenceOperators.lean` | Sec. 2.1 difference operators, $\pi(L)$, $L^*$, diagonal coefficients (lines 407–428) | `extendZeroSeq`, `differenceSubalgebra`, `mulDiffOp`, `coordDiffOp`, `shiftDiffOp`, `adjShiftDiffOp`, `diffOpMatrix`, `diffOpRcfAlgEquiv`, `instStarRingDifferenceSubalgebra`, `diffOpMatrix_star`, `diffOpCoeff`, `exists_eq_sum_diffOpCoeff` |
| `Papers/arxiv-2407.21680/Bispectrality.lean` | Sec. 2.1–2.2 Def. 2.1, Thm. 2.2, bispectral/Fourier algebras, Lemma 2.4, Eq. (2.2) (lines 430–540) | `actLeftKernel`, `actRightKernel`, `IsBispectralKernel`, `isBispectralKernel_every`, `IsNontriviallyBispectralKernel`, `pascalKernel`, `actRightKernel_pascalKernel_eigen`, `actLeftKernel_pascalKernel_eigen`, `isNontriviallyBispectralKernel_pascalKernel`, `actLeftKernel_eq_actRightKernel_iff_semiInfMul`, `leftFourierSubalgebra`, `rightFourierSubalgebra`, `pascalFourierMap`, `pascalFourierAlgEquiv`, `adjoin_le_leftFourierSubalgebra`, `adjoin_le_rightFourierSubalgebra` |
| `Papers/arxiv-2407.21680/FourierAlgebra.lean` | Sec. 2.2 Eq. (2.3), Eq. (2.4)–(2.5), Eq. (2.6), Thm. 2.5, Sec. 1 intertwining classification (lines 342–350, 546–618) | `intBinom`, `hasSum_alternating_choose_mul_choose`, `tsum_alternating_choose_mul_choose`, `diffOpCoeff_left_eq_sum`, `diffOpCoeff_right_eq_sum`, `coordDiffOp_add_mul_shiftDiffOp_pow`, `sum_alternating_pow_choose_mul_choose`, `leftFourierSubalgebra_eq_adjoin`, `rightFourierSubalgebra_eq_adjoin`, `eq_pascalFourierAlgEquiv_of_generators`, `fourierAlgebra_pascalKernel_main`, `semiInfMul_lowerPascalInf_classification`, `binomial_linear_relation_mem_adjoin`, `adjShiftDiffOp_not_mem_leftFourierSubalgebra`, plus compiling literal disproofs `not_literal_*` |
| `Papers/arxiv-2407.21680/CommutingMatrices.lean` | Sec. 1 Main Thm., Sec. 3 Thm. 3.1, Thm. 3.2, Thm. 3.3, Sec. 3.2 Prop. 3.4, Eq. (3.2)–(3.3), Sec. 4 opening Eq. (4.1) (lines 312–334, 621–831) | `semiInfMul_diffOpMatrix_symmPascalInf_comm_iff`, `pascalJacobiDiffOp`, `pascalCubicJacobiDiffOp`, `semiInfMul_pascalJacobiInf_symmPascalInf`, `semiInfMul_pascalCubicJacobiInf_symmPascalInf`, `commute_symmPascal_pascalJacobi`, `symmPascal_commutes_jacobi_main`, `fourierPascalJacobi`, `fourierPascalJacobi_eq`, `inv_lowerPascal_mul_pascalJacobi_mul_lowerPascal`, `pascalJacobi_mul_binomialTransformMatrix`, `commute_fourierPascalJacobi_dualPascal`, `commuting_pascal_three_int_witness` |
| `Papers/arxiv-2407.21680/Spectra.lean` | Sec. 4 Thm. 4.1, Cor. 4.2, Cor. 4.3, Rem. 4.4, Prop. 4.5, Eq. (4.2), Sec. 5 shared eigenbasis pairing (lines 338, 375–381, 833–902, 953–955) | `hasEigenvector_pascalJacobi_binomialTransform`, `hasEigenvalue_pascalJacobi_refl_iff`, `pascalJacobiSortedEig_rev`, `pascalJacobiSortedEig_middle`, `hasEigenvalue_pascalJacobi_middle_iff`, `hasEigenvector_symmPascal_binomialTransform`, `eigenvalue_symmPascal_pos`, `sortedBasis_symmPascal_binomialTransform`, `binomialEigenvectorBasis`, `binomialTransformMatrix_mulVec_middle_real`, `binomialEigenvectorBasis_hasEigenvector`, `pascalMiddleVec`, `pascalMiddleVec_spec_real`, `eq_smul_pascalMiddleVec_of_mem_eigenspace`, `hasEigenvector_symmPascal_one_of_middle`, `hasEigenvalue_symmPascal_one_of_odd`, `pascalMiddleVec_three_witness`, `pascalMiddleVec_five_witness`, `binomialEigenvectorBasis_four_witness` |
