# Formalization of *A preconditioned iteration method for solving saddle point problems* (`arXiv:2404.06061`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record statement discrepancies observed while formalizing `main.tex` (`arXiv:2404.06061v1`). Each item gives the exact compiled-source location, explains the discrepancy, identifies the compiling counterexample on genuine matrix carriers satisfying all standing assumptions, and points to the repaired formalization.

### 1. Matrix dimensions of $A$ and regularity of $C$ (Section 1, line 102; Definition 2.1, line 142)

- **Source location**: `main.tex`, Section 1 (line 102) and Definition 2.1 (line 142).
- **Note**: Line 102 states that $A \in \mathbb{R}^{m \times n}$ with $m \leqslant n$ has $A^T A$ nonsingular, and Definition 2.1 repeats $A \in \mathbb{R}^{m \times n}$ while calling $C \in \mathbb{R}^{m \times m}$ a "singular matrix". Whenever $m < n$, $\operatorname{rank}(A^T A) \le \operatorname{rank}(A) \le m < n$, so $A^T A \in \mathbb{R}^{n \times n}$ cannot be invertible; meanwhile, Section 1 specifies that $C$ is symmetrically definite, and Section 2 repeatedly forms $C^{-1}$.
- **Counterexample**: [`not_isUnit_transpose_mul_self_of_card_lt`](Papers/arxiv_2404_06061/SaddlePointPSLR.lean#L184-L191) proves over any field `K` that `Fintype.card p < Fintype.card n → ¬ IsUnit (Aᵀ * A)`.
- **Amended formalization**: `posSaddleMatrix` and `negSaddleMatrix` in [`SaddlePointPSLR.lean`](Papers/arxiv_2404_06061/SaddlePointPSLR.lean#L130-L180) parameterize $A$ over an independent row index type `p` (`A : Matrix p n R`) with `IsUnit (Aᵀ * A)`, and require `IsUnit C` wherever $C^{-1}$ appears.

### 2. Preconditioned right-hand side in block elimination (Section 2, Eq. (2.3)–(2.6), lines 173, 179, 183, 195–198)

- **Source location**: `main.tex`, Eq. (2.3) (line 173), Eq. (2.4) (line 179), Eq. (2.5) (line 183), and Eq. (2.6) (lines 195–198).
- **Note**: With $\mathcal{P} = \begin{bmatrix} I & 0 \\ B (A^T A)^{-1} & I \end{bmatrix}$ and $b = \begin{bmatrix} f \\ g \end{bmatrix}$, the product $\mathcal{P} b$ is $\begin{bmatrix} f \\ g + B (A^T A)^{-1} f \end{bmatrix}$, whereas the cited displays write $B (A^T A)^{-1} g$ for the second block component.
- **Counterexample**: [`exists_literal_eq10_rhs_counterexample`](Papers/arxiv_2404_06061/SaddlePointPSLR.lean#L1201-L1217) constructs invertible `A = B = C = 1 : Matrix (Fin 2) (Fin 2) ℝ` with `f = ![1, 0]`, `g = 0`, and exact solution `(x, y) = (![1 / 2, 0], ![1 / 2, 0])` satisfying `negSchurComplement A B C *ᵥ y ≠ B *ᵥ ((Aᵀ * A)⁻¹ *ᵥ g)`.
- **Amended formalization**: [`pslrLeftShear_mulVec`](Papers/arxiv_2404_06061/SaddlePointPSLR.lean#L349-L354), [`posSaddleMatrix_mulVec_iff`](Papers/arxiv_2404_06061/SaddlePointPSLR.lean#L383-L431), and [`posSaddleMatrix_solution_eq`](Papers/arxiv_2404_06061/SaddlePointPSLR.lean#L435-L456) use the exact transformed right-hand side `g + B *ᵥ ((Aᵀ * A)⁻¹ *ᵥ f)`.

### 3. Intermediate low-rank identities (Section 2.1, Eq. (2.10), lines 228–229; Section 2.3, lines 357–358)

- **Source location**: `main.tex`, Eq. (2.10) (lines 228–229) and the proof of Theorem 2.3 (lines 357–358).
- **Note**: For a tall column-orthogonal matrix $V_{r_k} \in \mathbb{R}^{n \times r_k}$ ($V_{r_k}^T V_{r_k} = I_{r_k}$) with $r_k < n$, $V_{r_k} V_{r_k}^T \ne I_n$ (its rank is at most $r_k < n$), so the intermediate equalities $I = V_{r_k} V_{r_k}^T$ and $(I - V_{r_k} H_{r_k} V_{r_k}^T)^{-1} = V_{r_k} (I - H_{r_k})^{-1} V_{r_k}^T$ do not hold, even though the resulting Sherman–Morrison–Woodbury formula $I + V_{r_k} ((I - H_{r_k})^{-1} - I) V_{r_k}^T$ is valid. Line 229 also writes $m_1$ in the summation bound instead of $m$.
- **Counterexample**: [`exists_lowrank_intermediate_counterexample`](Papers/arxiv_2404_06061/SaddlePointPSLR.lean#L1223-L1247) gives column-orthogonal `V : Matrix (Fin 2) (Fin 1) ℝ` (`Vᵀ * V = 1`) and `H = 0 : Matrix (Fin 1) (Fin 1) ℝ` with `(1 - V * H * Vᵀ)⁻¹ ≠ V * (1 - H)⁻¹ * Vᵀ` (entry `(1, 1)` is `1` versus `0`).
- **Amended formalization**: [`one_sub_mul_mul_transpose_inv_eq`](Papers/arxiv_2404_06061/SaddlePointPSLR.lean#L625-L648), [`pslrApproxSchurInv_eq_woodbury`](Papers/arxiv_2404_06061/SaddlePointPSLR.lean#L651-L657), and [`pinv_inv_eq_approxInv`](Papers/arxiv_2404_06061/SaddlePointPSLR.lean#L1017-L1022) derive the Woodbury expression directly via [`Matrix.woodbury_inv_add_mul`](Papers/arxiv_2404_06061/SaddlePointPSLR.lean#L639).

### 4. Norm inverse placement in truncated series error bound (Section 2.2, line 302)

- **Source location**: `main.tex`, Section 2.2 (line 302).
- **Note**: Line 301 bounds $\left\| \sum_{i=m+1}^{\infty} M^i C^{-1} \right\| \leqslant \sum_{i=m+1}^{\infty} \|M\|^i \|C^{-1}\|$, and line 302 writes $\|C\|^{-1}$ instead of $\|C^{-1}\|$. Since $1 = \|I\| \leqslant \|C\| \|C^{-1}\|$, $\|C\|^{-1} \leqslant \|C^{-1}\|$ can be strict whenever $C$ is not a scalar multiple of an isometry.
- **Counterexample**: [`exists_error_bound_inv_norm_counterexample`](Papers/arxiv_2404_06061/SaddlePointPSLR.lean#L1254-L1348) takes `A = 1`, `B = ![![0, 0], ![0, 1 / 2]]`, and positive-definite `C = Matrix.diagonal ![2, 1 / 2]` under the `L∞` operator norm (`‖M‖ = 1 / 2 < 1`), showing `‖M‖ ^ (k + 1) * ‖C‖⁻¹ / (1 - ‖M‖) < ‖S⁻¹ - pslrApproxSum M C k‖` for every `k : ℕ`.
- **Amended formalization**: [`operatorNorm_pslr_convergence_and_error_bound`](Papers/arxiv_2404_06061/SaddlePointPSLR.lean#L907-L918), [`l2OpNorm_pslr_convergence_and_error_bound`](Papers/arxiv_2404_06061/SaddlePointPSLR.lean#L931-L943), and [`frobeniusNorm_pslr_convergence_and_error_bound`](Papers/arxiv_2404_06061/SaddlePointPSLR.lean#L956-L968) establish the sharp bound with `‖C⁻¹‖`.

### 5. Missing invertibility hypotheses and omitted factor in Theorem 2.3 and Eq. (2.9) (lines 218, 338–367, 352)

- **Source location**: `main.tex`, Eq. (2.9) (line 218) and Theorem 2.3 (lines 338–367 and line 352).
- **Note**:
  - Equation (2.9) forms $(I - E_{rr}(m))^{-1}$ without requiring $I - E_{rr}(m)$ to be nonsingular, which is not implied by invertibility of $S$.
  - Theorem 2.3 omits $V_{r_k}^T V_{r_k} = I_{r_k}$ from the theorem statement (mentioning column orthogonality only at line 354 inside the proof) and omits invertibility of $I - H_{r_k}$.
  - Line 352 inside the proof of Theorem 2.3 writes $x = A^{-1} b = \sum_{i=0}^m F^i b$, omitting the $(I - F^{m+1})^{-1}$ factor from line 351.
- **Counterexamples**: [`exists_isUnit_schur_not_isUnit_one_sub_err`](Papers/arxiv_2404_06061/SaddlePointPSLR.lean#L1370-L1389) exhibits `A = B = C = 1` on `Fin 2` where `IsUnit (negSchurComplement A B C)` yet `1 - pslrError (schurIterMatrix A B C) C 1 = 0`; [`exists_pinv_proof_omitted_factor_counterexample`](Papers/arxiv_2404_06061/SaddlePointPSLR.lean#L1352-L1366) exhibits `F = (1 / 2 : ℝ) • 1` (`m = 0`) where `A⁻¹ *ᵥ ![1, 0] ≠ (∑ i ∈ Finset.range 1, F ^ i) *ᵥ ![1, 0]`.
- **Amended formalization**: [`negSchurComplement_inv_eq_pslrApproxSum_mul`](Papers/arxiv_2404_06061/SaddlePointPSLR.lean#L545-L564), [`pinv_isUnit_of_pow_eq_woodbury`](Papers/arxiv_2404_06061/SaddlePointPSLR.lean#L996-L1012), [`pinv_inv_eq_approxInv`](Papers/arxiv_2404_06061/SaddlePointPSLR.lean#L1017-L1022), and [`pinv_mulVec_eq_solve`](Papers/arxiv_2404_06061/SaddlePointPSLR.lean#L1026-L1034) state explicit invertibility hypotheses and include the $(I - F^{m+1})^{-1}$ factor.

### 6. Cholesky factor multiplication order in Algorithm 3.2 (Section 3.2.1, line 450 vs line 686)

- **Source location**: `main.tex`, Algorithm 3.2 (Step 2, line 450), compared with Section 4.2.1 (line 686).
- **Note**: For a lower-triangular Cholesky factor $L_A$ satisfying $A^T A = L_A L_A^T$, the inverse is $(A^T A)^{-1} = (L_A L_A^T)^{-1} = (L_A^T)^{-1} L_A^{-1}$ (as stated at line 686), whereas Step 2 of Algorithm 3.2 writes $(A^T A)^{-1} = (L_A^T L_A)^{-1}$.
- **Counterexample**: [`exists_cholesky_order_transpose_inv_ne_fin_two`](Papers/arxiv_2404_06061/Algorithms.lean#L502-L529) constructs `L = ![![1, 0], ![1, 1]]` and `A = Lᵀ` with `Aᵀ * A = L * Lᵀ`, proving `(Aᵀ * A)⁻¹ = (Lᵀ)⁻¹ * L⁻¹` while `(Lᵀ * L)⁻¹ ≠ (L * Lᵀ)⁻¹`.
- **Amended formalization**: [`inv_mul_transpose_self_of_isUnit`](Papers/arxiv_2404_06061/Algorithms.lean#L312-L318), [`cholesky_inv_eq`](Papers/arxiv_2404_06061/Algorithms.lean#L323-L335), and [`pslrApproxSchurInvWoodbury_eq_inv_of_cholesky`](Papers/arxiv_2404_06061/Algorithms.lean#L441-L466) use `(Lᵀ)⁻¹ * L⁻¹`.

### 7. Sign and missing transpose in Algorithm 3.3 (Section 3.2.1, lines 469 and 473)

- **Source location**: `main.tex`, Algorithm 3.3 (Step 2 at line 469 and Step 5 at line 473).
- **Note**:
  - Step 2 writes $y = (g - B(A^T A)^{-1}) f$ (mismatching both sign and parenthesization of $\mathcal{P}[f; g]_2 = g + B(A^T A)^{-1} f$).
  - Step 5 writes $A^T A x = f - B y$ instead of $A^T A x = f - B^T y$ (which does not typecheck when $B \in \mathbb{R}^{m \times n}$ with $m \ne n$ and does not hold even for nonsymmetric square $B$).
- **Counterexamples**: [`exists_alg3_step2_sign_counterexample`](Papers/arxiv_2404_06061/Algorithms.lean#L753-L802) (`Fin 2`, `A = B = C = 1`) and [`exists_alg3_step5_transpose_counterexample`](Papers/arxiv_2404_06061/Algorithms.lean#L808-L844) (`Fin 2`, `A = C = 1`, `B = ![![0, 1], ![0, 0]]`) prove that either modification causes the returned vector to fail `posSaddleMatrix A B C *ᵥ z = Sum.elim f g`.
- **Amended formalization**: [`pslrApply`](Papers/arxiv_2404_06061/Algorithms.lean#L546-L552), [`pslrApply_eq_pslrPrecondInv_mulVec`](Papers/arxiv_2404_06061/Algorithms.lean#L582-L610), and [`pslrApply_eq_inv_mulVec_of_err_eq`](Papers/arxiv_2404_06061/Algorithms.lean#L721-L747) implement `y₀ = g + B *ᵥ ((Aᵀ * A)⁻¹ *ᵥ f)` and `x = (Aᵀ * A)⁻¹ *ᵥ (f - Bᵀ *ᵥ y)`.

### 8. Lower-triangular inverse index condition and complexity (Section 3.2.2, lines 506–512)

- **Source location**: `main.tex`, Section 3.2.2 (lines 506–512).
- **Note**:
  - For an $n \times n$ lower-triangular matrix $L$ ($L_{i,k} = 0$ for $k > i$), the recurrence at line 507 writes the sum over $k = i+1, \dots, n$ with index condition $i < j$: every summand vanishes when $k > i$, and $(L^{-1})_{i,j} = 0$ on $i < j$ by lower triangularity. The nontrivial recurrence holds in the strictly lower triangle $j < i$:
    $$(L^{-1})_{i,j} = -\frac{1}{L_{i,i}} \sum_{k=j}^{i-1} L_{i,k} (L^{-1})_{k,j}, \quad j < i.$$
  - Line 512 states that computing the full inverse matrix $L^{-1}$ has complexity $\mathcal{O}(n^2)$; a single triangular solve is $\mathcal{O}(n^2)$, whereas computing all entries of $L^{-1}$ takes $\frac{1}{6}(n-1)n(n+1) = \Theta(n^3)$ scalar operations.
- **Counterexample**: [`exists_lowerTriangular_inv_lower_nonzero_fin_two`](Papers/arxiv_2404_06061/Algorithms.lean#L1182-L1197) verifies on `L = ![![1, 0], ![1, 1]]` that `L⁻¹ 0 1 = 0` and `L⁻¹ 1 0 = -1 ≠ 0` while the upper `k > i` sum vanishes.
- **Amended formalization**: [`inv_apply_of_isLowerTriangular_gt`](Papers/arxiv_2404_06061/Algorithms.lean#L1100-L1136) and [`inv_apply_of_isUpperTriangular_lt`](Papers/arxiv_2404_06061/Algorithms.lean#L1141-L1177) prove the sharp recurrences; [`triSolveOps`](Papers/arxiv_2404_06061/Algorithms.lean#L1201-L1221) proves single-solve $\mathcal{O}(n^2)$ complexity while [`triInvMultOps`](Papers/arxiv_2404_06061/Algorithms.lean#L1225-L1311) proves exact cubic $\Theta(n^3)$ operation counts for dense triangular inversion.

### 9. Example 2 Stokes shift sign and `(2, 2)` block sign (Section 4.2, lines 660–671)

- **Source location**: `main.tex`, Section 4.2, Example 2 (lines 660–671).
- **Note**:
  - Line 666 writes the Stokes equation $\xi u - \nu \Delta u + \nabla p = f$ with $\nu > 0$ and $\xi \le 0$. When $\xi < 0$ has $|\xi|$ at or above $\nu \lambda_{\min}$, the shifted velocity operator $\xi u - \nu \Delta u$ fails positive definiteness.
  - Line 669 writes the stabilized saddle-point matrix with $+C$ in the $(2,2)$ block (`stokesPosSignMatrix`) while stating that $A^T A$ and $C$ are symmetric positive definite. With $+C$, invertibility holds if and only if $C - B (A^T A)^{-1} B^T$ is invertible, which can fail even when both $A^T A$ and $C$ are positive definite (e.g., $A = B = C = I$), whereas the standard stabilized Stokes block matrix uses $-C$ (`negSaddleMatrix`), which is unconditionally well-posed whenever $A^T A$ and $C$ are positive definite.
- **Counterexamples**: [`exists_stokesFDVel_neg_shift_not_posDef_fin_two`](Papers/arxiv_2404_06061/AlgorithmsAndBenchmarks.lean#L173-L192) shows `¬ (stokesFDVel 2 1 (-1)).PosDef` at $\nu = 1, \xi = -1 \le 0$; [`exists_stokesPosSignMatrix_singular_fin_two`](Papers/arxiv_2404_06061/AlgorithmsAndBenchmarks.lean#L326-L341) shows `¬ IsUnit (stokesPosSignMatrix 1 1 1)` while `IsUnit (negSaddleMatrix 1 1 1)`.
- **Amended formalization**: [`posDef_stokesFDVel`](Papers/arxiv_2404_06061/AlgorithmsAndBenchmarks.lean#L167-L170) proves positive definiteness for $\xi \ge 0$, [`posDef_stokesGalerkinVelBlock_of_neg_shift`](Papers/arxiv_2404_06061/AlgorithmsAndBenchmarks.lean#L120-L138) handles $\xi \le 0$ under the explicit coercivity gap $0 < \nu \alpha + \xi \beta$, [`stokesSaddleNeg_wellPosed`](Papers/arxiv_2404_06061/AlgorithmsAndBenchmarks.lean#L201-L227) proves unconditional well-posedness for `negSaddleMatrix` (with $-C$), and [`isUnit_stokesPosSignMatrix_iff`](Papers/arxiv_2404_06061/AlgorithmsAndBenchmarks.lean#L311-L321) characterizes invertibility for $+C$.

## Source & Attribution

- **Title**: *A preconditioned iteration method for solving saddle point problems*
- **Author(s)**: Juan Zhang, Yiyi Luo
- **Copyright**: Copyright © 2024 Juan Zhang, Yiyi Luo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.06061 (`arXiv:2404.06061`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers the mathematical definitions, algebraic identities, analytic convergence theorems, algorithm specifications, and analytical benchmark properties in `main.tex` (`arXiv:2404.06061v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### Outside Formal Scope

The following items in `main.tex` lie outside the formal Lean mathematical scope and are disclosed explicitly:

1. **External block-partition complexity bounds (`[6]`, Section 3.2.2, lines 525–547)**: the threshold comparisons involving $f(s)$, $\gamma_{\mathrm{PSLR}}$, $\gamma_{\mathrm{GMSLR}}$, and $\gamma_{\mathrm{MSLR}}$ cite functions of the block count $s$ from reference `[6]` without defining those functions in `main.tex`.
2. **Empirical MATLAB timings, iteration counts, and external matrices (Section 4, Tables 1–8, 20–21)**: hardware runtime measurements, randomized RHS draws, and external Matrix Market datasets (`494_bus`, `1138_bus`, `685_bus`, `bcsstk03`, `bcspwr02`, `mcfe`, `fs_541_3`, `dwb512`) are not bundled in the source archive and cannot be verified purely algebraically. Where `main.tex` specifies explicit test matrices (Examples 1 and 2, the 3-, 5-, and 7-diagonal symmetric Toeplitz matrices, and the nonsymmetric `128 × 128` tridiagonal matrix), their structural, spectral, well-posedness, and convergence properties are proved in Lean.
3. **Figures (Figs. 1–5)**: the referenced eigenvalue and error-trend plots are not present as graphic assets in the source archive.

### Source Discrepancies

Nine statement discrepancies identified during formalization (together with compiling finite-dimensional counterexamples on genuine matrix carriers and amended theorems) are documented in `## Formalization Notes`.

## Section-to-Module Map

| Source section (`main.tex`) | Mathematical content | Lean module |
|:--- |:--- |:--- |
| Sec. 1, Sec. 2 (Sec. 2.1–2.3), Def. 2.1, Thms. 2.2–2.3 | Positive/negative saddle point matrices, block congruence, Schur complement splitting, Woodbury low-rank correction, perturbation bound, Neumann series bounds, Pinv method | [`Papers.arxiv_2404_06061.SaddlePointPSLR`](Papers/arxiv_2404_06061/SaddlePointPSLR.lean) |
| Sec. 3.1, Def. 3.1, Lemmas 3.2–3.4, Thm. 3.5 | Induced operator norms (`‖A‖ ≤ ρ(A) + ε`), convergent matrices (`A^k → 0 ↔ ρ(A) < 1`), analytic matrix power series, Neumann series equivalence | [`Papers.arxiv_2404_06061.SpectralRadius`](Papers/arxiv_2404_06061/SpectralRadius.lean) |
| Sec. 3.2.1 (Algs. 3.1–3.3), Sec. 3.2.2 (complexity & triangular inverse recurrences) | Constructive Arnoldi–Pinv bridge, LU / Cholesky / ILU(0) factorizations, PSLR operator and preconditioned GMRES convergence, triangular inverse recurrences, `O(n²)` vs `Θ(n³)` operation counts | [`Papers.arxiv_2404_06061.Algorithms`](Papers/arxiv_2404_06061/Algorithms.lean) |
| Sec. 3.2.2 (MGS Steps 1–4), Sec. 4.2.4, Sec. 4.2.5 | Explicit MGS Arnoldi step equations, general non-commuting positive-definite two-step ADI convergence, `3`-/ `5`-/`7`-diagonal Toeplitz benchmarks, nonsymmetric `128 × 128` Jacobi convergence | [`Papers.arxiv_2404_06061.ADIBenchmarks`](Papers/arxiv_2404_06061/ADIBenchmarks.lean) |
| Sec. 4.1 (Ex. 1), Sec. 4.2 (Ex. 2 Stokes, Table 5) | Galerkin & 1D finite-difference Stokes blocks and stabilized saddle-point well-posedness, `256 × 256` arbitrage benchmark (`k = 5`, rank `1`), Table 5 truncation decay | [`Papers.arxiv_2404_06061.AlgorithmsAndBenchmarks`](Papers/arxiv_2404_06061/AlgorithmsAndBenchmarks.lean) |
| Top-level umbrella | Re-exports all five modules above | [`Papers.arxiv_2404_06061`](Papers/arxiv_2404_06061/) |
