# Optimal Approximation of a Large Matrix by a Sum of Projected Linear Mappings on Prescribed Subspaces

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization (under standard Lean axioms: `propext`, `Classical.choice`, `Quot.sound`) of the paper **`arXiv:2412.10614v1`**.

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing **`arXiv:2412.10614v1`** (Phil Howlett and Anatoli Torokhti, *"Optimal approximation of a large matrix by a sum of projected linear mappings on prescribed subspaces"*, *Electronic Journal of Linear Algebra*, Vol. 40, pp. 585–605, 2024), together with the corresponding Lean 4 counterexamples and amended statements.

---

### 1. General-Solution Kernel Projectors in Equations (1.4), (4.1), and (4.9)

#### Compiled Source Locations (`arXiv:2412.10614v1`, `main.tex`)
- **Section 1.1, Equation (1.4) (line 278)**: states that the general solution of $B^* B X C C^* = B^* A C^*$ is
  $$X = B^{\dagger} A C^{\dagger} + (I - B^{\dagger} B) M (I - C C^{\dagger}), \qquad M \in \mathbb{C}^{g \times h}.$$
- **Section 4.2, Equation (4.1) (line 479)**: states that the general solution of $Y C C^* = A C^*$ is
  $$Y = Y_0 + K \bigl[I - (C C^*)^{\dagger}\bigr], \qquad Y_0 = A C^* (C C^*)^{\dagger}, \quad K \in \mathbb{C}^{m \times h}.$$
- **Section 4.3, Equation (4.9) (line 696)**: states that the general solution of $B^* B X = B^* Y$ is
  $$X = X_0 + \bigl[I - (B^* B)^{\dagger}\bigr] H, \qquad X_0 = (B^* B)^{\dagger} B^* Y, \quad H \in \mathbb{C}^{g \times h}.$$

#### Mathematical Analysis
1. **Equation (1.4) (sufficient but not exhaustive)**: Every matrix of the form $B^{\dagger} A C^{\dagger} + (I - B^{\dagger} B) M (I - C C^{\dagger})$ satisfies $B^* B X C C^* = B^* A C^*$, because $B (I - B^{\dagger} B) = 0$. However, the homogeneous kernel of $X \mapsto B X C$ is $\{Z \mid B^{\dagger} B Z C C^{\dagger} = 0\} = \{M - B^{\dagger} B M C C^{\dagger} \mid M \in \mathbb{C}^{g \times h}\}$ (Penrose 1955, Theorem 2), whereas $(I - B^{\dagger} B) M (I - C C^{\dagger}) = M - B^{\dagger} B M - M C C^{\dagger} + B^{\dagger} B M C C^{\dagger}$ omits terms in $\mathrm{range}(B^{\dagger} B) \otimes \ker(C^*)$ and $\ker(B) \otimes \mathrm{range}(C C^{\dagger})$. For example, over $\mathbb{C}^{2 \times 2}$ with $B = I_2$, $C = \mathrm{diag}(1, 0)$, and $A = 0$, the matrix $X = \bigl[\begin{smallmatrix} 0 & 1 \\ 0 & 0 \end{smallmatrix}\bigr]$ satisfies $X C = 0$ (hence $B^* B X C C^* = 0 = B^* A C^*$), while $I - B^{\dagger} B = 0$ forces $B^{\dagger} A C^{\dagger} + (I - B^{\dagger} B) M (I - C C^{\dagger}) = 0 \neq X$ for every $M$.
2. **Equations (4.1) and (4.9) (missing Gram factor inside the orthogonal projector)**: The orthogonal projector onto $\ker(C^*)$ is $I - C C^{\dagger} = I - C C^* (C C^*)^{\dagger}$, not $I - (C C^*)^{\dagger}$; similarly, the orthogonal projector onto $\ker(B)$ is $I - B^{\dagger} B = I - (B^* B)^{\dagger} B^* B$, not $I - (B^* B)^{\dagger}$. Because $(C C^*)^{\dagger}$ scales inversely with $\|C\|^2$, $I - (C C^*)^{\dagger}$ is generally not annihilated by $C C^*$: for $C = 2 I_2 \in \mathbb{C}^{2 \times 2}$, $A = 0$, and $K = I_2$, one has $(C C^*)^{\dagger} = \tfrac{1}{4} I_2$ and $Y = \tfrac{3}{4} I_2$, giving $Y C C^* = 3 I_2 \neq 0 = A C^*$ (and dually for $B = 2 I_2$ in Equation (4.9)).

#### Lean Counterexamples and Amended Statements (`BilinearApproximation.lean`)
- **Counterexamples**: `Papers.arxiv_2412_10614.bilinear_general_sol_eq14_counterexample`, `Papers.arxiv_2412_10614.right_general_sol_eq41_counterexample`, `Papers.arxiv_2412_10614.left_general_sol_eq49_counterexample`.
- **Sufficiency of Equation (1.4)**: `Papers.arxiv_2412_10614.bilinear_normal_eq_of_eq_pinv_add_one_sub`, `Papers.arxiv_2412_10614.isBilinearFrobeniusMinimizer_pinv_add_one_sub`.
- **Exact general-solution characterizations**:
  - `Papers.arxiv_2412_10614.bilinear_normal_eq_iff_exists_penrose`: $B^* B X C C^* = B^* A C^* \iff \exists M,\; X = B^{\dagger} A C^{\dagger} + (M - B^{\dagger} B M C C^{\dagger})$.
  - `Papers.arxiv_2412_10614.right_normal_eq_iff_exists_penrose`: $Y C C^* = A C^* \iff \exists K,\; Y = A C^* (C C^*)^{\dagger} + K (I - C C^{\dagger})$.
  - `Papers.arxiv_2412_10614.left_normal_eq_iff_exists_penrose`: $B^* B X = B^* Y \iff \exists H,\; X = (B^* B)^{\dagger} B^* Y + (I - B^{\dagger} B) H$.

---

### 2. Printed Implication Symbols (`⇒` vs. `⇏`) in Section 4.3, Observations 4 and 5

#### Compiled Source Location (`arXiv:2412.10614v1`, `main.tex`, lines 752–753)
In Section 4.3, Observations 4 and 5 are printed with positive implication arrows `⇒`:
> 4. $\|W_0\| = \min_{W \in \mathcal{W}} \|W\| \Rightarrow \|E W_0\| = \min_{X \in \mathbb{X}} \|X\| = \|X_0\|$.
> 5. $\|X_0\| = \min_{X \in \mathcal{X}} \|X\| \Rightarrow \|E^{-1} X_0\| = \min_{W \in \mathbb{W}} \|W\| = \|W_0\|$.

By contrast, the parallel items in Section 4.2, Observations 4 and 5 (lines 682–683) are printed with negated arrows `⇏`.

#### Mathematical Analysis
Because the unit-upper-block-triangular reduction matrix $E$ is non-unitary whenever an off-diagonal shear block $-B_r^{(r-1)\dagger} B_{r+1,c}^{(r-1)}$ is nonzero, multiplication by $E$ or $E^{-1}$ does not preserve the Frobenius norm. As noted immediately afterward on line 755 (*"Note that in general $B^{\dagger} \neq E [B^{(p-1)}]^{\dagger}$"*), $X_+ = E W_0$ generally does not equal the minimum-norm solution $X_0 = B^{\dagger} Y$, and $E^{-1} X_0$ generally does not equal $W_0 = [B^{(p-1)}]^{\dagger} Y$. Specifically, for $p = 2$, $B_1 = B_2 = [1] \in \mathbb{C}^{1 \times 1}$, and $Y = [1] \in \mathbb{C}^{1 \times 1}$:
- $E = \bigl[\begin{smallmatrix} 1 & -1 \\ 0 & 1 \end{smallmatrix}\bigr]$, $B^{(1)} = [1\;\;0]$, $D_B = \mathrm{diag}(1, 0)$, $W_0 = \bigl[\begin{smallmatrix} 1 \\ 0 \end{smallmatrix}\bigr]$, and $X_0 = B^{\dagger} Y = \bigl[\begin{smallmatrix} 1/2 \\ 1/2 \end{smallmatrix}\bigr]$.
- $W_0$ uniquely minimizes $\|W\|_F$ over $\mathcal{W}$ ($\|W_0\|_F = 1$) and $X_0$ uniquely minimizes $\|X\|_F$ over $\mathcal{X}$ ($\|X_0\|_F = 1/\sqrt{2}$), yet $\|E W_0\|_F = \left\|\bigl[\begin{smallmatrix} 1 \\ 0 \end{smallmatrix}\bigr]\right\|_F = 1 > 1/\sqrt{2} = \|X_0\|_F$ and $\|E^{-1} X_0\|_F = \left\|\bigl[\begin{smallmatrix} 1 \\ 1/2 \end{smallmatrix}\bigr]\right\|_F = \sqrt{5}/2 > 1 = \|W_0\|_F$.

#### Lean Counterexample and Amended Statements (`BlockReduction.lean`)
- **Counterexample & repaired `⇏` witness**: `Papers.arxiv_2412_10614.ebosCol_obs4_obs5_counterexample` (alongside the row counterpart `Papers.arxiv_2412_10614.ebosRow_remark1_obs4_obs5_witness`).
- **Minimum-norm characterizations on each space separately**: `Papers.arxiv_2412_10614.existsUnique_isLeftFrobeniusMinimizer_min_norm` (`BilinearApproximation.lean`) and the transformed normal-equation equivalences in `BlockReduction.lean`.

---

### 3. Asymptotic Cubic Coefficients in Section 4.5 (Line 844 and Table 1)

#### Compiled Source Location (`arXiv:2412.10614v1`, `main.tex`, lines 810, 832, 844, and 850–867)
- Line 810 derives the exact stage-1 flop sum
  $$\mathcal{N}_1 = \bigl[21 h^3 / q^3 + 4 n h^2 / q^2 + 2 n^2 h / q + n^2 h + n\bigr](q - 1),$$
  and line 832 derives
  $$\mathcal{N}_2 = (h / q)^3 \bigl[q^4 / 6 + q^3 / 3 - 13 q^2 / 6 + 5 q / 3\bigr].$$
- Under $m = n$ and $h = \epsilon n$, line 844 writes the leading $n^3$ approximation for $\mathcal{N}_1$ as $(21 \epsilon^3 / q^3 + 4 \epsilon^2 / q^2 + 2 \epsilon / q + \epsilon) n^3$ (omitting the factor $(q - 1)$), while line 844 writes $\mathcal{N}_2 \approx \epsilon^3 [q / 6 + 1 / 3 - 13 / (6 q) + 5 / (3 q^2)] n^3$. In Table 1 (lines 850–867), the column $\mathcal{N}_1 / n^3$ evaluates the expression without $(q - 1)$ (giving e.g. $1.73$ instead of $6.91$ at $\epsilon = 1, q = 5$), and the column $\mathcal{N}_2 / n^3$ evaluates $\epsilon^3 [q + 1 / 3 - 13 / (6 q) + 5 / (3 q^2)]$ with $q$ in place of $q / 6$ (giving e.g. $1.67$ instead of $0$ at $\epsilon = 1, q = 2$, where $r$ ranges over the empty index set $\{2, \dots, 1\}$).

#### Lean Formalization (`ComplexityAndExamples.lean`)
- **Exact finite sums and closed forms**: `Papers.arxiv_2412_10614.ebosFlopsN1_eq`, `Papers.arxiv_2412_10614.ebosFlopsN2_eq`.
- **Exact cubic scaling identities**: `Papers.arxiv_2412_10614.ebosFlopsN1_leading` (retaining $(q - 1)$), `Papers.arxiv_2412_10614.ebosFlopsN2_leading` (with $q / 6$, vanishing at $q = 2$), `Papers.arxiv_2412_10614.ebosFlopsN3_leading`, `Papers.arxiv_2412_10614.directFlops_leading`.
- **Discrepancy witnesses and regime comparisons**: `Papers.arxiv_2412_10614.ebosFlopsN1_leading_undercount` (strict undercount when omitting $(q - 1)$ for $q \ge 3$) and `Papers.arxiv_2412_10614.ebosFlopsN2_table1_discrepancy` ($\mathcal{N}_2(h, 2) = 0 \neq \tfrac{5}{3} h^3$ for $h \neq 0$), together with verified strict flop-reduction regimes (`Papers.arxiv_2412_10614.ebosTotalFlops_lt_directFlops`) and the small-$\epsilon$ reversal (`Papers.arxiv_2412_10614.directFlops_lt_ebosTotalFlops_quarter`).

---

### 4. Partition Rule and Entry `(3, 1)` of $C^{(1)}$ in Section 4.5, Example 3

#### Compiled Source Location (`arXiv:2412.10614v1`, `main.tex`, lines 969–1030)
In Example 3:
1. Lines 972–979 display horizontal partition rules inside the $7 \times 8$ matrix $C$ after rows 2 and 4 ($2 + 2 + 3$), whereas $F_2$ (lines 1011–1018), $C^{(2)}$ (lines 1022–1029), $Y_+$ (lines 1033–1045), and $X_+$ (lines 1076–1083) all partition the $7$ indices as $2 + 3 + 2$ ($h_1 = 2, h_2 = 3, h_3 = 2$).
2. Line 1000 prints the $(3, 1)$ entry (0-indexed `(2, 0)`) of $C^{(1)} = F_1 C$ as $-5/11$, whereas multiplying row 3 of $F_1$ (`[-6/11, -9/11, 1, 0, 0, 0, 0]`) by column 1 of $C$ (`[1, 0, 0, 0, 1, 0, 0]^T`) yields $-6/11$. The subsequent matrix $C^{(2)} = F_2 C^{(1)}$ on line 1025 uses the true value $-6/11$, so all downstream quantities ($C^{(2)}$, $Y_+$, and $X_+$) are unaffected.

#### Lean Formalization (`ComplexityAndExamples.lean`)
- `Papers.arxiv_2412_10614.ebosEx3_C1_eq` and `Papers.arxiv_2412_10614.ebosEx3_C1_discrepancy` verify $F_1 C = C^{(1)}$ with $(F_1 C)_{2,0} = -6/11 \neq -5/11$, and `Papers.arxiv_2412_10614.ebosEx3_C2_eq`, `Papers.arxiv_2412_10614.ebosEx3_YPlus_eq`, `Papers.arxiv_2412_10614.ebosEx3_BOne_eq`, `Papers.arxiv_2412_10614.ebosEx3_XPlus_eq`, `Papers.arxiv_2412_10614.ebosEx3_normal_eq`, and `Papers.arxiv_2412_10614.ebosEx3_optimal_approx_eq` verify the complete $2 + 3 + 2$ computation in exact arithmetic.

## Source & Attribution

- **Title**: *Optimal approximation of a large matrix by a sum of projected linear mappings on prescribed subspaces*
- **Authors**: Phil Howlett and Anatoli Torokhti
- **Source**: [https://arxiv.org/abs/2412.10614](https://arxiv.org/abs/2412.10614) (`arXiv:2412.10614v1`), published in *Electronic Journal of Linear Algebra*, Vol. 40, pp. 585–605 (2024), DOI: `10.13001/ela.2024.8645`
- **Copyright**: Copyright © 2024 Phil Howlett and Anatoli Torokhti, retained under the license below.
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — canonical summary [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/), full legal code [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: The source work is provided "as-is" without representations or warranties of any kind, as set forth in Section 5 of the CC BY 4.0 legal code ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2412_10614` (and `Papers/arxiv_2412_10614.lean`), together with `README.md`, constitute an AI-generated formalization adapted from `arXiv:2412.10614v1` by translating and mechanizing the paper's mathematical definitions, statements, worked algebraic examples, flop-count identities, and proofs in Lean 4 (generalizing complex matrix statements to arbitrary `RCLike` scalar fields where applicable and recording statement discrepancies in `## Formalization Notes`). No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all mathematical definitions, optimization problems, theorems, remarks, observations, flop-count identities, and deterministic worked matrix examples in `arXiv:2412.10614v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero unproven assumptions or additional axioms:

1. **Multi-block and consolidated Frobenius matrix approximation (Section 1)**:
   - Problem 1 (Equation (1.1)) and Problem 2 (Equation (1.2)) over any `RCLike` scalar field `𝕜` (covering `ℝ` and `ℂ`), consolidated via indexed column/row block concatenations `Matrix.sigmaFromCols`, `Matrix.sigmaFromRows`, and `Papers.arxiv_2412_10614.blockMatrixEquiv`.
   - Equivalence of collective subspace ranges ($\mathcal{S}$, $\mathcal{T}$) as submodule suprema (`⨆`) with the column/adjoint ranges of `sigmaFromCols B` and `sigmaFromRows C` in both coordinate and `EuclideanSpace` representations.
   - Friedland–Torokhti normal-equation equivalence `Bᴴ * B * X * C * Cᴴ = Bᴴ * A * Cᴴ`, Pythagorean Frobenius residual decomposition, projector idempotence and subspace ranges, exactness on prescribed subspaces (`x ∈ range(Cᴴ)` and `A x ∈ range(B)`), unique minimum-Frobenius-norm solution `X₀ = B.pinv * A * C.pinv`, Penrose affine general-solution characterizations (with `2 × 2` complex counterexamples for the incomplete kernel formulas noted in `## Formalization Notes`), and pairwise-orthogonal block decoupling (`X_{ij} = B_i.pinv * A * C_j.pinv`).
2. **Elementary Block Operations Scheme — EBOS (Sections 2 and 4.1–4.4)**:
   - Baksalary–Baksalary two-block partitioned Moore–Penrose characterization (Theorem 1) and elementary `2 × 2` block orthogonalization shears.
   - Progressive multi-stage row reduction (`ebosRowStepBlocks`, `ebosRowShearStep`, `ebosRowTransform`), unit-lower-block-triangular invertibility, pairwise row orthogonality of `C^{(q-1)} = F C`, Gram block-diagonalization `F C Cᴴ Fᴴ = D_C`, blockwise Moore–Penrose inversion, Theorem 2, Remark 1, and Section 4.2 Observations 1–5 (with explicit `ℂ` witnesses showing `Y_+ ≠ Y₀` and strict norm inequalities).
   - Dual progressive column reduction (`ebosColStepBlocks`, `ebosColShearStep`, `ebosColTransform`), Gram block-diagonalization `Eᴴ Bᴴ B E = D_B`, Theorem 3, Section 4.3 Observations 1–5 (with a compiling `ℂ` counterexample refuting the printed `⇒` direction in Observations 4–5 and proving the repaired `⇏` statements), and end-to-end Algorithm 1 optimality (`ebosBilinearSol`).
3. **Numerical load analysis and worked algebraic examples (Sections 4.1 and 4.5)**:
   - Section 4.1, Example 1: exact rational/field verification of `6 × 6` two-block failure of naive pseudoinverse concatenation and recovery after row-shear orthogonalization.
   - Section 4.5, Flop-count analysis and Table 1: exact closed-form summation identities for $\mathcal{N}_1$, $\mathcal{N}_2$, $\mathcal{N}_3$, $\mathcal{N}$, and $\mathcal{F}$, cubic scaling decompositions under `m = n` and `h = ε n`, strict flop-reduction theorems (`q ∈ {2, 3, 5}`, `ε = 1`) and small-`ε` reversal (`ε = 1/4`, `q = 2`), plus exact accounting of the Table 1 asymptotic coefficients (`## Formalization Notes`).
   - Section 4.5, Example 3: exact arithmetic verification over every characteristic-zero star-ordered field (`ℚ`, `ℝ`, `ℂ`) of all intermediate matrices `F_1`, `C^{(1)}`, `F_2`, `C^{(2)}`, `Y_+`, `E_1`, `B^{(1)}`, and `X_+` (rational denominator `634`), together with normal-equation and optimal-reconstruction identities.

*Scope boundary*: Section 3 (Literature review) is a historical literature survey with no new theorems (Equation (3.1) recalls the rank-constrained problem from Friedland–Torokhti 2007 for context), and Section 4.5, Example 2 (Tables 2–4) together with Appendix A report empirical MATLAB wall-clock timings on pseudo-random floating-point matrices rather than mathematical propositions; the mathematical algorithm executed by that script is formalized in `BlockReduction.lean` and its analytical flop model is formalized in `ComplexityAndExamples.lean`.

## Module Architecture

| Module | Paper sections covered | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2412_10614.lean` | Umbrella | Re-exports all paper modules with standalone overview |
| `Papers/arxiv_2412_10614/BilinearApproximation.lean` | §1 (Problems 1–2, §1.1, §1.3), §4.2 Equation (4.1), §4.3 Equation (4.9) | Multi-block and consolidated Frobenius minimization, normal equations, Penrose solution sets and `2 × 2` complex counterexamples, projector subspaces and exactness, minimum-norm uniqueness, orthogonal block decoupling |
| `Papers/arxiv_2412_10614/BlockReduction.lean` | §2, §4.1 (Theorem 1), §4.2 (Theorem 2, Remark 1), §4.3 (Theorem 3), §4.4 (Algorithm 1) | Theorem 1 Baksalary–Baksalary specialization, progressive row and column EBOS transformations, Gram block-diagonalization, Theorems 2 and 3, Remark 1 and Observations 1–5 (with `ℂ` counterexamples), Algorithm 1 end-to-end optimality |
| `Papers/arxiv_2412_10614/ComplexityAndExamples.lean` | §4.1 (Example 1), §4.5 (Table 1, Example 3) | Worked `6 × 6` shear example, exact flop-count sums $\mathcal{N}_1, \mathcal{N}_2, \mathcal{N}_3, \mathcal{N}, \mathcal{F}$ and Table 1 comparisons, exact `12 × 8` two-sided EBOS example |

Reusable partitioned and block-diagonal Moore–Penrose pseudoinverse infrastructure (`Matrix.pinv_blockDiagonal'`, `Matrix.sigmaFromRows`, `Matrix.sigmaFromCols`, `Matrix.pinv_fromRows_eq_fromCols_tfae`, `Matrix.rowOrthoShear`, `Matrix.colOrthoShear`) is developed in `PaperLib/LinearAlgebra/Matrix/PartitionedPinv.lean`.
