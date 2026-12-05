# On the Solutions of Linear Systems over Additively Idempotent Semirings (`arXiv:2404.03294v1`)

This directory contains a Lean 4 formalization of *On the solutions of linear systems over additively idempotent semirings* by Álvaro Otero Sánchez, Daniel Camazón, and Juan Antonio López Ramos (`arXiv:2404.03294v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical statement discrepancies and implicit hypotheses identified while formalizing `Fuzzy.tex` (`arXiv:2404.03294v1`), together with minor typographical notes on the compiled text.

### 1. Compatibility Hypothesis in Group-Case Tropical Linear Systems (`Fuzzy.tex:266–268`, `292–294`)

- **Compiled statement (`arXiv:2404.03294v1`, Section 3, Theorem 3.6 and Corollary 3.7)**: States without a compatibility assumption that if $(R, +, \cdot)$ is a generalized tropical semiring where $(R, \cdot)$ is a group, then every linear system $X \cdot A = Y$ has at least one solution and $(M_1, \dots, M_n)$ with $M_i = \min_j \{y_j a_{i,j}^{-1}\}$ is a solution.
- **Note**: In the proof (`Fuzzy.tex:270–288`), the authors show that $C_i = \min_j \{y_j a_{i,j}^{-1}\} = \max W_i$ and then invoke Theorem 2.5 (`Fuzzy.tex:182–190`), which explicitly assumes that $X A = Y$ admits a solution. Without compatibility, $X A = Y$ need not be solvable even for $1 \times 2$ systems over $(\mathbb{R}, \max, +)$.
- **Counterexample (`Papers/arxiv_2404_03294/Errata.lean`, `counterexample_solucionSemianilloTropical`)**: Over $R = (\mathbb{R}, \max, +)$ (`MaxTropical ℝ`), take $n = 1$, $m = 2$, $A = \begin{pmatrix} 0 & 0 \end{pmatrix}$, and $Y = (0, 1)$. For any $X = (x_1)$, $X \cdot A = (x_1, x_1) \neq (0, 1)$, and $C = (0)$ does not solve $X \cdot A = Y$.
- **Formalized repair (`Papers/arxiv_2404_03294/Tropical.lean`)**: `exists_sol_iff_tropMaxVec_sol` proves that $X A = Y$ is compatible if and only if `tropMaxVec A Y` solves it, and `solucion_semianillo_tropical_repaired` / `caracterizacion_maximo_repaired` establish that under compatibility (`∃ X, aiVecMul X A = Y`), `tropMaxVec A Y` is the maximal solution.

### 2. Compatibility Hypothesis in Finite Additively Idempotent Semirings (`Fuzzy.tex:659–667`)

- **Compiled statement (`arXiv:2404.03294v1`, Section 4, Theorem 4.1)**: States that for any additively idempotent finite semiring $R$ and any system $X A = Y$, the system is compatible and $X = (x_1, \dots, x_n)$ with $x_i = \sum_{x \in W_i} x$ is its maximal solution.
- **Note**: The proof (`Fuzzy.tex:669–687`) proves that $x_i = \sum_{x \in W_i} x = \max W_i$ and invokes Theorem 2.5, which requires compatibility of $X A = Y$. Finiteness of $R$ guarantees that each $W_i$ is finite and attains its maximum, not that $X A = Y$ is consistent.
- **Counterexample (`Papers/arxiv_2404_03294/Errata.lean`, `counterexample_finiteSemiringUnconditional`)**: Over the two-element Boolean semifield $R = \mathbb{B} = \{0, 1\}$ (`BoolSemifield`), take $n = 1$, $m = 2$, $A = \begin{pmatrix} 1 & 1 \end{pmatrix}$, and $Y = (0, 1)$. Then $X \cdot A = (x_1, x_1) \neq (0, 1)$ for both $x_1 \in \{0, 1\}$, and `finiteMaxCandidate A Y` $= (0)$ does not solve $X A = Y$.
- **Formalized repair (`Papers/arxiv_2404_03294/FiniteCrypto.lean`)**: `finite_semiring_compatible_iff` proves that $X A = Y$ is compatible if and only if `finiteMaxCandidate A Y` solves it, and `finite_semiring_maximal_solution_repaired` proves that under compatibility (`∃ X, X ᵥ* A = Y`), `finiteMaxCandidate A Y` is the maximal solution.

### 3. Commutative Multiplication Hypothesis in Theorem 3.9 (`Fuzzy.tex:302–321`)

- **Compiled statement (`arXiv:2404.03294v1`, Section 3, Theorem 3.9)**: States that every generalized tropical semiring $(R, +, \cdot)$ such that $(R, \cdot)$ is cancellative embeds into a generalized tropical semiring having inverses with respect to $\cdot$, without explicitly assuming $(R, \cdot)$ is commutative.
- **Note**: The proof of Theorem 3.9 immediately invokes Theorem 3.8 (`Fuzzy.tex:298–300`), which characterizes group-embeddability for *commutative* cancellative semigroups, and forms fractions $a / b$ with $a / b \le c / d \iff ad \le bc$ requiring commutativity of $\cdot$. Accordingly, `thm_emb` (`Papers/arxiv_2404_03294/Tropical.lean`) and `cancellative_system_sol_iff_embedding_sol` (`Papers/arxiv_2404_03294/TropicalSystems.lean`) explicitly assume `[CommSemigroup R]`.

### 4. Minor Typographical Notes in `Fuzzy.tex`

- **Matrix dimensions and index labels**: The abstract (`Fuzzy.tex:52`) writes $A \in M_{m \times n}(S)$ and $Y \in S^m$ for $X A = Y$, whereas the body (`Fuzzy.tex:166`) defines $A \in M_{n \times m}(R)$, $X \in R^n$, and $Y \in R^m$. In Remark 3.14 (`Fuzzy.tex:424`), the entry in $(AX)_j = y_j$ is printed $a_{i,j}$ rather than $a_{j,i}$. In `Fuzzy.tex:429, 444, 464`, `Index(j)` is printed with $y_i a_{i,j}^{-1}$ instead of $y_j a_{i,j}^{-1}$ (whereas `Row(i)` at `Fuzzy.tex:462` and both worked examples use $y_j a_{i,j}^{-1}$). In `Fuzzy.tex:706`, $A = USB$ is a misprint for $A = USV$ (Problem 4.2, `Fuzzy.tex:700`).
- **Worked-example display entries**: In Example 3.17 (`Fuzzy.tex:521`), the fourth row of $(y_j - a_{j,i})$ is printed $(8, 3, 16, 12, 14)$ rather than $(11 - 2, 11 - 8, 11 - (-5), 11 - 1, 11 - (-3)) = (9, 3, 16, 10, 14)$; since the column minima are attained in equations $1, 2, 3, 4$ at entries $(7, 3, 2, 7, 6)$, the maximal solution and complete solution set are unaffected (`TropicalExamples.lean`). In Example 3.18 (`Fuzzy.tex:615–645`), the column minima $C = (-63, -25, 30, 4, 74)$ are attained in equations $1, 2$ at $x_1 = -63$ and $x_3 = 30$, in equation $3$ at $x_2 = -25$, $x_3 = 30$, and $x_5 = 74$, and in equation $4$ at $x_4 = 4$. Thus the complete solution set is $x_1 \le -63,\ x_2 \le -25,\ x_3 \le 30,\ x_4 = 4,\ x_5 \le 74$ with $(x_1 = -63 \text{ and } (x_2 = -25 \text{ or } x_5 = 74))$ or $x_3 = 30$, covering all four families with $x_3 = 30$ listed in `Fuzzy.tex:642–645` as well as additional solutions with $x_3 < 30$ (`olia_all_solutions_iff` in `TropicalExamples.lean`).
- **Positive natural numbers in Example 3.10 (`Fuzzy.tex:324`)**: The multiplicative cancellation property of $(\mathbb{N}, \max, \cdot)$ and its embedding into $(\mathbb{Q}_{>0}, \max, \cdot)$ refer to $\mathbb{N}_+ = \{1, 2, 3, \dots\}$ (`PNat`, formalized in `pnatMaxTropical_embed_posRatMaxTropical` in `TropicalExamples.lean`).

## Source & Attribution

- **Title**: *On the solutions of linear systems over additively idempotent semirings*
- **Author(s)**: Álvaro Otero Sánchez, Daniel Camazón, Juan Antonio López Ramos
- **Copyright**: Copyright © 2024 Álvaro Otero Sánchez, Daniel Camazón, Juan Antonio López Ramos (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.03294 (`arXiv:2404.03294v1`); arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Notes

Every definition, lemma, proposition, theorem, corollary, and worked example in `Fuzzy.tex` (`arXiv:2404.03294v1`) is formalized under standard Lean axioms. Two statements in the preprint (Section 3, Theorem 3.6 / Corollary 3.7, and Section 4, Theorem 4.1) omit the system-compatibility hypothesis (`∃ X, X A = Y`) that their own proofs invoke from Theorem 2.5. Both results are formalized with the compatibility hypothesis restored (and equivalent characterizations via `tropMaxVec` and `finiteMaxCandidate`), alongside compiling counterexamples in `Papers/arxiv_2404_03294/Errata.lean`; see `## Formalization Notes` for details.

## Module Structure

- **`Papers/arxiv-2404.03294.lean`**: Top-level module re-exporting all formalization components.
- **`Papers/arxiv-2404.03294/Semirings.lean`** (Section 2):
  - Additively idempotent semirings (`IsAddIdempotent`, `toAddIdempSemiring`, `AddIdempSemiring`) and right semimodules (`IsRightSemimodule`, `Module Rᵐᵒᵖ M`, `rightMatrixModule`, `isRightSemimodule_vecMul`).
  - Induced partial orders `addLE` and `vecLE`, order compatibility of vector-matrix multiplication (`vecLE_add_right_compat`, `aiVecMul_mono_left`, `vecMul_mono_left`, `rightMatrixModule_mono_left`), and the maximal-solution characterization (`solucion_sistema_general`, `unital_solucion_sistema_general`).
- **`Papers/arxiv-2404.03294/Tropical.lean`** (Section 3, part 1):
  - Generalized tropical semirings (`IsGeneralizedTropical`) and induced linear order (`addLE_total`, `addLinearOrder`).
  - Tropicalized semiring `Trop(S) = MaxTropical (WithTop S)` (`tropInfty`, `tropCoe`, `withTopMaxTropicalAddIdempSemiring`).
  - Group-case candidate `tropMaxVec` (`C_i = min_j (y_j a_{i,j}⁻¹)`), `mem_wSet_iff_addLE_of_isMax`, and compatibility-guarded maximal-solution results (`solucion_semianillo_tropical_repaired`, `caracterizacion_maximo_repaired`).
  - Commutative cancellative semigroup-to-group embedding (`nonempty_group_embedding_iff_isCancelMul`) and completion of cancellative generalized tropical semirings (`TropicalFractionGroup`, `TropicalCompletion`, `thm_emb`).
- **`Papers/arxiv-2404.03294/TropicalSystems.lean`** (Section 3, part 2):
  - Complete characterization of all solutions for `X A = Y` (`thm_char`, `unital_thm_char`, `cor_char_sol`, `cor_char_sol_of_embedding`) and the dual system `A X = Y` (`aiMulVec`, `r_caracterizacion`, `tropMaxColVec`, `cor_char_sol_mulVec`).
  - Quotient matrix `tropQuotMatrix`, attainment sets `rowMinSet` (`Row(i)`) and `colIndexSet` (`Index(j)`), explicit `O(nm)` operation-count bound (`solveAlgorithmCost_le`), and cancellative embedding transfer (`cancellative_system_sol_iff_embedding_sol`).
- **`Papers/arxiv-2404.03294/TropicalExamples.lean`** (Section 3 examples):
  - Standard generalized tropical semirings `(ℕ, max, ·)`, `(ℕ+, max, ·)`, `(ℤ, max, +)`, `(ℚ, max, +)`, `(ℝ, max, +)`, and the embedding `(ℕ+, max, ·) ↪ (ℚ_{>0}, max, ·)`.
  - Complete solution sets and maximal solutions for the two worked `4 × 5` linear systems over `(ℤ, max, +)`.
- **`Papers/arxiv-2404.03294/FiniteCrypto.lean`** (Section 4 & Subsection 4.1):
  - Finite additively idempotent semiring maximal-solution theorem (`finite_semiring_maximal_solution_repaired`, `finite_semiring_compatible_iff`).
  - Maze–Monico–Rosenthal key exchange (`centerPolyEval`, `centerSubalgebra`, `rosenthal_shared_key_eq`), bilinear linearization (`exists_rosenthalSolution_iff_exists_bilinearSum`, `vecMul_bilinearBasisMatrix_iff`), and shared-key recovery (`rosenthal_key_recovery`).
- **`Papers/arxiv-2404.03294/RosenthalExample.lean`** (Subsection 4.1 benchmark):
  - The 6-element non-commutative additively idempotent Rosenthal semiring (`RosenthalSemiring`), proof that its center is `{0, 1}` (`mem_center_rosenthalSemiring_iff`), and verification of the degree-50 attack polynomial `F[M₁, S, M₂] = A` on the `20 × 20` challenge matrices (`rosenthal_factor_mul_eq_A`, `rosenthal_double_sum_eq_A`).
- **`Papers/arxiv-2404.03294/Errata.lean`**:
  - Compiling counterexamples on `MaxTropical ℝ` and `BoolSemifield` for the two omitted compatibility hypotheses in `arXiv:2404.03294v1`.
