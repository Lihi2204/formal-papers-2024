# Construction of Directed Strongly Regular Graphs via Their Orbit Matrices and Genetic Algorithm (`arXiv:2412.14787v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Dean Crnković, Andrea Švob, and Tin Zrinski**, *"Construction of directed strongly regular graphs via their orbit matrices and genetic algorithm"* (`arXiv:2412.14787` / `arXiv:2412.14787v1`, posted December 19, 2024).

## Formalization Notes

The notes below record mathematical and typographical discrepancies identified during the Lean 4 formalization of Dean Crnković, Andrea Švob, and Tin Zrinski, *"Construction of directed strongly regular graphs via their orbit matrices and genetic algorithm"* (`arXiv:2412.14787` / `arXiv:2412.14787v1`, posted December 19, 2024; source file `main.tex`), together with machine-checked counterexamples and amended formulations.

---

### 1. Row and Column Orbit Matrices Need Not Satisfy `R = Cᵀ`

- **Source location**: `main.tex` (`arXiv:2412.14787v1`), Section 3, line 162.
- **Compiled TeX statement**: Immediately after deriving the orbit-reciprocity identity $r_{ij} n_i = c_{ij} n_j$ (line 161), where $r_{ij}$ is the constant row sum and $c_{ij}$ is the constant column sum of the $(i, j)$-orbit block $A_{ij}$ of the adjacency matrix $A$ of a DSRG $\Gamma$ under an automorphism group $G$ with vertex orbits $O_1, \dots, O_b$ of sizes $n_i = |O_i|$, the manuscript states:
  > *"Clearly, $R = C^{\top}$."*
- **Note**: By definition, $(C^{\top})_{ij} = c_{ji} = \frac{n_j}{n_i} r_{ji}$, whereas $R_{ij} = r_{ij}$. Even when all orbits have equal size ($n_i = n_j$, so $R = C$), the quotient matrix $R$ of a directed graph need not be symmetric ($r_{ij} \neq r_{ji}$ in general); when orbit sizes differ, $r_{ji}$ and $c_{ji}$ also differ by the orbit-length ratio $n_j / n_i$. What holds in general is the orbit-size-weighted reciprocity relation $D_n R = C D_n$ where $D_n = \mathrm{diag}(n_1, \dots, n_b)$, i.e., $n_i r_{ij} = n_j c_{ij}$.
- **Machine-checked counterexamples**:
  - `Papers.arxiv_2412_14787.erratum_rowOrbitMatrix_ne_colOrbitMatrix_transpose` in `Papers/arxiv_2412_14787/OrbitMatrices.lean`: for the `(6, 2, 1, 0, 1)`-DSRG `Digraph.dsrgSix` under the $\mathbb{Z}_2$ automorphism action `dsrgSixZModTwoAut` (three orbits `{0, 3}`, `{1, 5}`, `{2, 4}` of uniform size `2`),
    $$R = C = \begin{pmatrix} 1 & 1 & 0 \\ 0 & 0 & 2 \\ 1 & 1 & 0 \end{pmatrix} \neq \begin{pmatrix} 1 & 0 & 1 \\ 1 & 0 & 1 \\ 0 & 2 & 0 \end{pmatrix} = C^{\top},$$
    and `rowOrbitMat dsrgSixZModTwoAut orb ≠ (colOrbitMat dsrgSixZModTwoAut orb)ᵀ` holds for every orbit numbering `orb`.
  - `Papers.arxiv_2412_14787.rowOrbitMatrix_ne_transpose_colOrbitMatrix_jorgensenSwapZModTwo` in `Papers/arxiv_2412_14787/ParameterFamilies.lean`: for Jørgensen's `(36, 10, 5, 2, 3)`-DSRG `jorgensenDSRG36` under the coordinate-swap $\mathbb{Z}_2$ action `jorgensenSwapZModTwoAction` (orbit lengths $1^6 \cdot 2^{15}$), entry `(0, 12)` equals `2` in `R` and `0` in `Cᵀ`.
- **Formalized statement**: Replace $R = C^{\top}$ with the reciprocity identity $n_i r_{ij} = n_j c_{ij}$ for all $1 \le i, j \le b$ (`Papers.arxiv_2412_14787.row_col_orbit_reciprocity` and `Papers.arxiv_2412_14787.row_col_orbit_matrix_reciprocity`).

---

### 2. Unquantified Row Index in Column Orbit Matrix Definition (Definition 3.4)

- **Source location**: `main.tex` (`arXiv:2412.14787v1`), Section 3, Definition 3.4, line 266.
- **Compiled TeX statement**: The fourth defining condition for a $b \times b$ matrix $C = [c_{ij}]$ to be a column orbit matrix with orbit lengths $(n_1, \dots, n_b)$ is written:
  $$\sum_{j=1}^b \frac{n_j}{n_i} c_{ij} = k, \quad \text{for } 1 \le j \le b,$$
  repeating the bound summation index $j$ in the quantifier and leaving the row index $i$ unquantified (contrast Definition 3.3, line 245, where $\sum_{i=1}^b \frac{n_i}{n_j} r_{ij} = k$ is quantified over $1 \le j \le b$).
- **Note**: If the unbound index $i$ is interpreted existentially ($\exists i \in \{1, \dots, b\}, \sum_{j=1}^b \frac{n_j}{n_i} c_{ij} = k$) rather than universally ($\forall i \in \{1, \dots, b\}$), then for $b \ge 3$ non-column-orbit matrices satisfy every remaining condition of Definition 3.4 (for $b = 2$, constant column sums force both weighted row sums to be equal simultaneously, proved in `Papers.arxiv_2412_14787.no_two_by_two_unquantified_colOrbitMatrix_counterexample`).
- **Machine-checked counterexample**:
  - `Papers.arxiv_2412_14787.erratum_colOrbitMatrix_unquantified_row_sum` in `Papers/arxiv_2412_14787/OrbitMatrices.lean`: for $b = 3$, orbit lengths $n = (2, 1, 3)$, parameters $(v, k, t, \lambda, \mu) = (6, 2, 2, 1, 0)$, and
    $$C = \begin{pmatrix} 0 & 1 & 1 \\ 1 & 0 & 1 \\ 1 & 1 & 0 \end{pmatrix},$$
    all positivity ($\forall i,\, n_i > 0$), total vertex count ($\sum_i n_i = 6$), entry bounds ($0 \le c_{ij} \le n_i$ and $0 \le c_{ii} \le n_i - 1$), column sums ($\sum_i c_{ij} = 2$), and quadratic identities hold, and row $i = 0$ satisfies $\sum_{j=1}^3 \frac{n_j}{n_0} c_{0j} = \frac{1 + 3}{2} = 2$, whereas row $i = 1$ gives $\frac{2 + 3}{1} = 5 \neq 2$, so `¬ IsColOrbitMatrix C n 6 2 2 1 0`.
- **Formalized statement**: Quantify the row index universally over $1 \le i \le b$:
  $$\sum_{j=1}^b \frac{n_j}{n_i} c_{ij} = k, \quad \text{for } 1 \le i \le b$$
  (formalized in `Papers.arxiv_2412_14787.IsColOrbitMatrix`).

---

### 3. Parameter Tuple `(52, 15, 6, 5, 6)` vs. `(52, 15, 6, 5, 4)`

- **Source location**: `main.tex` (`arXiv:2412.14787v1`), Abstract (line 89), Section 1 (lines 110, 112), Section 4 (line 289), and Section 6 heading (line 454).
- **Compiled TeX statement**: The third parameter tuple is written as $(52, 15, 6, 5, 6)$ in the abstract, introduction, Section 4 overview, and Section 6 title, whereas the Section 6 construction text (line 510), Table 3 (lines 511–526), and data repository filename (line 582) write $\mathrm{DSRG}(52, 15, 6, 5, 4)$.
- **Note**: No directed strongly regular graph can have parameters $(v, k, t, \lambda, \mu) = (52, 15, 6, 5, 6)$: the necessary two-walk counting identity $k^2 = t + k\lambda + (v - k - 1)\mu$ fails because
  $$15^2 = 225 \neq 297 = 6 + 15 \cdot 5 + (52 - 15 - 1) \cdot 6.$$
  With $\mu = 4$ instead of $\mu = 6$, the tuple $(52, 15, 6, 5, 4)$ satisfies $6 + 15 \cdot 5 + 36 \cdot 4 = 225$ and has integer Duval eigenvalues $\rho = 2$ (multiplicity $12$) and $\sigma = -1$ (multiplicity $39$).
- **Machine-checked counterexample and repair**:
  - `Papers.arxiv_2412_14787.not_isAdmissibleProperDSRGParams_52_15_6_5_6` and `Papers.arxiv_2412_14787.erratum_not_exists_dsrg_52_15_6_5_6` in `Papers/arxiv_2412_14787/ParameterFamilies.lean` prove `¬ ∃ (V : Type) (_ : Fintype V) (D : Digraph V), D.IsDSRGWith 52 15 6 5 6`.
  - `Papers.arxiv_2412_14787.admissible_dsrg_52_15_6_5_4` certifies full admissibility of `(52, 15, 6, 5, 4)`.

## Source & Attribution

- **Title**: *Construction of directed strongly regular graphs via their orbit matrices and genetic algorithm*
- **Author(s)**: Dean Crnković, Andrea Švob, Tin Zrinski
- **Copyright**: Copyright © 2024 Dean Crnković, Andrea Švob, Tin Zrinski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.14787 (`arXiv:2412.14787`, version `v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, algebraic identities, orbit-matrix equations, genetic-algorithm representations and transition invariants, parameter admissibility conditions, and explicit graph constructions in `main.tex` (`arXiv:2412.14787v1`, Sections 2–6) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero custom axioms, and zero open-conjecture hypotheses:

- **Sections 2 & 3 (`Papers.arxiv_2412_14787.OrbitMatrices`)**: quadratic and regularity adjacency equations (`A^2 + (\mu - \lambda)A - (t - \mu)I = \mu J`, `AJ = JA = kJ`) over any ring; equivalence of `t = k` with strongly regular graphs; equitable vertex partitions of digraphs and characteristic polynomial divisibility over arbitrary fields; group actions by digraph automorphisms (`AutAction`), row and column orbit matrices (`R = [r_{ij}]`, `C = [c_{ij}]`), orbit-length reciprocity (`r_{ij} n_i = c_{ij} n_j`), two-walk equations (1) and (2), Theorem 3.1, Corollary 3.2, and abstract orbit-matrix predicates (`IsRowOrbitMatrix` for Definition 3.3 and `IsColOrbitMatrix` for Definition 3.4 with repaired universal row-index quantification).
- **Sections 4 & 5 (`Papers.arxiv_2412_14787.GeneticConstruction`)**: orbit-matrix genetic algorithm individuals (`OrbitIndividual`), genes (`OrbitGene`), bits (`OrbitBit`), decomposition equivalences (`orbitGeneEquivBits`, `orbitIndividualEquivBits`), first-row stabilizer characterization (`orbitBitEquivFirstRow`), prime-order bit enumeration (`card_orbitBit_of_prime_ne`, `card_orbitBit_of_prime_self`), fixed bits (`IsFixedBit`, `isFixedBit_iff_unique`, `isFixedBit_of_zero`, `isFixedBit_of_eq_orbitLen`, `isFixedBit_self_of_eq_pred`), fitness function `fitness` and target `targetFitness v k t \lambda \mu = vt + vk\lambda + v(v - k - 1)\mu`, upper bound (`fitness_le_targetFitness`), two-walk sum `v k^2`, exact DSRG characterization (`isDSRGWith_iff_fitness_eq`), gene-level `crossover`, bit-level `mutateBit` (`mutateBit_eq_of_isFixedBit`), optimal parameter configuration `defaultGAConfig`, 4-tournament selection (`tournamentFourStep`, `TournamentFourValid`), population updates (`workOnPopulation`, `WorkOnPopValid`, `generationStep`), partial/complete resets (`partialResetStep`, `completeResetStep`), and multi-step search soundness (`GAReachable`, `gaSearchSound`, `gaSearchSound_of_bestFitness`, `workOnPopValid_replicate`).
- **Section 6 (`Papers.arxiv_2412_14787.ParameterFamilies` & `Papers.arxiv_2412_14787.Synthesis`)**: proper DSRG parameter admissibility and Duval integrality/multiplicity conditions (`IsAdmissibleProperDSRGParams`, `isProperDSRGWith_isAdmissibleProperDSRGParams`) certified for all five parameter families `(36, 10, 5, 2, 3)`, `(52, 12, 3, 2, 3)`, `(52, 15, 6, 5, 4)`, `(55, 20, 8, 6, 8)`, and `(55, 24, 12, 11, 10)`; machine-checked impossibility of the typographical tuple `(52, 15, 6, 5, 6)`; explicit proper-DSRG constructions and existence theorems for all five parameter families—Jørgensen's `(36, 10, 5, 2, 3)`-DSRG `jorgensenDSRG36` on `S_3 \times S_3` (with its `72`-element automorphism family `(S_3 \times S_3) : Z_2`, uniform `Z_3` orbit partition of `12` orbits of length `3`, and non-uniform coordinate-swap `Z_2` orbit partition of `6` fixed points and `15` pairs), `dsrg52Deg12` and `dsrg52Deg15` from `PSL(3, 3)` on the `52` point-line flags of `PG(2, 3)`, and `dsrg55Deg20` and `dsrg55Deg24` as orbital graphs of `PSL(2, 11)` on the `55` left cosets of `A_4`; plus equitable partitions, spectral divisibility, `OrbitIndividual`s, fixed/non-fixed `OrbitBit`s, genetic operators, and nontrivial `GAReachable.gen` GA search soundness witnesses on `Digraph.dsrgSix` (`dsrgSix_gaSearch_witness`) and `jorgensenDSRG36` (`jorgensen36_gaSearch_synthesis`).
- **Empirical GAP/Magma search scope**: Section 6 also reports heuristic computer searches run in GAP and Magma that enumerated `829`, `391`, `165`, `65`, and `22` non-isomorphic DSRGs across the five parameter families and posted adjacency-matrix listings in external `.txt` files. Those external GAP/Magma search logs and isomorphism-count tables are empirical computer experiments rather than deductive proofs in the preprint; all underlying mathematical definitions, parameter feasibility conditions, explicit DSRG existence witnesses for all five parameter families, orbit-matrix reductions, and GA soundness invariants are formalized here in full.

## Module Architecture & Section Mapping

| Source Section (`main.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sections 2 and 3 | `Papers.arxiv_2412_14787.OrbitMatrices` | `dsrg_adjMatrix_equation`, `dsrg_t_eq_k_iff_srg`, `EquitablePartition`, `AutAction`, `rowOrbitMat`, `colOrbitMat`, `row_col_orbit_reciprocity`, `sum_rowOrbitMat_mul_of_ne`, `sum_rowOrbitMat_mul_self`, `rowOrbitMat_spec`, `colOrbitMat_spec`, `IsRowOrbitMatrix`, `IsColOrbitMatrix`, `row_col_orbit_matrix_reciprocity`, `erratum_rowOrbitMatrix_ne_colOrbitMatrix_transpose`, `erratum_colOrbitMatrix_unquantified_row_sum` |
| Sections 4 and 5 | `Papers.arxiv_2412_14787.GeneticConstruction` | `OrbitIndividual`, `OrbitBit`, `OrbitGene`, `orbitGeneEquivBits`, `orbitBitEquivFirstRow`, `card_orbitBit_of_prime_ne`, `card_orbitBit_of_prime_self`, `IsFixedBit`, `isFixedBit_iff_unique`, `orbitIndividualEquivBits`, `twoWalkCount`, `fitness`, `targetFitness`, `isDSRGWith_iff_fitness_eq`, `crossover`, `mutateBit`, `mutateBit_eq_of_isFixedBit`, `GAConfig`, `defaultGAConfig`, `GAState`, `tournamentFourStep`, `workOnPopulation`, `generationStep`, `partialResetStep`, `completeResetStep`, `TournamentFourValid`, `WorkOnPopValid`, `workOnPopValid_replicate`, `GAReachable`, `gaSearchSound` |
| Section 6 | `Papers.arxiv_2412_14787.ParameterFamilies` | `IsAdmissibleProperDSRGParams`, `isProperDSRGWith_isAdmissibleProperDSRGParams`, `admissible_dsrg_36_10_5_2_3`, `admissible_dsrg_52_12_3_2_3`, `admissible_dsrg_52_15_6_5_4`, `admissible_dsrg_55_20_8_6_8`, `admissible_dsrg_55_24_12_11_10`, `erratum_not_exists_dsrg_52_15_6_5_6`, `jorgensenDSRG36`, `isProperDSRGWith_jorgensen36`, `jorgensenAut72`, `jorgensenZModThreeAction`, `isRowOrbitMatrix_jorgensenZModThree_uniform`, `jorgensenSwapZModTwoAction`, `isRowOrbitMatrix_jorgensenSwapZModTwo_lengths`, `dsrg52Deg12`, `isProperDSRGWith_dsrg52_12_3_2_3`, `exists_properDSRG_52_12_3_2_3`, `dsrg52Deg15`, `isProperDSRGWith_dsrg52_15_6_5_4`, `exists_properDSRG_52_15_6_5_4`, `dsrg55Deg20`, `isProperDSRGWith_dsrg55_20_8_6_8`, `exists_properDSRG_55_20_8_6_8`, `dsrg55Deg24`, `isProperDSRGWith_dsrg55_24_12_11_10`, `exists_properDSRG_55_24_12_11_10` |
| End-to-end synthesis on `Digraph.dsrgSix` and `jorgensenDSRG36` | `Papers.arxiv_2412_14787.Synthesis` | `fitness_dsrgSix_eq`, `dsrgSixZModTwoIndividual`, `dsrgSixZModThreeIndividual`, `dsrgSix_gaSearch_witness`, `jorgensenZModThreeAut`, `jorgensenZModThreeEquitable`, `jorgensenZModThree_isOrbitMatrix`, `jorgensenZModThree_charpoly_dvd`, `jorgensenZModThreeIndividual`, `jorgensenSwapZModTwoAut`, `jorgensenSwapZModTwoEquitable`, `jorgensenSwapZModTwo_isOrbitMatrix`, `jorgensenSwapZModTwoIndividual`, `fitness_jorgensen36_eq`, `jorgensenSwapZModTwo_fixedBit_witness`, `jorgensenZModThree_mutation_crossover_witness`, `jorgensen36_gaSearch_synthesis` |

## Reusable General Theory

General digraph, equitable partition, and DSRG orbit-matrix infrastructure developed for this formalization is placed in `PaperLib.Combinatorics.Digraph.DirectedStronglyRegular` (`PaperLib/Combinatorics/Digraph/DirectedStronglyRegular/OrbitMatrix.lean`), including `PaperLib.Digraph.IsEquitablePartition`, `PaperLib.Digraph.IsEquitablePartition.charpoly_dvd_adjMatrix`, `PaperLib.Digraph.IsAutAction`, `PaperLib.Digraph.rowOrbitMatrix`, `PaperLib.Digraph.colOrbitMatrix`, `PaperLib.Digraph.IsAutAction.ncard_orbitSet_mul_rowOrbitMatrix`, `PaperLib.Digraph.IsRowOrbitMatrix`, `PaperLib.Digraph.IsColOrbitMatrix`, and `PaperLib.Digraph.cayley_isDSRGWith_iff`.
