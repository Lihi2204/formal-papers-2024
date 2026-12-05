# A QUBO Formulation for the Generalized LinkedIn Queens and Takuzu/Tango Game

Lean 4 (`v4.36.0`) formalization of the QUBO formulations, reductions, generalizations, and structural characterizations from Alejandro Mata Ali and Edgar Mencia, *"A QUBO Formulation for the Generalized LinkedIn Queens and Takuzu/Tango Game"* (`arXiv:2410.06429`).

All definitions and theorems live in `namespace Papers.arxiv_2410_06429`, organized under `Papers/arxiv_2410_06429/`, and are proved completely (`sorry`-free) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A QUBO Formulation for the Generalized LinkedIn Queens and Takuzu/Tango Game*
- **Author(s)**: Alejandro Mata Ali, Edgar Mencia
- **Copyright**: Copyright © 2024 Alejandro Mata Ali, Edgar Mencia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.06429 (`arXiv:2410.06429`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Package Structure & Section Correspondence

All QUBO objectives are represented as genuine quadratic forms `QuboForm ι` (`xᵀ Q x + c` backed by Mathlib's `Matrix ι ι ℝ` and `Matrix.mulVec`) evaluated on binary configurations `x : ι → Bool` (`bitVec x : ι → ℝ`). Graph-theoretic results connect directly to Mathlib's `SimpleGraph`, `SimpleGraph.IsIndepSet`, `SimpleGraph.indepNum`, `SimpleGraph.IsAcyclic`, and `ZMod`.

| Source section (`main.tex`) | Module (`Papers/arxiv_2410_06429/`) | Key Lean declarations (`Papers.arxiv_2410_06429.*`) |
| :--- | :--- | :--- |
| Binary QUBO primitives & affine substitution | `Qubo.lean` | `QuboForm`, `QuboForm.eval`, `regionTargetQubo`, `regionConsecQubo`, `regionUnifiedQubo`, `attackQubo`, `softRegion_eq_pairwise_add_quarter`, `equalPairQubo`, `crossPairQubo`, `VarSubst`, `QuboForm.substitute`, `QuboForm.eval_substitute` |
| Sec. 2.1–2.2 (`main.tex:56–185`): `N`-Queens & LinkedIn Queens (`LQueens`) with initial-condition reduction and region omission | `Queens.lean` | `IsNQueens`, `isNQueens_totalTrue`, `nQueensQubo_eq_zero_iff`, `no_diagAttack_iff_diagLines`, `IsLQueens`, `lQueensReducedQubo_eq_zero_iff`, `lQueensReducedQubo_nonvacuity`, `nQueens4Sol_isNQueens` |
| Sec. 2.4.1–2.4.2 (`main.tex:300–328`): `N`-Queens with hard and soft regions | `Queens.lean` | `IsNQueensWithRegions`, `nQueensRegionsQubo_eq_zero_iff`, `IsNQueensSoftRegions`, `nQueensSoftRegionsQubo₁_eq_add`, `nQueensSoftRegionsQubo₁_eq_min_iff`, `nQueensSoftRegionsQubo₂_eq_zero_iff` |
| Sec. 2.3.1–2.3.4 & 2.4 (`main.tex:191–297`): Arbitrary row/col counts, distant diagonals `d_{ij}`, overlapping & two-count fractional regions, unified QUBO, initial queens | `GeneralizedQueens.lean` | `rowColQubo_init_reduction`, `distantDiagQubo_eq_zero_iff`, `mem_distantDiagSet_max_iff`, `mem_distantDiagSet_one_iff`, `generalQueensExactQubo_eq_zero_iff`, `regionsConsecQubo_eq_min_iff`, `unifiedRegionsQubo_eq_min_iff`, `regionConsecQubo_pair_zero_iff`, `generalizedQueensInitQubo_eq` |
| Sec. 2.3.5 (`main.tex:272–284`): Toroidal & cylindrical `N`-Queens, Pólya's theorem | `GeneralizedQueens.lean` | `IsToroidalNQueens`, `toroidalNQueensQubo_eq_zero_iff`, `exists_isToroidalNQueens_iff` (`↔ Nat.Coprime N 6`), `exists_isToroidalNQueens_minFac_iff` (`↔ 5 ≤ N.minFac`), `toroidal5Queens_witness`, `IsCylindricalNQueens`, `cylindricalNQueensQubo_eq_zero_iff` |
| Sec. 2.5 (`main.tex:330–363`): Tents & Trees (translated constraints `main.tex:340–345`, 4-cycle neighborhood bound `≤ 2`, minimum energy `N_t / 4`) | `TentsAndChess.lean` | `orthoAdj`, `kingAdj`, `treeRegion`, `card_treeRegion_tents_le_two`, `treeRegion_ge_one_iff_one_or_two`, `IsTentsTrees`, `tentsTreesQubo_ge`, `tentsTreesQubo_eq_min_iff`, `tentsTrees_nonvacuity` |
| Sec. 2.6a (`main.tex:364–413`): Coloured Chess Piece Problem & initial-piece elimination | `TentsAndChess.lean` | `IsColouredChess`, `colouredChessQubo_eq_zero_iff`, `colouredChessFreeCells`, `colouredChessInitReducedQubo_eq_zero_iff`, `colouredChessInitReducedQubo_nonvacuity` |
| Sec. 2.6b (`main.tex:415–433`): Max Chess Pieces Problem (with corrected `0`-indexed `Q_n` and `Q_n + λ Q_t` instead of `Q_m` at `main.tex:422, 428, 431`) | `TentsAndChess.lean` | `IsThreatFree`, `threatGraph`, `isThreatFree_iff_isIndepSet`, `maxChessWeightedQubo_minimizer_iff`, `maxChessQubo_minimizer_iff_indepNum`, `maxChessQubo_kings3x3_nonvacuity` |
| Sec. 3.1–3.2 (`main.tex:436–606`): Takuzu, Tango, TTP QUBO (minimum `(NM - N - M) / 2`), global non-repetition, variable-fixing propagation, signed-graph elimination | `TakuzuTango.lean` | `IsTTPCore`, `IsTakuzu`, `IsTango`, `globalNonRepetition_rows_iff`, `globalNonRepetition_cols_iff`, `ttp_row_saturated_ones`, `ttp_row_saturated_zeros`, `ttp_adj_pair_flank_right`, `ttp_adj_pair_flank_left`, `ttpQubo_eq_min_iff`, `ttpFullQubo_eq_min_iff`, `signedGraph_substitution_equiv`, `signedGraph_qubo_reduction`, `signedGraph_free_var_count_acyclic`, `signedGraph_acyclic_nonvacuity`, `takuzu4Sol_witness`, `tango6Sol_witness` |
| Sec. 3.3 (`main.tex:607–656`): Unbalanced regularity (with corrected `M`-column inner sum vs. `N` at `main.tex:613`), diagonal repetition, regions, toroidal/cylindrical boards, equality regions | `TakuzuTango.lean` | `ttpUnbalancedRegQubo_eq_zero_iff`, `ttpDiagLeftRepQubo_eq_min_iff`, `ttpDiagRightRepQubo_eq_min_iff`, `ttpRegionsQubo_eq_min_iff`, `ttpToroidalQubo_eq_min_iff`, `ttpCylindricalQubo_eq_min_iff`, `equality_regions_opposite` |

## Formalization Notes

During formalization of `arXiv:2410.06429`, several constraint formulas and reduction statements in `main.tex` required sharpened formulations or explicit side hypotheses to hold as equivalences. Each note below cites the compiled TeX line in `arXiv:2410.06429` and is backed by a compiling counterexample theorem in Lean under standard Lean axioms together with the sharpened theorem.

1. **Per-cell diagonal union vs. diagonal lines / attacking pairs (`main.tex:73`, `main.tex:260`):**
   Summing over the full union $D_{ij}$ of both diagonals through $(i,j)$ and requiring $\sum_{(k,l)\in D_{ij}} x_{kl} \le 1$ for every cell $(i,j)$ is strictly stronger than the `N`-Queens diagonal rule, because an empty cell can lie at the intersection of two occupied opposite-direction diagonals. On the valid `4 × 4` solution `nQueens4Sol`, cell `(0, 2)` sees two queens in `diagUnion 4 (0, 2)` (`literal_perCell_diagUnion_counterexample`). The intended condition is equivalent to at most one queen per diagonal line (`no_diagAttack_iff_diagLines`) or per attacking pair (`nQueensQubo_eq_zero_iff`, `regionConsecQubo_pair_zero_iff`).

2. **Per-cell adjacent-diagonal sum in LinkedIn Queens (`main.tex:81`):**
   Similarly, requiring $x_{ij} + X_{i+1,j+1} + X_{i-1,j+1} + X_{i+1,j-1} + X_{i-1,j-1} \le 1$ at every cell $(i,j)$ fails at empty cells flanked by two diagonally adjacent queens. On the valid `6 × 6` `LQueens` solution `lQueens6Sol`, empty cell `(1, 1)` has two diagonally adjacent queens at `(0, 0)` and `(2, 2)` (`literal_lQueens_perCell_adjDiag_counterexample`). The pairwise adjacent-diagonal QUBO `lQueensReducedQubo` enforces the intended condition (`lQueensReducedQubo_eq_zero_iff`).

3. **Diagonally adjacent exclusion for initial queens in `LQueens` (`main.tex:92–95`, `main.tex:166–171`):**
   The initial-condition list fixes variables in the same row, column, and region as each initial queen in $A_I$ to $0$, without explicitly excluding cells diagonally adjacent to $A_I$ from $A_C$. Dropping diagonal adjacency from the exclusion leaves a `5 × 5` configuration with zero reduced QUBO energy that places a queen diagonally adjacent to the initial queen (`lQueens_init_missing_diag_exclusion_counterexample`). Including adjacent-diagonal exclusion in `lQueensFreeCells` restores the exact equivalence (`lQueensReducedQubo_eq_zero_iff`, witnessed by `lQueensReducedQubo_nonvacuity`).

4. **Active-coverage condition for omitting one region in `LQueens` (`main.tex:144`, `main.tex:177`):**
   Omitting one active region $k_0 \in A_R$ from $Q_g$ yields an exact equivalence only when every uninitialized row, column, and region retains at least one cell in $A_C$. When an uninitialized region has no remaining cells in $A_C$, dropping an active region admits a `5 × 5` zero-energy configuration placing two queens in the omitted region and zero in the blocked region (`lQueens_dropped_region_empty_counterexample`). `lQueensReducedQubo_eq_zero_iff` states these exact coverage hypotheses explicitly (witnessed by `lQueensReducedQubo_nonvacuity`).

5. **Self-inclusive diagonal set in Eq. (14) (`main.tex:249`):**
   Eq. (14) sums over $D_{ij}$ (defined as including $(i,j)$ at `main.tex:74`) rather than the irreflexive diagonal set, adding $x_{ij}^2 = x_{ij}$ for each occupied cell; on `nQueens4Sol` this gives energy `4` rather than `0` (`eq_general1_selfInclusive_diag_counterexample`). Using irreflexive threat sets (`distantDiagSet`, `generalQueensExactQubo_eq_zero_iff`) restores exact zero-energy characterization.

6. **Bidirectional initial-piece threat exclusion in Coloured Chess (`main.tex:382`):**
   With heterogeneous chess pieces, the threat relation need not be symmetric. Fixing only cells threatened *by* $A_I$ (without also fixing cells that *threaten* $A_I$) allows a zero-energy configuration whose free piece attacks an initial piece (`colouredChess_asymmetric_threat_counterexample`). Excluding both forward-threatened and backward-threatening cells in `colouredChessFreeCells` gives the exact equivalence (`colouredChessInitReducedQubo_eq_zero_iff`, witnessed by `colouredChessInitReducedQubo_nonvacuity`).

7. **Sharp penalty threshold in Max Chess Pieces (`main.tex:428–433`):**
   For a general (possibly asymmetric) irreflexive threat relation with positive piece weights $w_u > 0$, choosing $\lambda > \max_u w_u$ (in particular $\lambda > 1$ for unit weights) guarantees that global minimizers of `maxChessWeightedQubo` coincide exactly with maximum-weight threat-free placements (`maxChessWeightedQubo_minimizer_iff`, `maxChessQubo_minimizer_iff_indepNum`, witnessed by `maxChessQubo_kings3x3_nonvacuity`). At the boundary $\lambda = 1$, an infeasible configuration can tie the optimal threat-free energy (`maxChessQubo_lambda_one_tie_counterexample`).

8. **Acyclicity and component-separation hypotheses for the TTP free-variable bound (`main.tex:591`, `main.tex:659`):**
   The paper states that after eliminating initialized cells and `=`/`x` edges, at most $NM - N_{I0} - N_{I1} - N_{He} - N_{Hc} - N_{Ve} - N_{Vc}$ variables remain. When the signed constraint graph contains a cycle (`ttp_var_count_cycle_counterexample`: a 4-cycle leaves `1 > 0` free variable) or connects two initialized cells (`ttp_var_count_init_edge_counterexample`: one edge between two initialized cells leaves `2 > 1` free variables), the actual number of free variables exceeds that expression. Under acyclicity of the constraint graph, disjointness of $A_{I0}$ and $A_{I1}$, and at most one initialized cell per connected component, the formula holds with exact equality (`signedGraph_free_var_count_acyclic`, witnessed by `signedGraph_acyclic_nonvacuity`).
