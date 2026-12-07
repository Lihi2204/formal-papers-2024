# Horadam Cubes (`arXiv:2410.03193v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of Luka Podrug, *"Horadam cubes"* (`arXiv:2410.03193v1`), proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, zero external axioms, and zero conjectural hypotheses. All definitions, theorems, corollaries, remarks, concrete examples, Tables 1–3, and the general constructions and concrete witnesses depicted in Figures 1–11 are formalized inside `namespace Papers.arxiv_2410_03193` and exported by [`../arxiv_2410_03193.lean`](Papers/arxiv_2410_03193/), with repaired statement discrepancies and explicit positivity bounds (`1 ≤ a`, `1 ≤ b`) documented under `## Formalization Notes` below and witnessed in [`DiscrepancyWitnesses.lean`](Papers/arxiv_2410_03193/DiscrepancyWitnesses.lean).

## Source & Attribution

- **Title**: *Horadam cubes*
- **Author(s)**: Luka Podrug
- **Copyright**: Copyright © 2024 Luka Podrug (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.03193 (`arXiv:2410.03193v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Shared Carriers

The formalization builds on Mathlib and shared reusable graph-theory and linear-recurrence modules in `PaperLib/`:

- `PaperLib.Algebra.LinearRecurrence.Horadam` (`LinearRecurrence.horadam`)
- `PaperLib.Combinatorics.SpectralGraph.BoxProduct` (`SimpleGraph.boxProd`, `SimpleGraph.boxPower`)
- `PaperLib.Combinatorics.GraphMinor.Contraction` (`SimpleGraph.quotientGraph`)
- `PaperLib.Combinatorics.ExtremalGraphTheory.HamiltonianExtremal` (`SimpleGraph.HasHamiltonianPath`, `SimpleGraph.IsHamiltonian`)
- `PaperLib.Combinatorics.SimpleGraph.FibonacciCube` (`SimpleGraph.IsFibonacciString`, `SimpleGraph.fibonacciCube`, `SimpleGraph.dist_fibonacciCube`, `SimpleGraph.connected_fibonacciCube`, `SimpleGraph.card_fibonacciString`)
- `PaperLib.Combinatorics.SimpleGraph.FibonacciCubeDecomp` (`SimpleGraph.FibonacciString`, `SimpleGraph.fibonacciStringHeadZeroEquiv`, `SimpleGraph.fibonacciCubeTwoIsoPathGraphThree`)
- `PaperLib.Combinatorics.SimpleGraph.MedianEmbedding` (`SimpleGraph.IsMedianGraph`, Mulder's theorem `SimpleGraph.isMedianGraph_iff_exists_embedding_hypercubeGraph_isMedianClosed`)
- `PaperLib.Combinatorics.SimpleGraph.CubePolynomial` (`SimpleGraph.IsInducedHypercube`, `SimpleGraph.inducedCubeCount`, `SimpleGraph.cubePolynomial`)
- `PaperLib.Combinatorics.SimpleGraph.InducedCubePolynomial` (`SimpleGraph.cubeNumber`, `SimpleGraph.eval_one_cubePolynomial_nat`, `SimpleGraph.IsInducedHypercube.sumGraph_iff`, `SimpleGraph.cubePolynomial_sumGraph`)

## Module Map

- Umbrella export: [`../arxiv_2410_03193.lean`](Papers/arxiv_2410_03193/)
- [`Defs.lean`](Papers/arxiv_2410_03193/Defs.lean): free monoid of Horadam strings (`IsHoradamList`), vertex type `HoradamVertex`, count sequence `horadamCount` ($s^{a,b}_n$), recurrence (`horadamCount_add_two`), modified Fibonacci polynomials `modFibSeq` and binomial sum (`horadamCount_eq_sum_choose`), Fibonacci/Pell/Jacobsthal specializations, rational generating function (`horadamSeqPowerSeries_rat_eq_inv`), and the Horadam cube `horadamCube` ($\Pi^{a,b}_n$).
- [`Decomposition.lean`](Papers/arxiv_2410_03193/Decomposition.lean): Section 3 canonical prefix (`horadamCube_decomp_adj_iff`, `horadamCube_decomp_cross_edges`) and suffix (`horadamCube_snoc_decomp_adj_iff`) decompositions (Theorem 1, Figures 3–4), bipartivity via coordinate-sum parity (`horadamColoring`, `isBipartite_horadamCube`, Theorem 2), and Fibonacci cube specializations (`horadamOneOneIsoFibonacciCubeZero`, `horadamOneOneIsoFibonacciCubeSucc`).
- [`GridQuotient.lean`](Papers/arxiv_2410_03193/GridQuotient.lean): Section 3 threshold map `rhoMap`, grid fiber decomposition `rhoFiberIsoGrid` ($P_a^{\square (n-2k)} \square P_b^{\square k}$, Figure 5), and quotient isomorphism `horadamQuotientIsoFibonacciCube` ($\Pi^{a,b}_n / \rho \simeq_g \Gamma_{n-1}$, Theorem 3) with concrete checks for $\Pi^{3,2}_3$ and $\Pi^{1,2}_5$.
- [`Edges.lean`](Papers/arxiv_2410_03193/Edges.lean): Section 4 edge counts `horadamEdgeCount` ($e^{a,b}_n$), recurrence `horadamEdgeCount_add_two`, rational generating function `horadamEdgePowerSeries_rat_eq`, Table 1 formulas (`horadamEdgeCount_three`–`horadamEdgeCount_six`), vertex-convolution identity (Theorem 4, with Fibonacci, $a = 1$, and Jacobsthal corollaries), alternating binomial formula (Theorem 5), and $a = 2$ derivative identity / Pell formula (`two_mul_horadamEdgeCount_two_left`, `two_mul_horadamEdgeCount_two_one`).
- [`Median.lean`](Papers/arxiv_2410_03193/Median.lean): Section 5 induced hypercube embedding `sigmaEmbedding` into $Q_{(a+b-1)n}$ (Theorem 6), Remark 7 concrete values, non-induced Jacobsthal homomorphism `jacobsthalTauHom` and Remark 8 / Figure 6 non-edge witnesses, connectedness (`connected_horadamCube`), median closure (`isMedianClosed_range_sigmaEmbedding`), and median graph property (`isMedianGraph_horadamCube`, Theorem 10 via Mulder's Theorem 9) with the `042, 204, 110 ↦ 112` witness (Figure 7).
- [`Degrees.lean`](Papers/arxiv_2410_03193/Degrees.lean): Section 6 vertex-degree formulas (`degree_horadamVertexConsSingle`, `degree_horadamVertexConsPair`), degree counts `degreeCount` ($\Delta_{n,k}$) and `degreeCountInt`, Theorem 11 ($a \ge 2, b \ge 1$) and repaired Theorem 12 ($a = 1, b \ge 1$) recurrences and initial values, plus local counterexample witnesses.
- [`DegreesGF.lean`](Papers/arxiv_2410_03193/DegreesGF.lean): Section 6 bivariate generating functions `degreeGF` ($\Delta(x,y)$) and `degreeZeroGF` ($\Delta^0(x,y)$), coupled $\Delta^0$ functional systems (`degreeGF_system_two_le`, `degreeGF_system_one`), rational generating functions `degreeGFRatFunc_two_le_eq_inv` and `degreeGFRatFunc_one_eq_mul_inv`, and explicit verification of Table 2 (`table2_one_two`, `table2_two_two`, `table2_three_two`).
- [`Subcubes.lean`](Papers/arxiv_2410_03193/Subcubes.lean): Section 7 cube coefficients at dimensions `0` and `1` (`horadamCubeCoeff_zero`, `horadamCubeCoeff_one`), base cases at $n = 0, 1$ (repaired $c_1(\Pi^{a,b}_1) = a - 1$), spine-level classification `horadamDecompLevel`, and Theorem 13 recurrence (`horadamCubeCoeff_add_two`, `horadamCubeCoeffInt_add_two`).
- [`SubcubesGF.lean`](Papers/arxiv_2410_03193/SubcubesGF.lean): Section 7 cube polynomials (`horadamCubePolynomial_zero`, `horadamCubePolynomial_one`, Corollary 2 `horadamCubePolynomial_add_two`), bivariate cube generating function (`denom_mul_horadamCubeGF`, `horadamCubeGFRatFunc_eq_inv`, Theorem 13), cube numbers (`horadamCubeNumber_add_two`, `horadamCubeNumGFRat_eq_inv`, Corollary 1), and explicit Table 3 verification (`table3_one_two`, `table3_three_two`).
- [`WalkSplice.lean`](Papers/arxiv_2410_03193/WalkSplice.lean): generic `SimpleGraph.Walk` path-snaking (`boxProdPathSnake`, `boxProdPathSnakeDown`), even-height spine-and-snake cycle (`boxProdEvenCycle`), disjoint cycle splicing (`spliceDisjointCycles`), subpath replacement (`replaceSubpathInCycle`), and grid folding (`boxProdPathFold`).
- [`HamiltonianPath.lean`](Papers/arxiv_2410_03193/HamiltonianPath.lean): Section 8 canonical endpoints `hamStart` / `hamEnd`, inductive Hamiltonian path `horadamHamWalk`, Theorem 14 (`hasHamiltonianPath_horadamCube`, Figure 8), edge-containment lemmas, and contiguous prefix/suffix lemmas.
- [`HamiltonianCycle.lean`](Papers/arxiv_2410_03193/HamiltonianCycle.lean): Section 8 Theorem 15 (`isHamiltonian_horadamCube_even_even` for even $a \ge 2$ and even $b \ge 0$, including $b = 0$, Figure 9), Theorem 16 (`isHamiltonian_horadamCube_even_odd` for even $a \ge 2$, odd $b$, odd $n \ge 3$), and even-dimension near-Hamiltonian cycles (`exists_nearHamiltonianCycle_horadamCube_even_odd`).
- [`HamiltonianCycleOdd.lean`](Papers/arxiv_2410_03193/HamiltonianCycleOdd.lean): Section 8 Theorem 17 (`isHamiltonian_horadamCube_odd_odd` for odd $a, b$, $n = 3k - 1, k \ge 2$, Figures 10–11) and exact parity classification of $s^{a,b}_n$ (`horadamCount_odd_of_odd_even`, `horadamCount_even_iff`).
- [`Hamiltonicity.lean`](Papers/arxiv_2410_03193/Hamiltonicity.lean): Section 8 Corollary 3 (`corollary_hamiltonicity`, `hasHamiltonianPath_horadamCube_all`, `isHamiltonian_horadamCube_of_even_card` for $a \ge 1, b \ge 0$), metallic cube (`b = 1`) specializations (`hasHamiltonianPath_metallicCube`, `isHamiltonian_metallicCube_even`, `isHamiltonian_metallicCube_odd`), `n = 2` sharpness (`not_isHamiltonian_horadamCube_two_two_two`), and bipartite odd-order non-Hamiltonicity (`not_isHamiltonian_horadamCube_of_odd_card`).
- [`DiscrepancyWitnesses.lean`](Papers/arxiv_2410_03193/DiscrepancyWitnesses.lean): genuine-carrier counterexamples and boundary witnesses for all verified source discrepancies documented under `## Formalization Notes`.

## Source Correspondence

| Source item (`main.tex`) | Primary Lean declarations |
| :--- | :--- |
| Sec. 2 (Eqs. (2.1)–(2.3), $\Pi^{a,b}_n$, Figs. 1–2) | `horadamCount_add_two`, `horadamCount_eq_modFibSeq`, `horadamCount_eq_sum_choose`, `horadamSeqPowerSeries_rat_eq_inv`, `horadamCube` |
| Sec. 3 Theorem 1 (Canonical decomposition, Fig. 3) | `horadamCube_decomp_adj_iff`, `horadamCube_decomp_cross_edges` |
| Sec. 3 Theorem 2 (Bipartivity, Fig. 4) | `horadamColoring_proper`, `isBipartite_horadamCube` |
| Sec. 3 Theorem 3 (Grid decomposition & quotient, Fig. 5) | `card_range_rhoMap`, `rhoFiberIsoGrid`, `horadamQuotientIsoFibonacciCube` |
| Sec. 4 Table 1, Thms. 4 & 5, $a=2$ identity | `horadamEdgeCount_add_two`, `horadamEdgePowerSeries_rat_eq`, `horadamEdgeCount_eq_sum_horadamCount`, `horadamEdgeCount_eq_sum_choose`, `two_mul_horadamEdgeCount_two_left` |
| Sec. 5 Thm. 6, Remarks 7–8 (Fig. 6), Thm. 9 (Mulder), Thm. 10 (Fig. 7) | `sigmaEmbedding`, `exists_embedding_horadamCube_hypercubeGraph`, `jacobsthalTauHom_four_not_embedding`, `SimpleGraph.isMedianGraph_iff_exists_embedding_hypercubeGraph_isMedianClosed`, `isMedianGraph_horadamCube` |
| Sec. 6 Thms. 11 & 12, Bivariate GFs, Table 2 | `degreeCountInt_recurrence_two_le`, `degreeCountInt_recurrence_one`, `degreeGFRatFunc_two_le_eq_inv`, `degreeGFRatFunc_one_eq_mul_inv`, `table2_one_two`, `table2_two_two`, `table2_three_two` |
| Sec. 7 Thm. 13, Cors. 1 & 2, Table 3 | `horadamCubeCoeff_add_two`, `horadamCubeGFRatFunc_eq_inv`, `horadamCubeNumber_add_two`, `horadamCubeNumGFRat_eq_inv`, `horadamCubePolynomial_add_two`, `table3_one_two`, `table3_three_two` |
| Sec. 8 Thms. 14–17 (Figs. 8–11), Cor. 3 (Hamiltonicity) | `hasHamiltonianPath_horadamCube`, `isHamiltonian_horadamCube_even_even`, `isHamiltonian_horadamCube_even_odd`, `isHamiltonian_horadamCube_odd_odd`, `corollary_hamiltonicity`, `isHamiltonian_metallicCube_odd` |

## Formalization Notes

All line numbers and theorem/remark counters below refer to compiled `main.tex` (`arXiv:2410.03193v1`, Luka Podrug, *"Horadam cubes"*). Every mathematical discrepancy listed in Items 1–6 is witnessed by a `sorry`-free counterexample theorem proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in [`DiscrepancyWitnesses.lean`](Papers/arxiv_2410_03193/DiscrepancyWitnesses.lean) (and [`Degrees.lean`](Papers/arxiv_2410_03193/Degrees.lean)), and the repaired statements are proved in the corresponding formalization modules.

1. **Modified Fibonacci Polynomial Index Shift (`main.tex:120`–`122`, Equation (2.2) vs. line 122)**:
   - Line 122 defines the modified Fibonacci polynomials recursively by $F_0(x, y) = 1$, $F_1(x, y) = x$, and $F_n(x, y) = x F_{n-1}(x, y) + y F_{n-2}(x, y)$ ($n \ge 2$), while line 120 states $s^{a,b}_n = F_{n+1}(a, b)$. Under line 122's initial conditions, $s^{a,b}_n = F_n(a, b)$ rather than $F_{n+1}(a, b)$ (for $a = 2, b = 1, n = 0$, $s^{2,1}_0 = 1 = F_0(2, 1) \ne 2 = F_1(2, 1)$).
   - **Lean repair & witness**: `Papers.arxiv_2410_03193.horadamCount_eq_modFibSeq` and `Papers.arxiv_2410_03193.horadamCount_eq_sum_choose` in [`Defs.lean`](Papers/arxiv_2410_03193/Defs.lean); counterexample `Papers.arxiv_2410_03193.discrepancy_modFibSeq_shift_counterexample` in [`DiscrepancyWitnesses.lean`](Papers/arxiv_2410_03193/DiscrepancyWitnesses.lean).

2. **Remark 7 Binary Encoding of `04` (`main.tex:667` vs. `main.tex:767`)**:
   - For $a = 3, b = 2$, line 667 writes $\sigma(04) = 1110001$ (7 bits, omitting one `0` in the second `(a + b - 1) = 4`-bit block), whereas Theorem 6 maps words of length `n = 2` into $Q_{(a+b-1)n} = Q_8$, and line 767 gives the true 8-bit image $\sigma(04) = 11100001$.
   - **Lean repair & witness**: `Papers.arxiv_2410_03193.sigmaEmbedding_three_two_examples` in [`Median.lean`](Papers/arxiv_2410_03193/Median.lean) and `Papers.arxiv_2410_03193.discrepancy_sigma_04_length_check` in [`DiscrepancyWitnesses.lean`](Papers/arxiv_2410_03193/DiscrepancyWitnesses.lean).

3. **Theorem 12 Initial Values and Table 2 Row `n = 1` (`main.tex:882` and `main.tex:932`)**:
   - Theorem 12 states initial values $\Delta_{0,0} = 1$, $\Delta_{1,1} = 0$, $\Delta_{2,1} = 2$, and $\Delta_{2,2} = b - 2$. This omits the nonzero value $\Delta_{1,0} = 1$ (since $\Pi^{1,b}_1$ is an isolated single vertex `0` of degree `0`, needed in the recurrence at $n = 3$ and $n = 4$), and states $\Delta_{2,2} = b - 2$ instead of $\Delta_{2,2} = b - 1$ (since $\Pi^{1,b}_2 \simeq_g P_{b+1}$ has `b + 1` vertices `00, 01, …, 0b` forming a path: the endpoints `00` and `0b` have degree `1` giving $\Delta_{2,1} = 2$ for $b \ge 1$, while for $b \ge 2$ the `b - 1` interior vertices `01, …, 0(b - 1)` have degree `2` giving $\Delta_{2,2} = b - 1$, and for $a = 1, b = 2$, $\Delta_{2,2} = 1 \ne 0$).
   - In Table 2 (`main.tex:932`) for $a = 1, b = 2$, row $n = 1$ prints $\Delta_{1,1} = 1$, whereas $\Delta_{1,0} = 1$ and $\Delta_{1,1} = 0$.
   - **Lean repair & witness**: `Papers.arxiv_2410_03193.degreeCount_init_one`, `Papers.arxiv_2410_03193.discrepancy_thm10_init_witness`, and `Papers.arxiv_2410_03193.discrepancy_table2_one_two_row1` in [`Degrees.lean`](Papers/arxiv_2410_03193/Degrees.lean), `Papers.arxiv_2410_03193.table2_one_two` in [`DegreesGF.lean`](Papers/arxiv_2410_03193/DegreesGF.lean), and `Papers.arxiv_2410_03193.discrepancy_thm10_and_b_zero_counterexamples` in [`DiscrepancyWitnesses.lean`](Papers/arxiv_2410_03193/DiscrepancyWitnesses.lean).

4. **Theorem 13 Initial Value `c_1` (`main.tex:974`)**:
   - Line 974 prints $c_1(\Pi^{a,b}_n) = a - 1$ (with `n` instead of `1`). For `n ≥ 2` this fails in general (for example, $c_1(\Pi^{2,1}_2) = e^{2,1}_2 = 5 \ne 1$), whereas $c_1(\Pi^{a,b}_1) = a - 1$.
   - **Lean repair & witness**: `Papers.arxiv_2410_03193.horadamCubeCoeff_base_one_one` in [`Subcubes.lean`](Papers/arxiv_2410_03193/Subcubes.lean) and `Papers.arxiv_2410_03193.discrepancy_cubeCoeff_one_counterexample` in [`DiscrepancyWitnesses.lean`](Papers/arxiv_2410_03193/DiscrepancyWitnesses.lean).

5. **Figure 11 Dimension Label vs. Vertex Labels (`main.tex:1285`–`1351`)**:
   - The text and caption state $\Pi^{1,3}_6$, whereas the TikZ figure draws 40 vertices labeled by 5-letter Horadam strings, which are the vertices of $\Pi^{1,3}_5$ ($n = 3 \cdot 2 - 1 = 5$ in Theorem 17). Moreover, $\Pi^{1,3}_6$ has $s^{1,3}_6 = 97$ vertices (odd order) and is bipartite, so $\Pi^{1,3}_6$ is not Hamiltonian.
   - **Lean witness**: `Papers.arxiv_2410_03193.discrepancy_fig11_dimension_check` in [`DiscrepancyWitnesses.lean`](Papers/arxiv_2410_03193/DiscrepancyWitnesses.lean).

6. **Positivity Hypotheses `1 ≤ a` and `1 ≤ b` (`main.tex:112` and downstream results)**:
   - Section 2 (`main.tex:112`) introduces $a, b \ge 0$; Theorems 6, 10, and 14 explicitly state $a, b \ge 1$, whereas Theorems 3, 4, 5, 11, 12, 13, 15, 16, Corollaries 1–3, and Section 4 omit explicit $1 \le a$ or $1 \le b$ hypotheses.
   - At `a = 0` (e.g. `b = 2` or `b = 1`): $\Pi^{0,2}_1$, $\Pi^{0,2}_3$, and $\Pi^{0,1}_3$ are empty (`s^{0,2}_1 = s^{0,2}_3 = s^{0,1}_3 = 0`), so $e^{0,2}_1 = 0 \ne -1$, $c_1(\Pi^{0,2}_1) = 0 \ne -1$, $c(\Pi^{0,2}_1) = 0 \ne -1$, $C(\Pi^{0,2}_1, x) = 0 \ne -x$, and $\Pi^{0,2}_1$, $\Pi^{0,2}_3$, $\Pi^{0,1}_3$ have no Hamiltonian path or cycle (contradicting Theorems 15, 16, and Corollary 3 even though $a = 0, b = 2$ are even, $0$ and $1$ are even/odd, and $s^{0,2}_3 = 0$ is even); $\Pi^{0,2}_2 \simeq_g P_2$ has $e^{0,2}_2 = 1 \ne 2$ (contradicting $2a^2 - 2a + b$, Theorem 4, Theorem 5, and Theorem 13); and `rho` sends `00` to `11`, which is not a Fibonacci string (Theorem 3, `main.tex:454`).
   - At `b = 0`: for `a = 1, b = 0, n = 2`, $\Pi^{1,0}_2$ is a single vertex so $|\rho(V(\Pi^{1,0}_2))| = 1 < 2 = F_3$ (Theorem 3, `main.tex:460`) and $\Delta_{2,1} = 0 \ne 2$ (Theorem 12, `main.tex:878`); for `a = 2, b = 0, n = 2`, $\Pi^{2,0}_2 \simeq_g P_2 \square P_2 = C_4$ has $\Delta_{2,2} = 4 \ne 2$ (Theorem 11, `main.tex:778`). Conversely, Theorem 15 (`Even a, 2 ≤ a, Even b`, including `b = 0`) and Corollary 3 (`1 ≤ a, b ≥ 0`) do hold at `b = 0` via $\Pi^{a,0}_n \simeq_g P_a^{\square n}$.
   - **Lean repair & witnesses**: Explicit `1 ≤ a` (and `1 ≤ b` where needed in Theorems 3, 11, and 12) bounds are placed on the respective theorems across [`GridQuotient.lean`](Papers/arxiv_2410_03193/GridQuotient.lean), [`Edges.lean`](Papers/arxiv_2410_03193/Edges.lean), [`Degrees.lean`](Papers/arxiv_2410_03193/Degrees.lean), [`DegreesGF.lean`](Papers/arxiv_2410_03193/DegreesGF.lean), [`Subcubes.lean`](Papers/arxiv_2410_03193/Subcubes.lean), [`SubcubesGF.lean`](Papers/arxiv_2410_03193/SubcubesGF.lean), [`HamiltonianCycle.lean`](Papers/arxiv_2410_03193/HamiltonianCycle.lean), and [`Hamiltonicity.lean`](Papers/arxiv_2410_03193/Hamiltonicity.lean); witnessed by `discrepancy_edgeCount_a_zero_counterexample`, `discrepancy_edgeCount_thm4_thm5_a_zero`, `discrepancy_cubeCoeff_one_counterexample`, `discrepancy_thm10_and_b_zero_counterexamples`, and `discrepancy_b_zero_grid_and_a_zero_ham_counterexamples` in [`DiscrepancyWitnesses.lean`](Papers/arxiv_2410_03193/DiscrepancyWitnesses.lean), and `discrepancy_thm9_b_zero_counterexample` in [`Degrees.lean`](Papers/arxiv_2410_03193/Degrees.lean).

7. **Minor Typographical Notes**:
   - `main.tex:132` writes $v_2 = y_1 \cdots y_m$ instead of $v_2 = y_1 \cdots y_n$ in the Hamming-distance adjacency condition; and the Fibonacci specialization at $a = b = 1$ gives $\Pi^{1,1}_0 \simeq_g \Gamma_0$ and $\Pi^{1,1}_{n+1} \simeq_g \Gamma_n$ (`horadamOneOneIsoFibonacciCubeZero`, `horadamOneOneIsoFibonacciCubeSucc` in [`Decomposition.lean`](Papers/arxiv_2410_03193/Decomposition.lean)) by dropping the forced leading `0`.
   - `main.tex:569` omits the subscript $n$ on the left-hand side $e^{a,b}$ of Equation (4.1), and Table 1 (`main.tex:577`) labels the second column $e^a_n$ instead of $e^{a,b}_n$.
   - `main.tex:997` (Table 3) writes lowercase $c(\Pi^{1,2}_n, x)$ and $c(\Pi^{3,2}_n, x)$ rather than $C(\Pi^{a,b}_n, x)$.

## Verification

Build and lint/axiom-check the formalization with:

```bash
lake build
lake exe runLinter --no-build
```
