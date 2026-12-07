# On Tight Tree‐Complete Hypergraph Ramsey Numbers

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jiaxi Nie, *"On tight tree-complete hypergraph Ramsey numbers"* (`arXiv:2412.19461`, *Journal of Graph Theory*). Every definition, proposition, theorem, figure witness, and concluding-remark counterexample in the compiled preprint is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero external megatheorem axioms; the paper's three open conjectures/questions are stated as `Prop` definitions.

## Formalization Notes

Source: Jiaxi Nie, *"On tight tree-complete hypergraph Ramsey numbers"*, `arXiv:2412.19461` (https://arxiv.org/abs/2412.19461; DOI: https://doi.org/10.1002/jgt.70054).

### 1. Section 2 Upper-Bound Formula Boundary Regimes (`main.tex` lines 132–147)

- **Source location**: Section 2 (*Upper bounds*), Proposition 2.2 (`main.tex` lines 132–137) and its proof (`main.tex` lines 139–147).
- **Statement in `arXiv:2412.19461`**:
  > Let $r \ge 2$ and let $T$ be a tight $r$-tree with $k$ edges, then
  > $$R(T, n) \le 2(k - 1)\left(\frac{2en}{r - 1}\right)^{r - 1}.$$
- **Note**:
  In the proof (`main.tex` line 140), the author sets the host vertex count equal to the real expression $N = 2(k - 1)\left(\frac{2en}{r - 1}\right)^{r - 1}$ and chooses the vertex retention probability $p = \left(\frac{N}{2(k - 1)\binom{N}{r - 1}}\right)^{1/(r - 1)}$ without rounding $N$ up to an integer or restricting to $k \ge 2$ and $n \ge r - 1$. In two boundary regimes, that real expression is strictly smaller than $n$, whereas every non-empty $r$-graph $T$ satisfies $R(T, n) \ge n$ (and $R(T, n) = n$ whenever $n < r$ or $k = 1$):
  1. **Single-edge tight $r$-trees ($k = 1$)**: A single $r$-edge vacuously satisfies Definition 1 and Eq. (1), giving $2(k - 1)(2en / (r - 1))^{r - 1} = 0$, while $R(T, n) = n \ge 1$ for every $n \ge 1$.
  2. **Small $n$ relative to $r$ ($1 \le n \ll r$) even for non-trivial spanning tight $r$-trees ($k \ge r + 1$)**: When $2en < r - 1$, the factor $(2en / (r - 1))^{r - 1}$ decays exponentially in $r$, so $2(k - 1)(2en / (r - 1))^{r - 1} < n = R(T, n)$. For instance, at $r = 20$ and $n = 2$, the $20$-uniform tight path $T = P_{40}^{(20)}$ on $40$ vertices is a non-trivial tight $20$-tree with $k = 21$ edges and no isolated vertices, yet $R(T, 2) = 2$ while
     $$2(21 - 1)\left(\frac{4e}{19}\right)^{19} < 40 \left(\frac{12}{19}\right)^{19} < 0.007 < 2.$$
     Similarly, at $r = 8, k = 2, n = 1$, $2(2 - 1)(2e / 7)^7 < 2(6/7)^7 < 1 = R(T, 1)$.
- **Impact on Theorem 1.1**: **None.** For all $2 \le r \le 7$ and $k \ge 2$, $(2e / (r - 1))^{r - 1} > 1/2$, and taking $N = \lfloor 2(k - 1)(2en / (r - 1))^{r - 1} \rfloor$ yields an altered independent set of expected size strictly exceeding $n - 1$ (hence at least $n$ as an integer). Consequently, the literal bound holds without modification for every $2 \le r \le 7$, every tight $r$-tree with $k \ge 2$ edges, and every integer $n \ge 1$, which covers Theorem 1.1 ($r = 3$ or $4$, where non-triviality forces $k \ge r + 1 \ge 4$) in full generality.
- **Formalized counterexamples and amended statements (`Papers/arxiv_2412_19461/UpperBound.lean`)**:
  - `Papers.arxiv_2412_19461.counterexample_prop22_single_edge`: disproves the unguarded inequality at $r = 3$, $T = \mathrm{tightPath}\ 3\ 3$ ($k = 1$, spanning), $n = 4$.
  - `Papers.arxiv_2412_19461.counterexample_prop22_nontrivial_small_n`: disproves the unguarded inequality on a non-trivial spanning tight $20$-tree at $r = 20$, $T = \mathrm{tightPath}\ 20\ 40$ ($k = 21$, `IsNontrivial T`), $n = 2$.
  - `Papers.arxiv_2412_19461.sharpness_le_seven_prop22`: shows that $r \le 7$ is sharp for $k \ge 2, n \ge 1$ via $r = 8$, $T = \mathrm{tightPath}\ 8\ 9$ ($k = 2$), $n = 1$.
  - `Papers.arxiv_2412_19461.ramseyNumber_le_upperBoundFormula_of_sub_one_le`: proves the exact literal bound $R(T, n) \le 2(k - 1)(2en / (r - 1))^{r - 1}$ for all $r \ge 2$, $k \ge 2$, and $n \ge r - 1$.
  - `Papers.arxiv_2412_19461.ramseyNumber_le_upperBoundFormula_of_le_seven`: proves the exact literal bound for all $2 \le r \le 7$, $k \ge 2$, and $n \ge 1$.
  - `Papers.arxiv_2412_19461.ramseyNumber_le_upperBoundFormula_add_self`: proves the unconditional bound $R(T, n) \le 2(k - 1)(2en / (r - 1))^{r - 1} + n$ for all $r \ge 2$, all tight $r$-trees $T$, and all $n \in \mathbb{N}$.

## Source & Attribution

- **Title**: *On Tight Tree‐Complete Hypergraph Ramsey Numbers*
- **Author(s)**: Jiaxi Nie
- **Copyright**: Copyright © 2026 Jiaxi Nie (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.19461 (`arXiv:2412.19461v1`); DOI: https://doi.org/10.1002/jgt.70054; *Journal of Graph Theory*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Verification status**: Complete `sorry`-free formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), using zero custom or external axioms.
- **Namespace**: All paper-specific declarations reside in `namespace Papers.arxiv_2412_19461`, built over finite $r$-uniform hypergraphs (`TauCeti.UniformHypergraph r V`), tight $r$-trees (`TauCeti.UniformHypergraph.IsTightTree`), and directed graphs (`Digraph`).
- **Main theorem (Theorem 1.1)**: `exists_tightTree_ramseyNumber_bounds` proves that for $r = 3$ or $r = 4$ and any non-trivial tight $r$-tree $T$, there exist constants $c_1, c_2 > 0$ such that
  $$c_1 n^{r - 1} \le R(T, n) \le c_2 n^{r - 1}$$
  for every integer $n \ge 1$, accompanied by explicit constants (`tightTree_ramseyNumber_explicit_bounds_three` with $c_1 = 1/5$, `tightTree_ramseyNumber_explicit_bounds_four` with $c_1 = 1/8000$), asymptotic `=Θ[Filter.atTop]` formulations (`ramseyNumber_isTheta_pow`), and instantiations on concrete path and branching tight $3$- and $4$-trees.
- **Statement boundary note**: As documented in `## Formalization Notes`, Proposition 2.2 in Section 2 (`main.tex` lines 132–137), $R(T, n) \le 2(k - 1)(2en / (r - 1))^{r - 1}$, omits the boundary conditions $k \ge 2$ and $n \ge r - 1$ (or an additive $+ n$ rounding term when choosing the integer vertex count $N$ in its proof). In `UpperBound.lean`, we prove the exact formula both for $k \ge 2 \wedge n \ge r - 1$ and for all $2 \le r \le 7$, $k \ge 2$, and $n \ge 1$, prove the unconditional $+ n$ upper bound for all $r \ge 2$, all tight $r$-trees $T$, and all $n \in \mathbb{N}$, and provide compiling counterexamples in the excluded boundary regimes. Because $r \in \{3, 4\} \subseteq [2, 7]$ and every non-trivial tight $r$-tree for $r \ge 2$ has $k \ge r + 1 \ge 3$ edges, Theorem 1.1 holds verbatim as stated for every $n \ge 1$.
- **Open conjectures and questions**: Conjecture 1 ($r \ge 5$ tight-tree Ramsey order, `TightTreeRamseyConjecture`), Conjecture 2 (Kalai's tight-tree Turán bound, `KalaiTightTreeConjecture`), and Question 3 ($R(T, n) = \Omega(k n^{r - 1})$, `TightTreeRamseyLinearEdgeQuestion`) are formalized as `Prop` definitions in `Defs.lean` (with the $r = 2$ case of Question 3 proved unconditionally in `exists_linear_edge_lower_bound_two`).

## Section-to-Module Mapping

| Source Section (`main.tex`) | Module | Key Declarations |
|:--- |:--- |:--- |
| Umbrella | `Papers/arxiv_2412_19461.lean` | Re-exports all modules of `Papers.arxiv_2412_19461` |
| Section 1 (Introduction: definitions, Chvátal $r = 2$ formula, Conjecture 1) & Section 5 Question 3 | `Papers/arxiv_2412_19461/Defs.lean` | `indepNumber`, `IsNontrivial`, `ContainsCopy`, `IsFreeOf`, `IsRamseyAt`, `ramseyNumber`, `exists_isRamseyAt`, `ramseyNumber_eq_of_isTightTree_two`, `TightTreeRamseyConjecture`, `KalaiTightTreeConjecture`, `TightTreeRamseyLinearEdgeQuestion`, `exists_linear_edge_lower_bound_two` |
| Section 2 (Upper bounds: Proposition 2.1 & Proposition 2.2) | `Papers/arxiv_2412_19461/UpperBound.lean` | `containsCopy_of_codegree_shadow_ge`, `card_edges_le_of_isFreeOf_isTightTree`, `singleTuranNumber_le_of_isTightTree`, `upperBoundFormula`, `ramseyNumber_le_upperBoundFormula_of_sub_one_le`, `ramseyNumber_le_upperBoundFormula_of_le_seven`, `ramseyNumber_le_upperBoundFormula_add_self`, `exists_ramseyNumber_upper_bound` |
| Section 3 (Cooper–Mubayi $3$-graph $H_3$, Figure 1, Propositions 3.1–3.3) | `Papers/arxiv_2412_19461/CooperMubayi.lean` | `cooperMubayiGraph`, `cooperMubayiCenter`, `cooperMubayiGridExampleEdge_mem_edges`, `exists_edge_subset_cooperMubayiGraph`, `indepNumber_cooperMubayiGraph_eq`, `cooperMubayiCenter_eq_of_card_inter_eq_two`, `isFreeOf_cooperMubayiGraph`, `one_fifth_mul_sq_le_ramseyNumber_three` |
| Section 4 (Digraphs $T_1, T_2, T_3$, Figures 2–4, $4$-graph $H_4$, Propositions 4.1–4.4) & Section 5 (second concluding remark) | `Papers/arxiv_2412_19461/FourUniform.lean` | `digraphT1`, `digraphT2`, `digraphT3`, `card_outNeighbors_digraphT_seven_center`, `pairwise_ne_of_digraphT_adj`, `fourUniformGraph`, `exists_edge_subset_fourUniformGraph`, `indepNumber_fourUniformGraph_lt`, `rankF21`, `rankF2m1m3`, `rankF2m3`, `rankF13`, `fourUniformCenter_eq_of_card_inter_eq_three`, `isFreeOf_fourUniformGraph`, `one_div_8000_mul_cube_le_ramseyNumber_four`, `symmetric_construction_counterexample` |
| Section 1 (Theorem 1.1) & Intended-Domain Witnesses | `Papers/arxiv_2412_19461/Main.lean` | `exists_tightTree_ramseyNumber_bounds`, `exists_tightTree_ramseyNumber_bounds_three`, `exists_tightTree_ramseyNumber_bounds_four`, `tightTree_ramseyNumber_explicit_bounds_three`, `tightTree_ramseyNumber_explicit_bounds_four`, `ramseyNumber_isTheta_pow`, `branchingTightTreeFourFin8`, `ramseyNumber_explicit_bounds_branchingTightTreeThreeFin6`, `ramseyNumber_explicit_bounds_branchingTightTreeFourFin8` |
