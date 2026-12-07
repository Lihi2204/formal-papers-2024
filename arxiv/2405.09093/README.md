# Line graphs and Nordhaus-Gaddum-type bounds for self-loop graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the paper *"Line graphs and Nordhaus-Gaddum-type bounds for self-loop graphs"* by Saieed Akbari, Irena M. Jovanović, and Johnny Lim (`arXiv:2405.09093v1`, submitted 2024-05-15).

## Formalization Notes

Formalization notes for Saieed Akbari, Irena M. Jovanović, and Johnny Lim, *"Line graphs and Nordhaus-Gaddum-type bounds for self-loop graphs"*, `arXiv:2405.09093v1` (`main5.5_accepted_ver_May2024.tex`, submitted 2024-05-15).

Two statement discrepancies in `arXiv:2405.09093v1` were identified during formalization, accompanied by machine-checked counterexamples and sharp amended statements in `namespace Papers.arxiv_2405_09093`.

---

### 1. Corollary 2.5 (`arXiv:2405.09093v1`, Section 2, lines 470–478)

- **Source location**: `main5.5_accepted_ver_May2024.tex`, Section 2, unlabelled `corollary` on lines 470–478:
  > *Let $G$ be a graph of order $n$ $(n \ge 2)$. Suppose $\emptyset \ne S \subseteq V(G)$. Then $\mathcal{E}(L(G)) < \mathcal{E}(L(G_S))$.*
- **Note**: The statement omits the hypothesis that $G$ has at least one edge ($m = |E(G)| \ge 1$, i.e. $G \ne \bot$). The proof on lines 476–478 applies Theorem 2.2 to the independent set of $\sigma = |S|$ loop vertices inside the line graph $L(G_S)$. Because $L(G_S)$ has $m + \sigma$ vertices, Theorem 2.2's strict proper-subset hypothesis $1 \le \sigma \le |V(L(G_S))| - 1$ requires $\sigma \le m + \sigma - 1$, i.e. $m \ge 1$. When $G = \overline{K_n}$ ($m = 0$, $n \ge 2$) and $\emptyset \ne S \subseteq V(G)$ (even when $|S| \ge 2$ so $|V(L(G_S))| = \sigma \ge 2$), $L(G)$ is the empty graph on $0$ vertices with $\mathcal{E}(L(G)) = 0$, while $L(G_S)$ consists of $\sigma$ pairwise non-adjacent looped vertices ($A(L(G_S)) = I_\sigma$, all $\sigma$ vertices looped, $\lambda_i(L(G_S)) = 1 = \frac{\sigma}{\sigma}$), giving $\mathcal{E}(L(G_S)) = \sum_{i=1}^\sigma |1 - 1| = 0$.
- **Lean counterexample**: `Papers.arxiv_2405_09093.counterexample_cor2_5_edgeless` in `Papers/arxiv_2405_09093/LineGraph.lean` instantiates $G = \bot$ on `Fin 3` ($n = 3 \ge 2$) and $S = \{0, 1\}$ ($\sigma = 2$, nonempty, with $|V(L(G_S))| = 2 \ge 2$) and proves $\mathcal{E}(L(G)) = 0$, $\mathcal{E}(L(G_S)) = 0$, and $\neg (\mathcal{E}(L(G)) < \mathcal{E}(L(G_S)))$.
- **Formalized statement**: Adding $G \ne \bot$ (equivalently $G.\mathrm{edgeFinset}.\mathrm{Nonempty}$) restores the strict inequality (`Papers.arxiv_2405_09093.energy_lineGraph_lt_energy_selfLoopLineGraph` and `Papers.arxiv_2405_09093.energy_lineGraph_lt_energy_selfLoopLineGraph_of_edgeFinset_nonempty`), and `Papers.arxiv_2405_09093.energy_lineGraph_lt_energy_selfLoopLineGraph_iff` proves that for nonempty $S \subseteq V(G)$, $\mathcal{E}(L(G)) < \mathcal{E}(L(G_S))$ holds if and only if $G \ne \bot$.

---

### 2. Theorem 4.8 (`arXiv:2405.09093v1`, Section 4, lines 948–951)

- **Source location**: `main5.5_accepted_ver_May2024.tex`, Section 4, Theorem 4.8, lines 948–951, citing Theorem 3.2 of B. Zhou, *"On the spectral radius of nonnegative matrices"*, Australas. J. Combin. **22** (2000), 301–306:
  > *Let $A = (a_{ij})$ be an $n \times n$ non-negative symmetric matrix with positive row sums $r_1, r_2, \ldots, r_n$. Then, $\lambda_1(A) \ge \sqrt{\sum_{i=1}^n r_i^2 / n}$ with equality if and only if $A$ is regular or semiregular.*
- **Note**: Theorem 3.2 of Zhou (2000) assumes that $A$ is an **irreducible** nonnegative symmetric matrix. Without irreducibility:
  1. Both the lower bound $\lambda_1(A) \ge \sqrt{\sum_{i=1}^n r_i^2 / n}$ and the sufficiency direction (if $A$ is regular or semiregular, then equality holds) remain valid for all $n \times n$ nonnegative symmetric matrices — in particular, the downstream application in Theorem 4.9 is completely unaffected.
  2. However, the necessity direction (`"only if"`) fails for reducible nonnegative symmetric matrices with strictly positive row sums: a disconnected graph or block-diagonal nonnegative symmetric matrix can have a non-regular, non-semiregular component whose spectral radius matches the global quadratic-mean row sum while a second component brings the average of $r_i^2$ to $\lambda_1(A)^2$.
- **Lean counterexample**: `Papers.arxiv_2405_09093.counterexample_thm4_8_reducible` in `Papers/arxiv_2405_09093/SpectralRadiusBounds.lean` constructs the $7 \times 7$ `{0, 1}` adjacency matrix $A = A(G_S)$ of the self-loop graph $(K_{1, 4} \sqcup K_2)_{\{5, 6\}}$ on `Fin 7`. Every entry of $A$ is nonnegative, $A$ is symmetric, and its row sums are $(4, 1, 1, 1, 1, 2, 2) > 0$, with $\sum_{i=1}^7 r_i^2 / 7 = (16 + 4 + 8) / 7 = 4$ and $\lambda_1(A) = \max(\lambda_1(K_{1, 4}), \lambda_1(\widehat{K_2})) = \max(2, 2) = 2 = \sqrt{4}$. Yet $A$ is neither regular (row sums $4 \ne 1$) nor semiregular ($\mathrm{tr}(A) = 2 \ne 0$, whereas every semiregular matrix has zero diagonal and hence trace $0$).
- **Amended statements**: `Papers/arxiv_2405_09093/SpectralRadiusBounds.lean` proves:
  - the unconditional lower bound `Papers.arxiv_2405_09093.sqrt_sum_rowSum_sq_div_le_realSpectralRadius` (and `sqrt_sum_rowSum_sq_div_le_maxEigenvalue`) for all nonnegative symmetric matrices,
  - the unconditional sufficiency `Papers.arxiv_2405_09093.realSpectralRadius_eq_sqrt_sum_rowSum_sq_div_of_regular_or_semiregular`, and
  - the exact irreducible equivalence `Papers.arxiv_2405_09093.IsIrreducible.realSpectralRadius_eq_sqrt_sum_rowSum_sq_div_iff` under `A.IsIrreducible`.

## Source & Attribution

- **Title**: *Line graphs and Nordhaus-Gaddum-type bounds for self-loop graphs*
- **Author(s)**: Saieed Akbari, Irena M. Jovanović, Johnny Lim
- **Copyright**: Copyright © 2024 Saieed Akbari, Irena M. Jovanović, Johnny Lim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.09093 (`arXiv:2405.09093`, version `arXiv:2405.09093v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All five sections of `arXiv:2405.09093v1` (`main5.5_accepted_ver_May2024.tex`) — including all numbered definitions, lemmas, theorems, corollaries, formalizable remarks, and cited spectral-graph/matrix prerequisites (Courant–Weyl inequalities, Cauchy interlacing, Day–So singular-value inequalities and orthogonal positive-semidefinite equality rigidity, Stanley's spectral-radius bound, Smith's single-positive-eigenvalue characterization, Zhou's row-sum bound, Nikiforov's degree-deviation complement eigenvalue bound, and equitable-partition quotient spectrum containment) — are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero external megatheorem axioms, and zero `sorry`s.

All paper-specific declarations reside in `namespace Papers.arxiv_2405_09093` on canonical `SimpleGraph V`, `LoopedGraph V` (`G.withLoops S`), `Matrix`, and `Polynomial` carriers. Two boundary hypotheses omitted in `arXiv:2405.09093v1` (`G ≠ ⊥` in Corollary 2.5 and matrix irreducibility in the `"only if"` direction of Zhou's equality characterization in Theorem 4.8) are documented with machine-checked counterexamples and sharp amended theorems in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper section (`arXiv:2405.09093v1`) | Lean module | Contents |
|:--- |:--- |:--- |
| Umbrella | `Papers/arxiv_2405_09093.lean` | Public re-export of all six modules |
| Section 1, Def. 2.4, Def. 4.3, Thm. 4.12 | `Papers/arxiv_2405_09093/Defs.lean` | Induced looped subgraphs (`loopedInduce`), self-loop spectral radius (`loopedSpectralRadius`, `selfLoopSpectralRadius`), self-loop complement (`loopedCompl`, `selfLoopCompl`), self-loop line graph (`loopedLineGraph`, `selfLoopLineGraph`), incidence & signless Laplacian matrices (`selfLoopIncMatrix`, `selfLoopSignlessLapMatrix`), self-loop degree & first Zagreb index (`selfLoopDegree`, `selfLoopFirstZagrebIndex`), degree deviation (`degreeDeviation`), regular & semiregular matrices, Theorem 1.1 (`weyl_eigenvalues₀_add_le`, `weyl_le_eigenvalues₀_add`), Theorem 1.2 (`interlacing_induce_simpleGraph`, `interlacing_induce_loopedGraph`), Lemma 1.3 (`sum_adjEigenvalues_withLoops`, `sum_sq_adjEigenvalues_withLoops`), and Theorem 4.12 (exact spectrum of $(K_n)_S$) |
| Section 2 | `Papers/arxiv_2405_09093/LineGraph.lean` | Theorem 2.1 (`traceNorm_add_traceNorm_le_fromBlocks`, `sum_singularValues_add_le_fromBlocks`), Theorem 2.2 (`energy_induce_compl_lt_selfLoopEnergy_of_isIndepSet`), Theorem 2.3 (`energy_induce_compl_lt_selfLoopEnergy_of_isClique`), Corollary 2.5 (`energy_lineGraph_lt_energy_selfLoopLineGraph`, `energy_lineGraph_lt_energy_selfLoopLineGraph_iff`, `counterexample_cor2_5_edgeless`), incidence identities (`selfLoopIncMatrix_mul_transpose`, `transpose_selfLoopIncMatrix_mul_self`), Theorem 2.6 (`neg_two_le_adjEigenvalues_selfLoopLineGraph`), Lemma 2.7 (`det_fromBlocks_eq_mul_schur`), and Theorem 2.8 (`mul_charpoly_selfLoopLineGraph_univ`, `eval_charpoly_selfLoopLineGraph_univ`) |
| Section 3 | `Papers/arxiv_2405_09093/EigenvalueEnergyBounds.lean` | Theorem 3.1 (`adjEigenvalues_withLoops_bounds`, attainment at $\sigma = 0, n$), Remark 3.2 (`selfLoopSpectralRadius_le_maxDegree_add_one`), Corollary 3.3 (`adjSpectralRadius_le_stanley`, `selfLoopSpectralRadius_le_stanley_add_one`), Theorem 3.4 (`Connected.avgDegree_add_loopDensity_le_selfLoopSpectralRadius`, `selfLoopSpectralRadius_eq_of_bidegreed`), Theorem 3.5 (`two_mul_selfLoopSpectralRadius_sub_le_selfLoopEnergy`, `selfLoopEnergy_top_eq_two_mul_selfLoopSpectralRadius_sub`), Corollary 3.6 (`Connected.four_mul_card_edgeFinset_div_le_selfLoopEnergy`), Theorem 3.7 (`avgDegree_eq_adjSpectralRadius_iff_isRegular`, `Connected.adjSpectralRadius_eq_maxDegree_iff_isRegular`), Theorem 3.8 (`card_pos_adjEigenvalues_eq_one_iff_induce_support`), Corollary 3.9 (`energy_le_selfLoopEnergy_of_isRegular_isCompleteMultipartite`), Theorem 3.10 (`two_mul_selfLoopSpectralRadius_le_selfLoopEnergy_of_not_isClique`), and Corollary 3.11 (`energy_le_selfLoopEnergy_of_isCompleteMultipartite_of_not_isClique`) |
| Section 4 (items 4.1–4.11) | `Papers/arxiv_2405_09093/SpectralRadiusBounds.lean` | Theorem 4.1 (`selfLoopSpectralRadius_le_loopDensity_add_sqrt`), Corollary 4.2 (`adjSpectralRadius_le_nosal`), Theorem 4.4 (`Connected.nordhaus_gaddum_selfLoopSpectralRadius_bounds`, `nordhaus_gaddum_selfLoopSpectralRadius_bounds`), Remark 4.5 (`nordhaus_gaddum_adjSpectralRadius_nosal`), Theorem 4.6 (`selfLoopSpectralRadius_add_compl_le_card_add_one_add_degSpread`), Remark 4.7 (`card_add_one_add_degSpread_lt_sqrt_two`), Theorem 4.8 (`sqrt_sum_rowSum_sq_div_le_realSpectralRadius`, `IsIrreducible.realSpectralRadius_eq_sqrt_sum_rowSum_sq_div_iff`, `counterexample_thm4_8_reducible`), Theorem 4.9 (`Connected.sqrt_firstZagreb_add_minDegree_le_selfLoopSpectralRadius`, attainment on $\widehat{K_n}$ and $(k, k + 1)$-semiregular bipartite graphs), Remark 4.10 (`sqrt_firstZagreb_div_le_adjSpectralRadius`, `shetty_bhat_bound_le_zagreb_minDegree_bound`), and Remark 4.11 (`selfLoopSpectralRadius_bot_univ_eq_zagreb_bound`) |
| Section 4 (items 4.13–4.15) | `Papers/arxiv_2405_09093/ComplementEigenvalues.lean` | Theorem 4.13 (`adjEigenvalues_withLoops_add_compl_le`), Theorem 4.14 (`neg_one_sub_two_mul_sqrt_two_mul_degreeDeviation_le_add`), and Corollary 4.15 (`neg_one_sub_two_mul_sqrt_two_mul_degreeDeviation_le_withLoops_add_compl`, `nordhausGaddum_adjEigenvalues_withLoops_bounds`) |
| Section 5 | `Papers/arxiv_2405_09093/NordhausGaddumEnergy.lean` | Theorem 5.1 (`sum_singularValues_le_add_of_add_eq`, `sum_singularValues_eq_add_iff_exists_orthogonal_posSemidef_of_add_eq`), Theorem 5.2 (`equitableQuotientMatrix_eq_of_isEquitablePartition`, `roots_charpoly_quotient_le_of_isEquitablePartition`), Theorem 5.3 (`ngEnergyLowerBound`, `ngEnergyUpperBound`, `nordhaus_gaddum_selfLoopEnergy_bounds`, `nordhaus_gaddum_selfLoopEnergy_bounds_of_card_edgeFinset_pos`), Remark 5.4 (`ngEnergyLowerBound_eq_of_half_lt`), Remark 5.5 (`ngEnergyLowerBound_eq_of_le_half`, `exists_pos_and_neg_ngSignTerm_le_half`), and cross-section concrete witnesses on `SimpleGraph.pathGraph 4` |

## Verification

Build and audit the umbrella target from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2405_09093
lake exe axioms --module Papers.arxiv_2405_09093
```
