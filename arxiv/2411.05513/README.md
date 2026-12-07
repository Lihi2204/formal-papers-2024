# On the Wiener-like Root-Indices of Graphs (`arXiv:2411.05513`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source checked: `wiener-root-springer.tex` (*On the Wiener-like root-indices of graphs*, Simon Brezovnik, Matthias Dehmer, Niko Tratnik, Petra Žigert Pleteršek, `arXiv:2411.05513`).

### 1. Proposition 5 (lines 388–396): Edge-Hosoya polynomial of $W_n$ for $n \in \{3, 4\}$

- **Compiled source statement**: For the wheel $W_n$ with $n + 1$ vertices and $n \ge 3$, Proposition 5 states
  $$H_e(W_n, x) = \frac{n(n+5)}{2} x + n(n-1) x^2 + \frac{n(n-5)}{2} x^3.$$
- **Note**: For $n = 3$ and $n = 4$, the coefficient $\frac{n(n-5)}{2}$ of $x^3$ is negative ($-3$ and $-2$, respectively), whereas every coefficient of $H_e(W_n, x)$ is a nonnegative integer counting edge pairs at a given distance in $L(W_n)$. In $W_3 \cong K_4$, all three rim edges are pairwise adjacent, and in $W_4$, opposite rim edges lie at distance $2$ (not $3$) along the rim cycle in $L(W_4)$. The exact polynomials are:
  - $H_e(W_3, x) = 12x + 3x^2$ (vs. $12x + 6x^2 - 3x^3$ from the stated formula),
  - $H_e(W_4, x) = 18x + 10x^2$ (vs. $18x + 12x^2 - 2x^3$ from the stated formula).
  The stated cubic formula holds for all $n \ge 5$, while the formulas for $H(W_n, x)$, $Sc(W_n, x)$, and $Gut(W_n, x)$ in Proposition 5 hold for all $n \ge 3$. (Corollary 11 is unaffected, since it only uses the asymptotic behavior for large $n$.)
- **Formalized counterexamples and amended statements** (`Papers/arxiv_2411_05513/WheelPath.lean`):
  - Counterexamples on `SimpleGraph.wheelGraph 3` and `SimpleGraph.wheelGraph 4`:
    `Papers.arxiv_2411_05513.prop5_edgeHosoya_wheelGraph_three_counterexample` and
    `Papers.arxiv_2411_05513.prop5_edgeHosoya_wheelGraph_four_counterexample`.
  - Exact small-case formulas:
    `Papers.arxiv_2411_05513.edgeHosoyaPoly_wheelGraph_three` and
    `Papers.arxiv_2411_05513.edgeHosoyaPoly_wheelGraph_four`.
  - Repaired general formula for $n \ge 5$:
    `Papers.arxiv_2411_05513.edgeHosoyaPoly_wheelGraph`.

## Source & Attribution

- **Title**: *On the Wiener-like root-indices of graphs*
- **Author(s)**: Simon Brezovnik, Matthias Dehmer, Niko Tratnik, Petra Žigert Pleteršek
- **Copyright**: Copyright © 2024 Simon Brezovnik, Matthias Dehmer, Niko Tratnik, Petra Žigert Pleteršek (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.05513v1 (`arXiv:2411.05513v1`); arXiv math.CO
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This Lean 4 formalization proves all analytical results from Sections 2–4 of `arXiv:2411.05513` (12 numbered statements plus the worked Figure 1 phenanthrene chemical-graph example) and formalizes the definitions, existence of one-edge-addition representative sets, and basic structural inequalities of the Section 5 quality measures ($Dis$, $SS^1$, $Abr^1$, $SS^2$, $Abr^2$, $SA^1$, $SA^2$), strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Numerical tables**: Section 5's exhaustive empirical tables (Tables 1–6 over all connected graphs $N_5$–$N_8$ and trees $T_8$–$T_{16}$, up to 19,320 trees) are computational experiments and are not reproduced in Lean.
- **Proposition 5 (`H_e(W_n, x)`)**: The closed formula for $H_e(W_n, x)$ stated for $n \ge 3$ holds precisely for $n \ge 5$, while $H_e(W_3, x) = 12x + 3x^2$ and $H_e(W_4, x) = 18x + 10x^2$. Both counterexamples and the sharp $n \ge 5$ theorem are formalized; see `## Formalization Notes`.

## Canonical Carriers

All definitions and theorems are stated inside `namespace Papers.arxiv_2411_05513` on shared canonical graph and polynomial carriers:
- `SimpleGraph`, `SimpleGraph.dist`, `SimpleGraph.degree`, `SimpleGraph.lineGraph` (`Mathlib`)
- Complete graphs `(⊤ : SimpleGraph (Fin n))`, cycles `SimpleGraph.cycleGraph n`, paths `SimpleGraph.pathGraph n`, stars `SimpleGraph.starGraph (none : Option (Fin n))` (`Mathlib`)
- Wheel graphs `SimpleGraph.wheelGraph n` and `SimpleGraph.wienerIndex` (`PaperLib`)
- Real univariate polynomials `Polynomial ℝ` (`Mathlib`)

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2: Preliminaries ($H, H_e, Sc, Gut$, derivatives at $1$, $d_k, d_k^e, s_k, g_k$, $MH, MH_e, MS, MG$) | `Papers/arxiv_2411_05513/Defs.lean` | `hosoyaPoly`, `edgeHosoyaPoly`, `schultzPoly`, `gutmanPoly`, `hosoyaPoly_derivative_eval_one`, `edgeHosoyaPoly_derivative_eval_one`, `schultzPoly_derivative_eval_one`, `gutmanPoly_derivative_eval_one`, `maxHosoyaCoeff`, `maxEdgeHosoyaCoeff`, `maxSchultzCoeff`, `maxGutmanCoeff` |
| Section 3, Prop. 1 ($K_n$: $H, Sc, Gut$) | `Papers/arxiv_2411_05513/CompleteCycleStar.lean` | `hosoyaPoly_completeGraph`, `schultzPoly_completeGraph`, `gutmanPoly_completeGraph` |
| Section 3, Prop. 2 ($K_n$: $H_e$) | `Papers/arxiv_2411_05513/CompleteCycleStar.lean` | `diam_lineGraph_completeGraph`, `edgeHosoyaPoly_completeGraph` |
| Section 3, Prop. 3 ($C_n$: $H, H_e, Sc, Gut$) | `Papers/arxiv_2411_05513/CompleteCycleStar.lean` | `lineGraphCycleGraphIso`, `hosoyaPoly_cycleGraph_even`, `hosoyaPoly_cycleGraph_odd`, `edgeHosoyaPoly_cycleGraph_eq`, `schultzPoly_cycleGraph_eq`, `gutmanPoly_cycleGraph_eq` |
| Section 3, Prop. 4 ($S_n$: $H, Sc, Gut, H_e$) | `Papers/arxiv_2411_05513/CompleteCycleStar.lean` | `lineGraphStarGraphIso`, `hosoyaPoly_starGraph`, `schultzPoly_starGraph`, `gutmanPoly_starGraph`, `edgeHosoyaPoly_starGraph` |
| Section 3, Prop. 5 ($W_n$: $H, Sc, Gut, H_e$) | `Papers/arxiv_2411_05513/WheelPath.lean` | `hosoyaPoly_wheelGraph`, `schultzPoly_wheelGraph`, `gutmanPoly_wheelGraph`, `edgeHosoyaPoly_wheelGraph` ($n \ge 5$), `edgeHosoyaPoly_wheelGraph_three`, `edgeHosoyaPoly_wheelGraph_four`, `prop5_edgeHosoya_wheelGraph_three_counterexample`, `prop5_edgeHosoya_wheelGraph_four_counterexample` |
| Section 3, Prop. 6 ($P_n$: $H, Sc, Gut, H_e$) | `Papers/arxiv_2411_05513/WheelPath.lean` | `lineGraphPathGraphIso`, `hosoyaPoly_pathGraph`, `schultzPoly_pathGraph`, `gutmanPoly_pathGraph`, `edgeHosoyaPoly_pathGraph` |
| Section 4, Lemma 7 (`main_le`) | `Papers/arxiv_2411_05513/RootIndex.lean` | `existsUnique_pos_root_modifiedPoly`, `pos_root_mem_Ioc_and_eq_one_iff`, `lemma_main_le`, `rootIndex` |
| Section 4, Prop. 8 ($\delta = 1$ characterizations, $\delta(Sc^*) < 1$) | `Papers/arxiv_2411_05513/RootIndex.lean` | `wienerRootIndex_eq_one_iff`, `gutmanRootIndex_eq_one_iff`, `schultzRootIndex_lt_one`, `edgeWienerRootIndex_eq_one_iff` |
| Section 4, Theorem 9 (`th_do`, lower bounds) | `Papers/arxiv_2411_05513/RootIndex.lean` | `inv_add_one_lt_rootIndex`, `theorem_th_do` |
| Section 4, Figure 1 phenanthrene example | `Papers/arxiv_2411_05513/PhenanthreneAndMetrics.lean` | `phenanthreneGraph`, `hosoyaPoly_phenanthreneGraph`, `edgeHosoyaPoly_phenanthreneGraph`, `schultzPoly_phenanthreneGraph`, `gutmanPoly_phenanthreneGraph`, `phenanthreneGraph_lower_bounds`, `*_phenanthreneGraph_mem_Ioo` |
| Section 4, Lemma 10 (`pomozna`, convergence criterion) | `Papers/arxiv_2411_05513/RootIndex.lean` | `lemma_pomozna`, `tendsto_rootIndex_zero_of_eventually_coeff_eq_poly` |
| Section 4, Corollary 11 (20 limits to $0$) | `Papers/arxiv_2411_05513/AsymptoticsAndExact.lean` | `tendsto_*RootIndex_{complete,cycle,star,wheel,path}Graph` |
| Section 4, Prop. 12 (exact root-indices of $K_n$) | `Papers/arxiv_2411_05513/AsymptoticsAndExact.lean` | `wienerRootIndex_completeGraph`, `schultzRootIndex_completeGraph`, `gutmanRootIndex_completeGraph`, `prop_rootIndex_completeGraph` |
| Section 5: Quality measures ($Dis, SS^i, Abr^i, SA^i$) | `Papers/arxiv_2411_05513/PhenanthreneAndMetrics.lean` | `degenerateGraphs`, `discrimination`, `IsOneEdgeAdditionSet`, `exists_isOneEdgeAdditionSet`, `structureSensitivity1`, `abruptness1`, `structureSensitivity2`, `abruptness2`, `familySS1`, `familyAbr1`, `familySS2`, `familyAbr2`, `saQuotient1`, `saQuotient2` |
