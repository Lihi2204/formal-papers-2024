# Impossibility Results for Equating the Youden Index with Average Scoring Rules and Tjur $R^2$-Like Metrics

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Linard Hoessly, *"Impossibility results for equating the Youden Index with average scoring rules and Tjur $R^2$-like metrics"* (`arXiv:2411.05391v4`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

In `arxiv_v14_Impossibility_Tjur_Youden.tex` (`arXiv:2411.05391v4`), there is one formula discrepancy in Section 2:

1. **Outcome-argument transposition on the $f_c(X) = 0$ cells in `\label{gen_score_applied}` and `\label{gen_Tjur_applied}` (Section 2, lines 270–277)**:
   - **Printed statement**: Under the contingency table defined on lines 230–236 ($a$ observations with $(f_c(X)=1, Y=1)$, $b$ with $(f_c(X)=1, Y=0)$, $c$ with $(f_c(X)=0, Y=1)$, and $d$ with $(f_c(X)=0, Y=0)$) and logistic regression predictions $g_p(x_i) = a/(a+b)$ when $f_c(x_i) = 1$ and $c/(c+d)$ when $f_c(x_i) = 0$ (lines 245–248), lines 272 and 276 expand $Av_S((g_p(x_i), y_i)_{i \in [n]})$ and $Ev_S((g_p(x_i), y_i)_{i \in [n]})$ as
     $$\frac{1}{a+b+c+d}\left(a \cdot S\!\left(\frac{a}{a+b}, 1\right) + c \cdot S\!\left(\frac{c}{c+d}, 0\right) + b \cdot S\!\left(\frac{a}{a+b}, 0\right) + d \cdot S\!\left(\frac{c}{c+d}, 1\right)\right)$$
     and
     $$\frac{1}{a+c}\left(a \cdot S\!\left(\frac{a}{a+b}, 1\right) + c \cdot S\!\left(\frac{c}{c+d}, 0\right)\right) - \frac{1}{b+d}\left(b \cdot S\!\left(\frac{a}{a+b}, 0\right) + d \cdot S\!\left(\frac{c}{c+d}, 1\right)\right),$$
     which evaluate $S(c/(c+d), \cdot)$ at outcome $0$ on the $c$ observations (where $Y = 1$) and at outcome $1$ on the $d$ observations (where $Y = 0$).
   - **Counterexample**: On any sample with contingency counts $(a, b, c, d) = (1, 1, 2, 1) \in \mathcal{A}$ (realized in `Papers.arxiv_2411_05391.exists_sample_of_contingencyCounts`) and the binary Brier scoring rule $S(p, y) = (1 - p_y)^2$ (`brierScoringRule`), $S((1/3, 2/3), 1) = 1/9 \neq 4/9 = S((1/3, 2/3), 0)$, so the sample averages `avgScoringRule` and `evalScoringRule` differ from the printed expressions `sourceTableAvgScoringRule` and `sourceTableEvalScoringRule` (`exists_counterexample_sourceTableAvgScoringRule_ne` and `exists_counterexample_sourceTableEvalScoringRule_ne` in `Papers/arxiv_2411_05391/ContingencyLogistic.lean`).
   - **Resolution**: Evaluating $S(c/(c+d), 1)$ on the $c$ observations ($Y = 1$) and $S(c/(c+d), 0)$ on the $d$ observations ($Y = 0$) restores exact identity with $Av_S$ and $Ev_S$ (`tableAvgScoringRule` and `tableEvalScoringRule`, proved in `avgScoringRule_logisticPredSimplex_eq_tableAvgScoringRule` and `evalScoringRule_logisticPredSimplex_eq_tableEvalScoringRule`). Both the sample-faithful formulas and the verbatim printed formulas satisfy Theorems 3.1 and 3.2 (`Papers/arxiv_2411_05391/Impossibility.lean`).

## Source & Attribution

- **Title**: *Impossibility results for equating the Youden Index with average scoring rules and Tjur $R^2$-like metrics*
- **Author(s)**: Linard Hoessly
- **Copyright**: Copyright © 2024 Linard Hoessly (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.05391 (`arXiv:2411.05391v4`); arXiv stat.OT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, remarks, reductions, and impossibility theorems in `arxiv_v14_Impossibility_Tjur_Youden.tex` (`arXiv:2411.05391v4`, Sections 1–3) under standard Lean axioms:

1. **Binary scoring rules, Tjur's $R^2$, and the standard $1$-simplex** (`Papers.arxiv_2411_05391.ScoringMetrics`):
   - Realizes the standard $1$-simplex $\Delta_1 = \{(p_0, p_1) \in \mathbb{R}_{\ge 0}^2 \mid p_0 + p_1 = 1\}$ via `Convexity.StdSimplex ℝ (Fin 2)` and establishes homeomorphisms with both coordinate pairs (`simplexHomeomorphCoords`) and `unitInterval` (`simplexHomeomorphUnitIcc`), as well as infinite-dimensionality of $C([0, 1], \mathbb{R})$ (`not_finiteDimensional_continuousMap_unitInterval`, Remark 2.1).
   - Defines real-valued binary scoring rules $S : \Delta_1 \times \{0, 1\} \to \mathbb{R}$, continuity (`IsContinuousScoringRule`), representation via pairs in $C([0, 1], \mathbb{R})$ (`scoringRuleOfContinuousMaps`, `exists_continuousMaps_of_isContinuousScoringRule`), Tjur's $R^2$ (`tjurRSquared`), sample average scoring rules $Av_S$ (`avgScoringRule`), and generalized Tjur-type evaluations $Ev_S$ (`evalScoringRule`), verifying $Ev_S = R^2_{\mathrm{Tjur}}$ when $S(p, 0) = S(p, 1) = p_1$ (`evalScoringRule_eq_tjurRSquared_of_eq`, `evalScoringRule_tjurIdentityScoringRule`).
2. **Contingency tables, Youden's index, and logistic regression MLE** (`Papers.arxiv_2411_05391.ContingencyLogistic`):
   - Defines the excluded boundary set $\mathcal{C} = \{(a, b, c, d) \in \mathbb{N}^4 \mid a + c = 0 \lor b + d = 0\}$ (`excludedTables`) and admissible contingency tables $\mathcal{A} = \mathbb{N}^4 \setminus \mathcal{C}$ (`admissibleTables`, Remark 2.2), sample contingency counts (`countTP`, `countFP`, `countFN`, `countTN`), and finite-sample realizability (`exists_sample_of_contingencyCounts`).
   - Defines Youden's index $J = \mathrm{TPR} + \mathrm{TNR} - 1 = a/(a+c) + d/(b+d) - 1$ (`youdenIndex`), proves its determinant identity (`youdenIndex_eq_det_div`), and connects it to `ProbabilityTheory.youdenJ` on the empirical confusion measure (`youdenJ_empiricalConfusionMeasure`).
   - Formalizes the logistic regression maximum-likelihood prediction probabilities $g_p$ (`logisticPredProb`, `logisticPredSimplex`) via unique global minimization of the cell Bernoulli negative log-likelihood `ProbabilityTheory.bernoulliNLL` (`isMinOn_bernoulliNLL_cell_iff`, `bernoulliNLL_cell_unique_min`), establishes the contingency-table expansions (`tableAvgScoringRule`, `tableEvalScoringRule`) and their relation to the verbatim printed expressions (`sourceTableAvgScoringRule`, `sourceTableEvalScoringRule`), and proves the factorization of $R^2_{\mathrm{Tjur}}$ at $g_p$ (`tjurRSquared_logisticPredProb_eq`).
3. **Impossibility theorems** (`Papers.arxiv_2411_05391.Impossibility`):
   - **Theorem 3.1**: Proves that no real-valued binary scoring rule $S$ has average equal to Youden's index for all $(a, b, c, d) \in \mathcal{A}$, both for the sample-faithful expansion (`no_scoringRule_avg_eq_youdenIndex`, `no_scoringRule_sampleAvg_eq_youdenIndex`, with an explicit three-table obstruction `exists_three_admissibleTables_avg_obstruction`) and for the verbatim printed expression (`no_scoringRule_sourceTableAvg_eq_youdenIndex`).
   - **Theorem 3.2**: Proves density of interior rational probability ratios $\{c/(c+d) \mid c, d \ge 1\}$ in $[0, 1]$ and $\Delta_1$ (`denseRange_unitIntervalRatio_succ`, `denseRange_ratioSimplex_succ`), extends $S(\cdot, 0) = S(\cdot, 1)$ by continuity (`eq_of_eq_ratioSimplex_of_isContinuousScoringRule`), and proves that no continuous real-valued binary scoring rule $S$ has generalized Tjur evaluation equal to Youden's index for all $(a, b, c, d) \in \mathcal{A}$ (`no_continuousScoringRule_eval_eq_youdenIndex`, `no_continuousScoringRule_sampleEval_eq_youdenIndex`, `no_continuousScoringRule_sourceTableEval_eq_youdenIndex`, and without continuity `no_scoringRule_eval_eq_youdenIndex`).

## Module Map

| Module | Source Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2411_05391.ScoringMetrics` | Section 1, Remark 2.1 | `simplexSet2`, `simplexHomeomorphUnitIcc`, `not_finiteDimensional_continuousMap_unitInterval`, `IsContinuousScoringRule`, `tjurRSquared`, `avgScoringRule`, `evalScoringRule`, `evalScoringRule_eq_tjurRSquared_of_eq` |
| `Papers.arxiv_2411_05391.ContingencyLogistic` | Section 2, Remark 2.2 | `admissibleTables`, `exists_sample_of_contingencyCounts`, `youdenIndex`, `youdenJ_empiricalConfusionMeasure`, `logisticPredProb`, `bernoulliNLL_cell_unique_min`, `tableAvgScoringRule`, `tableEvalScoringRule`, `tjurRSquared_logisticPredProb_eq` |
| `Papers.arxiv_2411_05391.Impossibility` | Section 3 (Theorems 3.1 & 3.2) | `no_scoringRule_avg_eq_youdenIndex`, `no_scoringRule_sampleAvg_eq_youdenIndex`, `no_scoringRule_sourceTableAvg_eq_youdenIndex`, `denseRange_ratioSimplex_succ`, `eq_of_eq_ratioSimplex_of_isContinuousScoringRule`, `no_continuousScoringRule_eval_eq_youdenIndex`, `no_continuousScoringRule_sampleEval_eq_youdenIndex`, `no_continuousScoringRule_sourceTableEval_eq_youdenIndex` |
| `Papers.arxiv_2411_05391` | Umbrella | Re-exports all modules above |
