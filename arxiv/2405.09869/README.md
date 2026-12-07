# Optimality Conditions at Infinity for Nonsmooth Minimax Programming (`arXiv:2405.09869`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Nguyen Van Tuyen, Kwan Deok Bae, and Do Sang Kim, *"Optimality conditions at infinity for nonsmooth minimax programming"* (`arXiv:2405.09869`, `math.OC`, submitted 2024-05-16; compiled source `main.tex`).

## Source & Attribution

- **Title**: *Optimality conditions at infinity for nonsmooth minimax programming*
- **Author(s)**: Nguyen Van Tuyen, Kwan Deok Bae, Do Sang Kim
- **Copyright**: Copyright © 2024 Nguyen Van Tuyen, Kwan Deok Bae, Do Sang Kim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.09869 (`arXiv:2405.09869v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

- **Axioms**: Every declaration across all modules in `Papers.arxiv_2405_09869` is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Cited external results (`[Mordukhovich2006, Corollary 4.36]`, `[Mordukhovich2018, Corollary 6.6]`, `[Kim-Tung-Son-23]`, `[Ekeland-74]`) are proved directly under standard Lean axioms or reused from `PaperLib.Optimization.VariationalAnalysis` and `PaperLib.Optimization.Multiobjective`.
- **Statement Discrepancy (repaired)**: Definition 2.1 (`main.tex:154`) prints a fixed-base-point singular subdifferential formula whose claimed epigraphical characterization (`main.tex:167-169`) fails for $f(t) = -\sqrt{|t|}$ at $0$. This counterexample is formalized in `Papers.arxiv_2405_09869.erratum_fixedPointSingularSubdiff_ne_epigraphNormal` (`Defs.lean`), and all downstream theorems use the repaired Mordukhovich singular subdifferential `VariationalAnalysis.innerHorizonSubdiff`. See [Formalization Notes](#formalization-notes) for details.
- **Carriers**: Euclidean domain $\mathbb{R}^n$ is formalized via finite-dimensional real inner product spaces (`[NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]`) and `EuclideanSpace ℝ (Fin n)`, connected to canonical `VariationalAnalysis` and `Multiobjective` carriers in `PaperLib`.
- **Non-vacuity**: `Papers.arxiv_2405_09869.example_minimax_infinity` formalizes the worked 1D example (Example 3.1, `main.tex:464-472`), and `Papers.arxiv_2405_09869.jointNonvacuityWitness_vop` constructs concrete joint witnesses on `EuclideanSpace ℝ (Fin 2)` for `necessaryVOP`, `kktNecessaryAtInfinity`, `sufficientVOP_weakPareto`, `sufficientVOP_pareto`, and `minimaxSufficientAtInfinity` (covering both bounded and unbounded feasible sets).

## Module Map

- `Papers/arxiv_2405_09869.lean` — Root export importing all modules below.
- `Papers/arxiv_2405_09869/Defs.lean` — Section 2.1 Painlevé–Kuratowski outer limits, Fréchet and limiting normal cones, epigraphical subdifferential characterizations, Definition 2.1 singular subdifferential counterexample witness, Fermat rule (Lemma 2.1), maximum rule (Lemma 2.2), and Ekeland variational principle (Lemma 2.3).
- `Papers/arxiv_2405_09869/ProblemDefs.lean` — Section 2.2 coordinate-projected normal cone at infinity, Section 3 feasible/inequality set and `(CQ)` definitions, and Section 4 Pareto value and solution definitions bridged to `Multiobjective`.
- `Papers/arxiv_2405_09869/InfinityCalculusPaper.lean` — Section 2.2 projected normal cone intersection rule (Proposition 2.1), limiting representations (Proposition 2.2 and Remark), and sum rules at infinity (Proposition 2.4 and Remark).
- `Papers/arxiv_2405_09869/LipschitzAtInfinity.lean` — Characterization of Lipschitz continuity at infinity via vanishing singular subdifferential at infinity and nonemptiness/compactness of `∂f(∞)` (Proposition 2.3).
- `Papers/arxiv_2405_09869/InfinityOptimality.lean` — Fermat rule at infinity (Theorem 2.1), abstract sufficient condition at infinity (Theorem 2.2), and maximum subdifferential rule at infinity (Theorem 2.3).
- `Papers/arxiv_2405_09869/LocalInequalityNormalCone.lean` — Local normal cone inclusion for finitely many inequality constraints (`[Mordukhovich2006, Corollary 4.36]`) and local KKT necessary condition for weak Pareto minimizers (`[Mordukhovich2018, Corollary 6.6]`).
- `Papers/arxiv_2405_09869/MinimaxOptimality.lean` — Section 3 asymptotic local CQ, normal cone inclusions at infinity, KKT necessary condition at infinity (Theorem 3.1), worked 1D example (Example 3.1), and sufficient optimality condition at infinity (Theorem 3.2).
- `Papers/arxiv_2405_09869/VectorOptimization.lean` — Section 4 KKT necessary condition for weak Pareto values at infinity (Theorem 4.1), sufficient conditions for weak Pareto (Theorem 4.2) and Pareto (Theorem 4.3) solution sets, and joint non-vacuity witnesses on `EuclideanSpace ℝ (Fin 2)`.

## Source-to-Lean Correspondence

| Compiled Source Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2405_09869.*`) |
| :--- | :--- |
| Painlevé–Kuratowski outer limit (`116–119`) | `painleveKuratowskiLimsup` |
| Fréchet & limiting normal cones (`121–139`) | `paperFrechetNormalCone`, `paperLimitingNormalCone`, `paperFrechetNormalCone_subset_paperLimitingNormalCone` |
| Subdifferentials & Definition 2.1 (`143–177`) | `frechetSubdiff_eq_epigraphNormal`, `limitingSubdiff_eq_epigraphNormal`, `fixedPointSingularSubdiff`, `erratum_fixedPointSingularSubdiff_ne_epigraphNormal`, `horizonSubdiff_eq_epigraphNormal`, `indicator_subdiff_eq_normalCone` |
| Lemma 2.1 — Fermat rule (`182–184`) | `lemma22_fermatRule` |
| Lemma 2.2 — Maximum rule (`186–192`) | `lemma23_maxSubdiff`, `lemma23_maxSubdiff_of_neZero` |
| Lemma 2.3 — Ekeland principle (`194–205`) | `lemma26_ekeland` |
| Projected normal cone at infinity (`209–217`) | `coordProj`, `normalConeAtInfinityProj`, `normalConeAtInfinityProj_univ_eq`, `zero_mem_normalConeAtInfinityProj_of_not_isBounded_image` |
| Proposition 2.1 — Normal cone intersection at infinity (`220–229`) | `normalConeAtInfinityProj_inter_subset` |
| Proposition 2.2 & Remark — Limiting & singular subdiff. at infinity (`233–257`) | `prop42_limitingSubdiff`, `prop42_horizonSubdiff`, `prop42_horizonSubdiff_limsup_subset`, `remark_charIndicator_infinity` |
| Proposition 2.3 — Lipschitz at infinity (`260–269`) | `prop52_lipschitzAtInfinity_iff`, `prop52_nonempty_compact` |
| Proposition 2.4 & Remark — Sum rules & qualification at infinity (`272–287`) | `prop54_sum_rule`, `remark_sum_qualification` |
| Theorem 2.1 — Fermat rule at infinity (`295–337`) | `thm56_fermatRuleAtInfinity` |
| Theorem 2.2 — Abstract sufficient condition (`340–354`) | `abstractSufficientCondition` |
| Theorem 2.3 — Maximum rule at infinity (`357–370`) | `maxRuleAtInfinity` |
| Section 3 — Minimax feasible set & `(CQ)` (`377–392`) | `coFamily`, `posFamily`, `ineqSet`, `feasibleSet`, `SatisfiesCQAtInfinity` |
| Section 3 — Normal cone inclusions at infinity (`414–456`) | `normalConeAtInfinity_ineqSet_subset`, `normalConeAtInfinity_feasibleSet_subset` |
| Theorem 3.1 — KKT necessary condition at infinity (`395–462`) | `kktNecessaryAtInfinity` |
| Example 3.1 — Worked 1D minimax example (`464–472`) | `example_minimax_infinity` |
| Theorem 3.2 — Minimax sufficient condition (`474–480`) | `minimaxSufficientAtInfinity` |
| Section 4 — Pareto values, solutions & Remark (`488–513`) | `nonnegOrthant`, `weakParetoVal`, `paretoVal`, `weakParetoSol`, `paretoSol`, `paretoVal_subset_weakParetoVal`, `paretoSol_subset_weakParetoSol` |
| Theorem 4.1 — KKT necessary for weak Pareto values (`518–553`) | `necessaryVOP` |
| Theorem 4.2 — Weak Pareto sufficient condition (`556–606`) | `sufficientVOP_weakPareto` |
| Theorem 4.3 — Pareto sufficient condition (`609–622`) | `sufficientVOP_pareto` |

## Formalization Notes

Source: Nguyen Van Tuyen, Kwan Deok Bae, Do Sang Kim, *"Optimality conditions at infinity for nonsmooth minimax programming"*, `arXiv:2405.09869` (`math.OC`, 2024-05-16; `main.tex`).

### Statement Discrepancies

### 1. Fixed-point singular subdifferential formula (Definition 2.1, `main.tex:154`)

- **Compiled source (`main.tex:153-155`, `main.tex:165-169`, `arXiv:2405.09869`)**: Definition 2.1(ii) prints the singular subdifferential at $\bar{x} \in \mathrm{dom}\,f$ using Fréchet subgradients at the fixed point $\bar{x}$ itself:
  $$\partial^{\infty} f(\bar{x}) := \{ v \in \mathbb{R}^n \mid \exists v_k \in \widehat{\partial} f(\bar{x}),\ \lambda_k \downarrow 0,\ \lambda_k v_k \to v \},$$
  and `main.tex:167-169` claims equality $\partial^{\infty} f(\bar{x}) = \{ v \in \mathbb{R}^n \mid (v, 0) \in N_{\mathrm{epi}\, f}(\bar{x}, f(\bar{x})) \}$ whenever $f$ is lower semicontinuous at $\bar{x}$.
- **Counterexample under standard Lean axioms (`Papers.arxiv_2405_09869.erratum_fixedPointSingularSubdiff_ne_epigraphNormal`, in `Defs.lean`)**: For the continuous finite-valued function $f(t) = -\sqrt{|t|}$ on $\mathbb{R}$ at $\bar{x} = 0$, the Fréchet subdifferential $\widehat{\partial} f(0)$ is empty, so `Papers.arxiv_2405_09869.fixedPointSingularSubdiff f 0 = ∅`. On the other hand, approaching $0$ along $u_n = -(n+1)^{-2}$ gives $(1, 0) \in N_{\mathrm{epi}\, f}(0, f(0))$ and $1 \in \mathrm{VariationalAnalysis.innerHorizonSubdiff}\,f\,0$.
- **Repair used in formalization**: The standard Mordukhovich singular/horizon subdifferential takes sequences $x_k \xrightarrow{f} \bar{x}$ with $v_k \in \widehat{\partial} f(x_k)$ and $\lambda_k \downarrow 0$, $\lambda_k v_k \to v$ (as in `[Mordukhovich2006, Mordukhovich2018, Rockafellar1998]`). Using the canonical `VariationalAnalysis.innerHorizonSubdiff`, the formalization establishes the epigraphical equality (`Papers.arxiv_2405_09869.horizonSubdiff_eq_epigraphNormal`), indicator identity (`Papers.arxiv_2405_09869.indicator_subdiff_eq_normalCone`, `main.tex:177`), and outer-limit inclusion at infinity (`Papers.arxiv_2405_09869.prop42_horizonSubdiff_limsup_subset`, `main.tex:247`), and all downstream theorems hold without modification.

### Minor Typographical Notes

- **`main.tex:159`**: The inclusion writes $\partial f(\bar{x}) \supseteq \widehat{\partial} f(x)$, where the base point on the right-hand side is $\bar{x}$.
- **`main.tex:369` (Theorem 2.3)**: In the proof of Theorem 2.3, $u_i \in \partial^\infty f_i(\infty)$ is a typographical slip for $u_i \in \partial f_i(\infty)$; the statement of Theorem 2.3 and proof conclusion `Papers.arxiv_2405_09869.maxRuleAtInfinity` are unaffected.
- **`main.tex:542` (Theorem 4.1)**: Prints $f_i(x_k) - y_i \to 0$ for $f_i(x_k) - \bar{y}_i \to 0$; formalized with $\bar{y}_i$ in `Papers.arxiv_2405_09869.necessaryVOP`.
