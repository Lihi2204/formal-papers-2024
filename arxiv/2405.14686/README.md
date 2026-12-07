# Efficient Algorithms for the Sensitivities of the Pearson Correlation Coefficient and Its Statistical Significance to Online Data

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Marc Harary, *Efficient algorithms for the sensitivities of the Pearson correlation coefficient and its statistical significance to online data* (`arXiv:2405.14686v3`).

## Formalization Notes

The following discrepancies in compiled `main.tex` (`arXiv:2405.14686v3`) affect mathematical claims under the paper's standing assumptions and are accompanied by compiling counterexamples on genuine carriers in `Papers/arxiv-2405.14686/AlgorithmCorrectness.lean`:

1. **Lower-left vertical intersection coordinate in Definition 2.11 (Eq. (17), `main.tex` line 286) and Lemma 3.3 (`main.tex` line 483)**.
   - *Source text*: Definition 2.11 defines the intersection of $\mathcal{G}_{y,n-1}$ with the left vertical boundary line $x = \ell_x$ as
     $$I_{y, \ell, n-1} := \left(\ell_x,\, \hat{\beta}_{y, n}^{-1}\left(\ell_y - \hat{\alpha}_{y, n}\right)\right),$$
     using $\ell_y$ inside $(\ell_y - \hat{\alpha}_{y, n})$ rather than $\ell_x$ (contrast $I_{y, u, n-1} := (u_x, \hat{\beta}_{y, n}^{-1}(u_x - \hat{\alpha}_{y, n}))$ on line 287).
   - *Counterexample*: For `benchmarkDataset = [(0, 10), (3, 12), (3, 14), (4, 14)]` on `feasibleRegion 0 4 8 14` ($\ell_x = 0 \ne 8 = \ell_y$, $|D| = 4 \ge 3$, $s_x^2 = 9/4 > 0$, $s_y^2 = 11/4 > 0$, $r(D) = 3/\sqrt{11} \in (-1, 1)$), `rNext` attains its unique global maximum on `feasibleRegion 0 4 8 14` at $(0, 85/9)$, which is missed by `cornerPoints 0 4 8 14 ∪ intersectionPointsLiteral` (`Papers.arxiv_2405_14686.counterexample_def_inter_literal`).
   - *Repair*: `Papers.arxiv_2405_14686.interYLower` evaluates `(lx, (olsSlope y x)⁻¹ * (lx - olsIntercept y x))` using $\ell_x$, under which Lemma 3.3 (`exists_isMaxOn_candidates_rNext`, `exists_isMinOn_candidates_rNext`) holds unconditionally.

2. **Pseudocode formulas in Algorithm 1 (`main.tex` lines 912–927) and Theorem 4.1 (`main.tex` lines 881–883)**.
   - *Source text*: Theorem 4.1 states that `\textproc{ComputePrimarySensitivities}` (Algorithm 1) returns $\Delta_1 r(D, \mathcal{F})$ and $\Delta_1 p(D, \mathcal{F})$. In the printed pseudocode of Algorithm 1:
     - line 3 (`main.tex:912`) divides $s_{xy,n}$ by the standard deviations $s_{x,n}, s_{y,n}$ rather than the variances $s_{x,n}^2, s_{y,n}^2$ (cf. Theorem 2.7, Eq. (15), `main.tex:247`);
     - line 4 (`main.tex:913`) writes $\hat{\alpha}_{x,n} \gets \bar{y}_n - \hat{\beta}_{x,n}$, omitting the factor $\bar{x}_n$;
     - lines 6–7 (`main.tex:915–916`) use conjunctive comprehension guards `y = \ell_y \text{ and } y = u_y` and `x = \ell_x \text{ and } x = u_x` instead of disjunctions (`or`), producing $\mathcal{I}_n = \emptyset$ whenever $\ell_x < u_x$ and $\ell_y < u_y$;
     - line 12 (`main.tex:921`) writes $(n+1) s_{x,n} s_{y,n} + \Delta x \Delta y$ in the numerator of $r_{n+1}$, omitting the factor $r_n$ (cf. Eq. (18), `main.tex:414`);
     - lines 14 and 17 (`main.tex:923, 926`) invoke `\textproc{StudentsT}` with the same sample-size argument $n$ for both $r_{n+1}$ (sample size $n + 1$, $\mathrm{df} = n - 1$) and $r_n$ (sample size $n$, $\mathrm{df} = n - 2$; cf. Theorem 2.2, Eqs. (4)–(6), `main.tex:176–184`).
   - *Counterexample*: On `orthogonalDataset = [(-1, -1), (-1, 1), (1, -1), (1, 1)]` over `feasibleRegion (-1) 1 (-1) 1` ($|D| = 4 \ge 3$, $s_x = s_y = 1 > 0$, $r(D) = 0 \in (-1, 1)$), the literal pseudocode (`computePrimarySensitivitiesLiteral`) returns $(1, 1)$, whereas $\Delta_1 r = 1/6$ and $\Delta_1 p = 1 - \mathrm{corrPValue}\;3\;(1/6) < 1$ (`Papers.arxiv_2405_14686.counterexample_algorithm_literal`).
   - *Repair*: `Papers.arxiv_2405_14686.sensitivitiesFromMoments` and `Papers.arxiv_2405_14686.computePrimarySensitivities` use variances $s_{x,n}^2, s_{y,n}^2$, $\hat{\alpha}_{x,n} = \bar{y}_n - \hat{\beta}_{x,n}\bar{x}_n$, boundary unions (`or`), numerator $(n+1) r_n s_{x,n} s_{y,n} + \Delta x \Delta y$, and degrees of freedom $n - 2$ for $p_n$ vs. $n - 1$ for $p_{n+1}$, establishing Theorem 4.1 (`computePrimarySensitivities_correct`).

3. **Typographic and boundary conventions**.
   - Theorem 2.6 (Eq. (12)) writes $x_{n+1}$ for the new observation $x_n$; Theorem 2.7 (Eq. (15)) omits the hat on $\hat{\beta}_{x,n-1}$ in $\hat{\alpha}_{x,n-1}$; and Definition 2.11 (Eq. (17)) writes subscript $n$ on the right-hand side parameters for the $(n-1)$-point dataset $D$.
   - In Theorem 2.2, `corrPValue` explicitly guards the boundary $|r| = 1$ (setting $p = 0$) and `datasetPValue` requires $3 \le |D|$ so that $\mathrm{df} = |D| - 2 \ge 1 > 0$.
   - In Proposition 3.2, $\argmax_{\mathcal{F}} r_n \in \partial\mathcal{F}$ denotes existence of a global maximizer on $\partial\mathcal{F}$ (holding for all $|r(D)| \le 1$, including along the coinciding BLUE segment when $|r(D)| = 1$); when $|r(D)| < 1$, every global extremum lies on $\partial\mathcal{F}$.

## Source & Attribution

- **Title**: *Efficient algorithms for the sensitivities of the Pearson correlation coefficient and its statistical significance to online data*
- **Author(s)**: Marc Harary
- **Copyright**: Copyright © 2024 Marc Harary (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.14686 (`arXiv:2405.14686v3`); arXiv stat.ME (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every mathematical definition, proposition, lemma, theorem, corollary, and algorithm analysis in Sections 2–4 of `arXiv:2405.14686v3` is formalized inside `namespace Papers.arxiv_2405_14686` and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero unproved conjecture or preprint hypotheses. Section 5 (Experiments) consists solely of empirical synthetic-grid and financial time-series experiments (Figure 3 and Table 2) and states no additional mathematical claims. Statement and pseudocode discrepancies repaired during formalization are documented with compiling counterexamples in `## Formalization Notes`.

## Module Map

| Module | Contents & Source Correspondence |
|:--- |:--- |
| `Papers/arxiv-2405.14686/SampleDomain.lean` | Rectangular feasible box `feasibleRegion`, boundary edges, `appendOne`/`appendMany`, raw centered sum-of-products identity for `ProbabilityTheory.empiricalCorrelation` (Definition 2.1), Welford's online recurrences (Theorem 2.6), closed-form updated correlation `rNext_eq_welford_formula`, OLS optimality (Theorem 2.7), BLUE line geometry (Proposition 2.8, Proposition 2.9), `cornerPoints` (Definition 2.10), and `intersectionPoints` (Definition 2.11). |
| `Papers/arxiv-2405.14686/StudentTPValue.lean` | Student's t-statistic `tStat`, guarded two-sided p-value `corrPValue`, equivalence to `TauCeti.Probability.studentTMeasure` tail probabilities and `TauCeti.regularizedIncompleteBeta` (Theorem 2.2), strict and weak anti-monotonicity in `|r|` (Corollary 2.3), and continuity on `[-1, 1]`. |
| `Papers/arxiv-2405.14686/CalculusPartials.lean` | `C^\infty` smoothness of `rNext`, exact formulas for all five first and second partial derivatives, characterization of vanishing first partials via BLUE regression lines (Proposition 3.1), and the Hessian determinant at the sample mean. |
| `Papers/arxiv-2405.14686/CalculusExtrema.lean` | Diagonal-slice second-order optimality and saddle-point proof at the sample mean, boundary localization of global extrema (Proposition 3.2), and the 8-point candidate reduction for `rNext` (Lemma 3.3). |
| `Papers/arxiv-2405.14686/Sensitivity.lean` | Primary and `k`-ary sensitivities (Definition 2.4, Definition 2.5), positive-affine invariance, boundary preconnectedness and zero-crossing existence (Proposition 3.4), p-value extremum correspondence (Proposition 3.5), 8-point reduction for `pNext` (Lemma 3.6), and closed-form candidate reductions for `primarySensitivityR` and `primarySensitivityP`. |
| `Papers/arxiv-2405.14686/OnlineWelford.lean` | Single-pass Welford fold `welfordOnline` and inductive correctness `welfordOnline_correct`, `sensitivitiesFromMoments`, `computePrimarySensitivities` (Algorithm 1), traced elementary-operation step counts, `O(n)` runtime (Theorem 4.2), and `O(1)` runtime from precomputed moments (Corollary 4.3). |
| `Papers/arxiv-2405.14686/AlgorithmCorrectness.lean` | End-to-end correctness of `sensitivitiesFromMoments` and `computePrimarySensitivities` (Theorem 4.1), joint intended-domain non-vacuity verification (`benchmarkDataset_nonvacuity`), and compiling counterexamples for `## Formalization Notes`. |
| `Papers/arxiv-2405.14686.lean` | Top-level umbrella re-exporting all modules of the formalization. |
