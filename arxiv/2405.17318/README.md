# Extremal Correlation Coefficient for Functional Data (`arXiv:2405.17318v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, estimators, consistency proofs, and analytical simulation models in Mihyun Kim and Piotr Kokoszka, *"Extremal correlation coefficient for functional data"* (`arXiv:2405.17318v3`).

All definitions, lemmas, propositions, theorems, corollaries, and concrete $L^2([0,1])$ witnesses are proved completely without `sorry`, strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axioms or megatheorems. All declarations live in `namespace Papers.arxiv_2405_17318`, built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (including `PaperLib.Probability.BanachRegularVariation` for $M_0$-convergence, homogeneous measures, polar disintegration, and vague convergence on $(0, \infty]$).

## Source & Attribution

- **Title**: *Extremal correlation coefficient for functional data*
- **Author(s)**: Mihyun Kim, Piotr Kokoszka
- **Copyright**: Copyright © 2025 Mihyun Kim, Piotr Kokoszka (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.17318 (`arXiv:2405.17318v3`); arXiv math.ST (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled mathematical definition, construction, lemma, proposition, theorem, corollary, and analytical example in `ecc.tex` (up to `\end{document}` at line 1850) is formalized:

- **Sections 2–3 (`s:RV`, `s:BRV`)**: Banach-space and bivariate regular variation (`d:RVinL2`, `l:pol-L2`, `d:RVinL2L2`, `l:BiRV`, `eq:mu-s`, `eq:A`, `eq:mu1`, `eq:Gg`), marginal regular variation, orthonormal sinusoidal basis `eq:basis`, and the nine-coordinate single-heavy-tail model (`ecc.tex:335-350`).
- **Section 4 (`s:ecc`)**: Extremal covariance, variances, standard deviations, and correlation coefficient (`eq:cov`, `eq:cov_pol`, `d:cor`, `eq:cor`), qualitative dependence regimes (`t:ga`), Cauchy–Schwarz bounds (`-1 ≤ ρ_{XY} ≤ 1`), linear alignment/opposition, vanishing under independence, Proposition `p:sglim`, empirical estimators `eq:ec` and `eq:ecc`, consistency Theorem `t:cs` and Corollary `c:cs`, and the angular extremal covariance `γ_{XY}` and estimator `γ̂_{n,k}`.
- **Section 5 & Supplementary Appendices (`s:pw`, `s:pre`, `s:pr`, `s:pr_sim`, `ss:a_chi`, `ss:a_phv`)**: Discrete grid inner product (`eq:inner`), radial power tail-equivalence transformation (`eq:tr`), Lemmas `l:mu-conti`, `l:R` (parts (i)–(iv)), `l:cont` (bounded repair + unbounded counterexamples), `l:cont_m0`, `l:alM`, `l:cont-2`, `l:22` (`eq:2k`, `eq:2b`), `l:Bern`, Propositions `p:bar` and `p:hat`, analytical correlation Lemmas `l:sim1` (`eq:XY`, `eq:cnu`, `eq:sxy`–`eq:sy`) and `l:sim2`, the orthogonal `χ = χ̄ = 1`, `ρ_{XY} = 0` model (`eq:XY_1`), and the phase-shifted curves (`ss:a_phv`).

Numerical Monte Carlo simulation tables (`t:sim2`–`t:sim8`), empirical financial/climate data analyses (`s:dt`, `t:etf`, `t:3loc`), and omitted plot figures (`f:Gg`, `f:pairs`, `f:ecc_cidr`, `f:ecc_cidr_c`, `f:map`, `f:3loc`, `f:Chi`, `f:Chi_1`, `f:Hill_e`, `f:Hill_t`) are empirical/computational illustrations and carry no additional formal theorem statements.

## Formalization Notes

During formalization of `ecc.tex` (`arXiv:2405.17318v3`), we recorded the following counterexamples, repairs, and precision clarifications (all proved strictly under standard Lean axioms):

1. **Unbounded compact intervals in Lemma `l:cont` (`ecc.tex:948-953, 957, 1069`, `arXiv:2405.17318v3`)**:
   - Lemma `l:cont` (`ecc.tex:948-953`) states that if $\gamma_n \xrightarrow{v} \nu_\alpha$ vaguely in $M_+(0, \infty]$, then $\int_K r^2\,\gamma_n(dr) \to \int_K r^2\,\nu_\alpha(dr)$ for any compact interval $K \subset (0, \infty]$, setting $K = [a, b]$ with $0 < a < b \le \infty$ (`ecc.tex:957`), and Lemma `l:alM` invokes Lemma `l:cont` with $K = [M, \infty]$ (`ecc.tex:1069`).
   - In the one-point compactification $(0, \infty]$, intervals $[a, \infty]$ ($a > 0$) are compact, yet $r \mapsto r^2$ is unbounded near $\infty$. Adding vanishing mass $(n + 1)^{-2}\delta_{n+1}$ (or $(n + 1)^{-1}\delta_{n+1}$) to $\nu_3$ preserves vague convergence $\gamma_n \xrightarrow{v} \nu_3$ while shifting $\int_{[1, \infty]} r^2\,d\gamma_n$ to $4 \neq 3 = \int_{[1,\infty]} r^2\,d\nu_3$ (or causing it to diverge to $+\infty$).
   - `Papers.arxiv_2405_17318.lemma_cont_unbounded_counterexample` and `Papers.arxiv_2405_17318.lemma_cont_unbounded_blowup` (`TailQuantile.lean`) formalize both counterexamples under standard Lean axioms. Restricting to bounded compact intervals $K = [a, b] \subset (0, \infty)$ ($0 < a \le b < \infty$) yields `Papers.arxiv_2405_17318.lemma_cont_bounded`, which suffices for Lemma `l:cont-2` (`Papers.arxiv_2405_17318.lemma_cont2`), while downstream Lemmas `l:cont_m0` (`BivariateRV.lean`) and `l:alM` (`TailSecondMoments.lean`) hold as stated and are proved directly via layer-cake integration and Karamata's theorem for $\alpha > 2$.
2. **Factor of `2` in intermediate variance display in the proof of Lemma `l:sim2` (`ecc.tex:1463-1465` vs. `ecc.tex:1480, 1482, 1493`, `arXiv:2405.17318v3`)**:
   - In the proof of Lemma `l:sim2` (`ecc.tex:1446-1495`), the intermediate display at `ecc.tex:1463-1465` writes $\sigma_X^2 = \frac{c\alpha}{\alpha - 2} p_A$, $\sigma_Y^2 = \frac{c\alpha}{\alpha - 2} p_B$, $\sigma_{XY} = \frac{c\alpha}{\alpha - 2} p_A p_B$, whereas the explicit derivation later in the same proof (`ecc.tex:1480, 1482, 1493`) yields the factor of $2$: $\sigma_X^2 = \frac{2c\alpha}{\alpha - 2} p_A$, $\sigma_Y^2 = \frac{2c\alpha}{\alpha - 2} p_B$, $\sigma_{XY} = \frac{2c\alpha}{\alpha - 2} p_A p_B$ (with unit-ball normalization $c = (2(p_A + p_B - p_A p_B))^{-1}$ and marginal non-degeneracy $0 < p_A, p_B \le 1$). Because the common factor $2c\alpha/(\alpha - 2)$ cancels in $\rho_{XY} = \sigma_{XY}/(\sigma_X \sigma_Y)$, the theorem statement $\rho_{XY} = p_A^{1/2} p_B^{1/2}$ (`ecc.tex:1455`) holds unchanged.
   - `Papers.arxiv_2405_17318.lemma_sim2_display_factor_two_discrepancy` (`OrthogonalChiModel.lean`) proves the disagreement with the factor-of-$2$-omitted display on $L^2([0, 1])$, while `Papers.arxiv_2405_17318.lemma_sim2_variances`, `Papers.arxiv_2405_17318.lemma_sim2`, and `Papers.arxiv_2405_17318.lemma_sim2_gaussian_witness` establish the exact formulas, $\rho_{XY} = \sqrt{p_A p_B}$, and a concrete $L^2([0, 1])$ Gaussian–Pareto witness.
3. **Hypothesis scope and proof-step clarifications (statements unaffected)**:
   - **Assumption `a:L2L2` (`ecc.tex:550-552`)**: the mean-zero condition is unused by the proofs of `p:bar`, `p:hat`, `t:cs`, and `c:cs` and is therefore omitted (generalizing those results to arbitrary regular variation of index $-\alpha$ with $\alpha > 2$).
   - **Corollary `c:cs` (`ecc.tex:569`)**: makes explicit the standing marginal non-degeneracy assumptions (`0 < extremalVarFst μ`, `0 < extremalVarSnd μ`, or equivalently `marginalFstMeasure μ ≠ 0`, `marginalSndMeasure μ ≠ 0` from `ecc.tex:420-421`) and threshold asymptotics (`k m → ∞`, `k m / n m → 0` from `ecc.tex:546`).
   - **Estimator `eq:ecc` (`ecc.tex:542`)**: the indicator $I_{R_i \ge R_{(k)}}$ is formalized inside all three sums (matching `ecc.tex:546` and the ratio of `eq:ec` to the empirical marginal standard deviations).
   - **Lemma `l:cont_m0` (`ecc.tex:1017, 1022`)**: `BivariateRV.lean` proves `lemma_cont_m0` via $|\langle x, y \rangle| \le \|(x, y)\|^2$, Karamata tail second-moment convergence (`tendsto_seq_mul_integral_sq_Ici_of_seq`), and $M_0$-convergence on bounded annuli $\{1 < \|x\| \le M\}$.
   - **Lemma `l:Bern` (`ecc.tex:1181-1199`)**: the displayed inequality (`ecc.tex:1197`) writes threshold `t` on the left-hand side while quantifying $\varepsilon \ge 0$ at `ecc.tex:1195` and writing $\varepsilon$ on the right-hand side and at `ecc.tex:1265`; both `DependentMartingaleBernstein.lean` (`lemma_bern` and `lemma_bern_euclidean_subset` for arbitrary, possibly dependent random variables in any nonempty `StandardBorelSpace` or measurable Euclidean subset via `ProbabilityTheory.condDistrib`) and `MartingaleBernstein.lean` (`mcdiarmid_bernstein_ge_le` and `measureReal_abs_sub_integral_ge_le_two_mul_exp_bernstein` for the mutually independent specialization `iIndepFun` invoked at `ecc.tex:1241` in `ConsistencyPropBar.lean`) use a single threshold $\varepsilon \ge 0$ throughout.
   - **Proposition `p:bar` (`ecc.tex:1250, 1261`)**: `ConsistencyPropBar.lean` proves Proposition `p:bar` as stated by truncating at $R_i \le M b(n/k)$ for uniform Bernstein bounds (`measureReal_abs_sub_integral_ge_le_two_mul_exp_bernstein`) and controlling the upper tail $R_i > M b(n/k)$ via Markov's inequality and Lemma `l:alM`.

## Module Map

| Module | Contents & Source Mapping |
| :--- | :--- |
| [`DependentMartingaleBernstein.lean`](Papers/arxiv_2405_17318/DependentMartingaleBernstein.lean) | Regular conditional expectations (`condDistrib`), general dependent martingale-difference deviations (`condDeviationFun`), conditional variances (`condStepVar`), Lemma `l:Bern` (`lemma_bern`, `lemma_bern_euclidean_subset`, `lemma_bern_two_sided`), and dependent non-vacuity witness |
| [`MartingaleBernstein.lean`](Papers/arxiv_2405_17318/MartingaleBernstein.lean) | Prefix splicing, independent-variable deviations (`eq:gi`, `eq:b`, `eq:v`), McDiarmid–Bernstein specialization under `iIndepFun`, two-sided concentration bound, and Rademacher non-vacuity witness |
| [`TailQuantile.lean`](Papers/arxiv_2405_17318/TailQuantile.lean) | Descending $k$-th order statistics, empirical ray measures, tail quantiles, Karamata ray scaling, bounded repair & unbounded counterexamples for `l:cont`, and Lemma `l:cont-2` |
| [`EmpiricalTailProcess.lean`](Papers/arxiv_2405_17318/EmpiricalTailProcess.lean) | Lemma `l:R` parts (i)–(iv) (norm regular variation, quantile-normalized empirical point process, order-statistic ratio consistency, and self-normalized empirical point process) |
| [`TailSecondMoments.lean`](Papers/arxiv_2405_17318/TailSecondMoments.lean) | Karamata second-moment integrability ($\alpha > 2$), layer-cake identity, Lemma `l:alM`, and Lemma `l:22` (`eq:2k`, `eq:2b`) |
| [`BivariateRV.lean`](Papers/arxiv_2405_17318/BivariateRV.lean) | Annulus sets (`eq:A`), scaling (`eq:mu-s`), Lemma `l:mu-conti`, unit-ball normalization (`eq:mu1`), polar characterizations (`d:RVinL2`, `l:pol-L2`, `d:RVinL2L2`, `l:BiRV`, `eq:Gg`), marginals, continuous-index $M_0$-convergence bridge, and Lemma `l:cont_m0` |
| [`FunctionalBasisModels.lean`](Papers/arxiv_2405_17318/FunctionalBasisModels.lean) | Sinusoidal orthonormal basis in $L^2([0,1])$ (`eq:basis`), discrete grid inner product (`eq:inner`), radial power transformation (`eq:tr`), phase-shift curves (`ss:a_phv`), and scalar extremal dependence measures $\chi, \bar{\chi}$ (`ss:a_chi`) |
| [`ExtremalCorrelation.lean`](Papers/arxiv_2405_17318/ExtremalCorrelation.lean) | Population $\sigma_{XY}, \sigma_X, \sigma_Y, \rho_{XY}$ (`eq:cov`, `eq:cov_pol`, `d:cor`, `eq:cor`), Table `t:ga` regimes, Cauchy–Schwarz bounds, alignment, independence vanishing, Proposition `p:sglim`, empirical estimators (`eq:ec`, `eq:ecc`), and angular $\gamma_{XY}, \hat{\gamma}_{n,k}$ |
| [`ConsistencyPropBar.lean`](Papers/arxiv_2405_17318/ConsistencyPropBar.lean) | Intermediate quantile-thresholded sum `eq:sg`, conditional expectation `eq:sgbar`, additive Bernstein bounds, and Proposition `p:bar` |
| [`Consistency.lean`](Papers/arxiv_2405_17318/Consistency.lean) | Self-normalized quadratic functional, Proposition `p:hat`, Theorem `t:cs`, marginal variance/standard-deviation consistency, and Corollary `c:cs` (with concrete $L^2([0,1])$ i.i.d. witness `corollary_cs_concrete_L2_witness`) |
| [`SimulationModels.lean`](Papers/arxiv_2405_17318/SimulationModels.lean) | General independent heavy-tail sum regular variation, symmetric Pareto carrier, and the nine-coordinate single-heavy-tail model (`ecc.tex:335-350`) with concrete $L^2([0,1])$ witness |
| [`OrthogonalChiModel.lean`](Papers/arxiv_2405_17318/OrthogonalChiModel.lean) | Analytical correlation formulas for Lemma `l:sim1` (`eq:XY`, `eq:cnu`, `eq:sxy`–`eq:sy`) and Lemma `l:sim2` (plus factor-of-two discrepancy witness), and the orthogonal $\chi = \bar{\chi} = 1$, $\rho_{XY} = 0$ example (`eq:XY_1`), each with concrete $L^2([0,1])$ Gaussian–Pareto witnesses |

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2405_17318'
```
