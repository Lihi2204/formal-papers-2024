# Formalization of `arXiv:2410.14116v6`

> This formalization is of v6 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

1. **Lemma 3.3 (`\label{lemma:Markov_con}`, first inequality, `ZSYModelApproximation.tex` lines 1473–1479 in `arXiv:2410.14116v6`) — degenerate case $M = |\mathbb{U}| = 1$**:
   - **Note**: The first inequality states that under Assumption 3.1,
     $$\mathbb{E}\!\left[\|\hat{c}_N - c^{\pi,M}\|_\infty\right] \le C K_1 \|c\|_\infty \frac{1}{\kappa_{\pi,M}}\sqrt{\frac{\log(M|\mathbb{U}|)}{N}} + 2 C_0 \|c\|_\infty M |\mathbb{U}| \exp\!\left(-K_2 \kappa_{\pi,M}^2 N\right)$$
     for an absolute constant $C > 0$. When $M = 1$ and $|\mathbb{U}| = 1$, $\log(M|\mathbb{U}|) = \log 1 = 0$, so the first term vanishes identically for every $C > 0$, while the second term decays exponentially in $N$; however, for a non-constant cost on a multi-state space grouped into a single bin ($M = 1, |\mathbb{U}| = 1$), $\mathbb{E}[|\hat{c}_N - c^{\pi,1}|]$ decays only polynomially ($\Theta(N^{-1/2})$).
   - **Counterexample**: `Papers.arxiv_2410_14116.counterexample_lemma_markov_con_M1_U1` in `Papers/arxiv_2410_14116/Witnesses.lean` constructs a two-state i.i.d. uniform Bernoulli MDP (`X = Bool`, `U = Fin 1`, `M = 1`, `c (x, 0) = if x then 1 else 0`, `supNorm c = 1`, `kappaPi = 1`) satisfying `BasicRegularity` and `MarkovLearningAssump` with $c_0 = 1/2, C_0 = 4$, and proves that for every $C \in \mathbb{R}$, the stated upper bound strictly fails at $N = 100$.
   - **Resolution**: Replacing $\log(M|\mathbb{U}|)$ with $\log(1 + M|\mathbb{U}|)$ holds for all $M \ge 1, |\mathbb{U}| \ge 1$ (`lemma_markov_con_cost`), and the exact $\log(M|\mathbb{U}|)$ form holds for all $M|\mathbb{U}| \ge 2$ (`lemma_markov_con_cost_of_two_le`), both proved in `Papers/arxiv_2410_14116/MarkovConcentration.lean`. The second and third claims of Lemma 3.3, as well as Theorems 3.1, 3.2, and 3.3, hold unconditionally for all $M \ge 1, |\mathbb{U}| \ge 1$ (since $M = 1$ forces $d_g(\hat{\mathcal{T}}_N, \mathcal{T}^{\pi,1}) = 0$, and $|\mathbb{U}| = 1$ forces zero policy-suboptimality loss).

## Source & Attribution

- **Title**: *Robustness to Model Approximation, Model Learning From Data, and Sample Complexity in Wasserstein Regular MDPs*
- **Author(s)**: Yichen Zhou, Yanglei Song, Serdar Yüksel
- **Copyright**: Copyright © 2026 Yichen Zhou, Yanglei Song, Serdar Yüksel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.14116 (`arXiv:2410.14116v6`); arXiv eess.SY (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, assumptions, lemmas, propositions, theorems, corollaries, and examples of `arXiv:2410.14116v6` (`ZSYModelApproximation.tex`), together with the unweighted Rudolf–Schweizer invariant-measure bound in Section 5 and Appendices A.1, B.1, and B.2. Every theorem is proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axioms or `sorry`s.

All paper declarations live inside `namespace Papers.arxiv_2410_14116` and are stated directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`ProbabilityTheory.Kernel`, `ProbabilityTheory.Kernel.traj`, `TauCeti.wassersteinEDist 1`, `TauCeti.Probability.empiricalMeasure`, `MeasureTheory.exists_measurable_mem_argmaxCorrespondence_of_upperSemicontinuous`, `PaperLib.Probability.EmpiricalProcess`, and `PaperLib.Probability.Concentration.Bennett`). The reusable Fournier–Guillin (2015) empirical Wasserstein-1 moment rate on Euclidean spaces is proved from first principles in `PaperLib.MeasureTheory.OptimalTransport.{FournierGuillinHaar,FournierGuillinSeries,FournierGuillinRate}`.

Note on Examples 4.1–4.2: the formalization proves the exact robustness and sample-complexity rates stated in Examples 4.1 and 4.2 directly from Theorem 4.5 given the drift-estimation rate inputs cited in the paper (ordinary least squares and Tsybakov's local polynomial estimator). See `## Formalization Notes` for a minor edge-case note on Lemma 3.3 at $M = |\mathbb{U}| = 1$.

## Module Structure

| Module | Paper Coverage (`arXiv:2410.14116v6`) |
|:--- |:--- |
| `Papers/arxiv_2410_14116.lean` | Public umbrella exporting all modules below |
| `Papers/arxiv_2410_14116/Defs.lean` | Section 1: controlled transition kernels, `AdmissiblePolicy`, Ionescu–Tulcea trajectory measure, $J_\beta, J_\beta^*, J_\infty, J_\infty^*$, $d_f$, $d_{W_1}$, Lemma 1.1, Assumptions 1.1, 1.2, 2.1, 2.2, Definition 2.1 |
| `Papers/arxiv_2410_14116/OptimalityEquations.lean` | Section 2.1 & Appendix A.1: Theorem 2.1 (DCOE), Bellman consistency remarks, Theorem 2.2 (minorized ACOE), Lemma 2.1 (properties of $h^*_{c,\mathcal{T},\epsilon}$), Lemma 2.2 (comparison), finite-action versions |
| `Papers/arxiv_2410_14116/VanishingDiscount.lean` | Sections 2.1 & 2.4: Lemma 2.3 (Lipschitz $J_\beta^*$), Lemma 2.4 (Lipschitz $h^*_{c,\mathcal{T},\epsilon}$), Theorem 2.3 & Remark 2.5 (vanishing-discount ACOE via Arzelà–Ascoli) |
| `Papers/arxiv_2410_14116/ModelRobustness.lean` | Sections 2.2–2.3: Theorems 2.4, 2.5 (continuity of optimal values) and Theorems 2.7, 2.8 (discounted and minorized average-cost robustness bounds) |
| `Papers/arxiv_2410_14116/WassersteinCorollaries.lean` | Sections 2.2–2.4, 3.1, 5: Theorems 2.6, 2.9 (vanishing-discount continuity & robustness), Corollaries 2.1, 2.2, 2.3, Corollaries 3.1, 3.2 (quantization robustness), and Section 5 unweighted Rudolf–Schweizer invariant-measure bound |
| `Papers/arxiv_2410_14116/EmpiricalProcess.lean` | Appendix B.1: Lemma B.1, Remark B.1 (uniform empirical process bound via symmetrization and Dudley chaining), and sub-Gaussian maximal inequalities |
| `Papers/arxiv_2410_14116/Quantization.lean` | Section 3.1: `StatePartition`, Definitions 3.1 & 3.2 (piecewise-constant extensions I & II), Lemmas 3.1, 3.2, 3.4 (quantization & minorization discretization error bounds) |
| `Papers/arxiv_2410_14116/MarkovConcentration.lean` | Section 3.2.1 & Appendix B.2: Assumption 3.1 (`MarkovLearningAssump`), single-trajectory estimators, $\kappa_{\pi,M}$, $\kappa_{\mathcal{T},M}$, $\mathcal{E}_{N,M}$, and Lemma 3.3 |
| `Papers/arxiv_2410_14116/RestartConcentration.lean` | Section 3.2.2: `IIDTransitionSample`, restart-simulator estimators, Hoeffding cost/kernel concentration, and Bernstein minorization-failure bound |
| `Papers/arxiv_2410_14116/ModelLearning.lean` | Section 3.2: Theorems 3.1, 3.2 (single-trajectory discounted and average-cost sample complexity) and Theorem 3.3 (restart-simulator discounted and average-cost sample complexity) |
| `Papers/arxiv_2410_14116/DisturbanceKernels.lean` | Section 4: disturbance-driven kernels $X_{t+1} = f(X_t, U_t, W_t)$, Lemmas 4.1 & 4.2, parametric density Wasserstein Lipschitz bound, and projected additive kernels |
| `Papers/arxiv_2410_14116/DisturbanceLearning.lean` | Sections 4.1–4.2: Theorems 4.1, 4.2 (disturbance robustness), Theorem 4.3 (nonparametric sample complexity via Fournier–Guillin), and parametric disturbance-model remark |
| `Papers/arxiv_2410_14116/JointDynamicsLearning.lean` | Sections 4.2–4.3: Theorem 4.4 (parametric $O(n^{-1/2})$ rate), Theorem 4.5 (simultaneous drift and noise learning), and Examples 4.1–4.2 |
| `Papers/arxiv_2410_14116/Witnesses.lean` | Non-degenerate intended-domain joint non-vacuity witnesses and compiling counterexample for the Lemma 3.3 $M = |\mathbb{U}| = 1$ edge case |

### Reusable Library Modules (`PaperLib/`)

| Module | Contents |
|:--- |:--- |
| `PaperLib/MeasureTheory/OptimalTransport/FournierGuillinHaar.lean` | Fournier–Guillin (2015) dyadic annulus/cell decomposition and hierarchical Haar-type $W_1$ upper bound |
| `PaperLib/MeasureTheory/OptimalTransport/FournierGuillinSeries.lean` | Dyadic series summation bounds for the Fournier–Guillin $p = 1$ moment regimes ($d = 1, d = 2, d \ge 3$) |
| `PaperLib/MeasureTheory/OptimalTransport/FournierGuillinRateExt.lean` | Fournier–Guillin (2015) Theorem 1 ($p = 1$) expected empirical Wasserstein-1 convergence rate on `EuclideanSpace ℝ (Fin d)` |
