# Maintenance Optimization for Asset Networks with Unknown Degradation Parameters

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source version: `arXiv:2410.18246v3` (2026-04-20 revision), *Maintenance Optimization for Asset Networks with Unknown Degradation Parameters* by Peter Verleijsdonk, Collin Drent, Stella Kapodistria, and Willem van Jaarsveld.

### 1. Beta Hyperparameter Update for Geometric Shocks (Section 3.4 & Section 4.3.2)

- **Source location**:
  - `3_model_formulation.tex`, Section 3.4, lines 108–115, Eqs. (6)–(7) (together with Example 1 on lines 13–19 and Proposition 1 on lines 93–98).
  - `4_heuristics.tex`, Section 4.3.2, lines 64–69, Eq. (9).
- **Note**:
  In Section 3.4, the Diaconis–Ylvisaker conjugate prior density on the natural parameter $\phi_m$ of a linear natural exponential family $h_m(x)\exp(\phi_m x - A_m(\phi_m))$ takes the form $H_m(a, b)\exp(a \phi_m - b A_m(\phi_m))$, which indeed updates $(a_m, b_m)$ to $(a_m + z_m, b_m + k_m)$ after $k_m$ shocks with total damage $z_m = \sum_{i=1}^{k_m} y_m^{(i)}$ (formalized verbatim in `Papers.arxiv_2410_18246.jointPosterior_compoundPoissonObsLikelihood_id`).

  However, when specializing to Example 1's geometric shock distribution $f(y \mid p_m) = (1 - p_m)^y p_m$ ($y \in \mathbb{N}$, $p_m \in (0, 1)$), lines 108–115 of `3_model_formulation.tex` state that the belief distribution is a Beta distribution with parameters $a_m(t) = a_m + z_m(t)$ and $b_m(t) = b_m + k_m(t)$, and Eq. (9) (`4_heuristics.tex`, line 66) writes the posterior mean of the success probability $p_m$ as
  $$p_m^{\mathrm{Bayes}} = \frac{a_m(t)}{a_m(t) + b_m(t)} = \frac{a_m + z_m(t)}{a_m + z_m(t) + b_m + k_m(t)}.$$
  Under a $\mathrm{Beta}(a_m, b_m)$ prior on $p_m \in (0, 1)$ (with mean $a_m / (a_m + b_m)$), multiplying by the joint geometric likelihood $\prod_{i=1}^{k_m} (1 - p_m)^{y_i} p_m = p_m^{k_m} (1 - p_m)^{z_m}$ yields the posterior $\mathrm{Beta}(a_m + k_m, b_m + z_m)$ with mean
  $$\mathbb{E}[p_m \mid k_m, z_m] = \frac{a_m + k_m}{a_m + k_m + b_m + z_m}.$$
  Equivalently, pushing forward the natural-parameter conjugate prior $H(a_0, b_0)\exp(a_0 \phi - b_0 A(\phi))\,\mathrm{d}\phi$ on $\phi \in (-\infty, 0)$ along $p = 1 - e^\phi$ introduces the Jacobian factor $e^\phi = 1 - p$, giving $\mathrm{Beta}(b_0 + 1, a_0)$ prior and $\mathrm{Beta}(b_0 + k_m + 1, a_0 + z_m)$ posterior with mean $(b_0 + k_m + 1) / (a_0 + z_m + b_0 + k_m + 1)$. Writing $\mathrm{Beta}(a_m + z_m, b_m + k_m)$ with mean $(a_m + z_m) / (a_m + z_m + b_m + k_m)$ swaps the roles of the shock count $k_m$ and accumulated damage $z_m$; for any $a_m, b_m > 0$, it coincides with the exact Beta–geometric posterior mean if and only if $z_m = k_m$ (`Papers.arxiv_2410_18246.paperBayesPointEstimate_eq_geomBayesPosteriorMean_iff`).
- **Counterexample (under all standing assumptions of the paper)**:
  Formalized in `Papers.arxiv_2410_18246.betaGeometric_posterior_swap_counterexample` (`Papers/arxiv_2410_18246/BayesianUpdate.lean`): taking $a = 1 > 0$, $b = 1 > 0$, and $k = 1$ observed geometric shock of size $z = 2$,
  1. Weighting $\mathrm{Beta}(1, 1)$ by $(1 - p)^2 p$ gives $\mathrm{Beta}(2, 3) \neq \mathrm{Beta}(3, 2)$.
  2. The exact posterior mean of $p$ is $2/5$, whereas $(a + z)/(a + z + b + k) = 3/5 \neq 2/5$.
  3. Under the natural-parameter conjugate prior with $a_0 = 1 > 0$, $b_0 = 1 > 0$ on $(-\infty, 0)$, the pushed-forward posterior along $\phi \mapsto 1 - e^\phi$ is $\mathrm{Beta}(3, 3)$ with mean $1/2 \neq 3/5$.
- **Amended formalization**:
  - General Diaconis–Ylvisaker natural-parameter posterior update $(a + \sum T(y_i), b + k)$: `Papers.arxiv_2410_18246.jointPosterior_compoundPoissonObsLikelihood` and `Papers.arxiv_2410_18246.jointPosterior_compoundPoissonObsLikelihood_id`.
  - Exact joint Gamma–Beta posterior $\mathrm{Gamma}(\alpha + k, \beta + t) \otimes \mathrm{Beta}(a + k, b + z)$ and posterior mean pair $((\alpha + k)/(\beta + t), (a + k)/(a + k + b + z))$: `Papers.arxiv_2410_18246.weighted_prod_gammaMeasure_betaMeasure_geometric` and `Papers.arxiv_2410_18246.integral_weighted_prod_eq_geomBayesPosteriorMean`.
  - Exact Jacobian transport between the natural-parameter conjugate posterior on $(-\infty, 0)$ and $\mathrm{Beta}(b_0 + k + 1, a_0 + z)$: `ProbabilityTheory.map_weighted_geomExpFamilyPriorDensity_eq_betaMeasure` (`PaperLib/Probability/Distributions/NaturalExpFamily.lean`).

## Source & Attribution

- **Title**: *Maintenance Optimization for Asset Networks with Unknown Degradation Parameters*
- **Author(s)**: Peter Verleijsdonk, Collin Drent, Stella Kapodistria, Willem van Jaarsveld
- **Copyright**: Copyright © 2026 Peter Verleijsdonk, Collin Drent, Stella Kapodistria, Willem van Jaarsveld (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.18246 (`arXiv:2410.18246v3`, 2026-04-20 revision); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This Lean 4 formalization proves every numbered definition, example, proposition, and theorem of `arXiv:2410.18246v3` (Sections 3–4 and Appendix A) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms:

- **Section 3.1 (Compound Poisson degradation & Example 1)**: Natural exponential family parameterization of the geometric shock law on $\mathbb{N}$ (`h ≡ 1`, `T(x) = x`, $\phi = \ln(1 - p)$, $A(\phi) = \ln(1/p)$) and sufficient-statistic state-space collapse from shock vectors to $(k, \sum y_i)$.
- **Section 3.2–3.3 (Information levels & underlying $\mathbf{L}_2$ MDP)**: Multi-asset full-information state space, state-dependent action sets $\mathcal{U}(h)$, setup-coupled preventive/corrective cost function $C(h, a)$ (with degradation monotonicity, cost-difference preservation, and submodularity), two-stage compound Poisson Markov kernels, discounted Bellman optimality operator on bounded Borel-measurable functions, Banach contraction fixed point, value-iteration convergence, Borel-measurable greedy optimal selector, Ionescu–Tulcea trajectory probability measures, and global optimality over all admissible nonstationary randomized Markov $\mathbf{L}_2$ policies.
- **Section 3.4 (Bayesian MDP & Proposition 1)**: Elapsed-time Gamma–Poisson arrival conjugacy, Diaconis–Ylvisaker conjugate prior updating, factorized joint posterior updating and sequential multi-epoch additivity, exact Gamma–Beta posterior for geometric shocks, BMDP state space $\tilde{h}(t) = (x_m, k_m, t_m)_{m \in \mathcal{M}}$, permutation-invariant Stage 1 resets, Stage 2 posterior predictive kernels (instantiated concretely on Gamma–Beta–geometric beliefs), and discounted BMDP trajectory objective (Eq. 6).
- **Section 3.5 & Appendix A (Structural monotonicity: Definition 1, Theorems 1 and 2)**: Usual stochastic order equivalence, value-function monotonicity for arbitrary network size $M \in \mathbb{N}$ (plus the explicit four-case $M = 2$ Bellman display), **Theorem 1** (monotonicity of optimal actions in degradation levels and state-dependent threshold corollaries), **Theorem 2** (monotonicity of optimal actions in shock arrival rates and stochastically ordered shock distributions), automatic specialization to geometric shocks, and a concrete two-asset intended-domain non-vacuity witness using the paper's Instance I.1 parameters.
- **Section 4.1 & 4.3 (Heuristic policies & DCL representations)**: Two-threshold control limit heuristic $\pi^{\mathbf{L}_1}_\mathcal{N}$ and reactive heuristic $\pi^{\mathbf{L}_1}_\mathcal{R}$ (feasibility, reactive specialization for $\tau^{\mathrm{OPM}} = \tau^{\mathrm{PM}} \ge \xi$, degradation monotonicity, and full-information $\mathbf{L}_2$ optimality lower bounds over lifted degradation-based policies), restricted action sets $\tilde{\mathcal{U}}(h)$, sequential single-asset Stage 1 permutation invariance and DCL decision rule, and exact-dimension feature vectors $f_1^{\mathbf{L}_2} \in \mathbb{R}^{4M+1}$, $f_2^{\mathbf{L}_1} \in \mathbb{R}^{4M+1}$, and $f_3^{\mathbf{L}_1} \in \mathbb{R}^{6M+1}$ with the open-loop substitution identity.

**Outside scope**: The raw observation-history POMDP state $o(t)$, POMDP objective Eq. (2), and trajectory-level POMDP–BMDP equivalence (`3_model_formulation.tex`, Sections 3.3–3.4); general history/belief-dependent $\mathbf{L}_1$ policy embeddings into $\mathbf{L}_2$ (our $\mathbf{L}_2$ optimality bounds apply to all admissible Markov $\mathbf{L}_2$ policies and all lifted degradation-only policies such as $\pi^{\mathbf{L}_1}_\mathcal{N}$ and $\pi^{\mathbf{L}_1}_\mathcal{R}$); Section 4.2's pointer to single-asset numerical state-space truncation (Drent et al.); and the empirical simulation experiments, Monte Carlo rollouts, neural network training runs, and interventional X-ray filament case study in Sections 5–6 and Appendix C.

## Module Structure

All paper declarations live inside `namespace Papers.arxiv_2410_18246` and are re-exported by `Papers/arxiv_2410_18246.lean`:

| Module | Source sections | Main content |
|:--- |:--- |:--- |
| `Papers/arxiv_2410_18246/BayesianUpdate.lean` | Sec. 3.1 (Ex. 1), Sec. 3.4 (Prop. 1, Eqs. 3–6), Sec. 4.3.2 (Eq. 7) | Geometric exponential family, sufficient-statistic collapse, Gamma–Poisson & exponential-family joint conjugate updating, exact Gamma–Beta geometric posterior, open-loop point estimates, and swap counterexample |
| `Papers/arxiv_2410_18246/UnderlyingMDP.lean` | Sec. 3.3, Sec. 4.3.1, App. A | Full-information state space, feasible action sets, setup-coupled costs, two-stage compound Poisson Markov kernels, and sequential Stage 1 permutation invariance |
| `Papers/arxiv_2410_18246/UnderlyingMDPOpt.lean` | Sec. 3.3 (Eq. 1), App. A | Discounted Bellman contraction, value-iteration convergence, Borel-measurable greedy action selector, Ionescu–Tulcea trajectory measure, and global trajectory optimality |
| `Papers/arxiv_2410_18246/StructuralMonotonicity.lean` | Sec. 3.5 (Def., Thms. 1 & 2), App. A | Usual stochastic order equivalence, arbitrary-$M$ value-function monotonicity, $M = 2$ Bellman cases, Theorems 1 and 2, geometric specialization, and Instance I.1 non-vacuity witness |
| `Papers/arxiv_2410_18246/BMDPAndHeuristics.lean` | Sec. 3.2, Sec. 3.4 (Eq. 6), Sec. 4.1, Sec. 4.3 | BMDP state/reset/predictive-kernel/objective formulation, two-threshold & reactive heuristics, $\mathbf{L}_2$-vs-$\mathbf{L}_1$ cost bounds, restricted action sets, DCL decision rule, and feature vectors |

### Reusable Background Modules

This formalization also builds on two paper-independent `PaperLib` probability modules proved under standard Lean axioms:

- `PaperLib.Probability.Coupling.CompoundPoissonOrder`: first-order stochastic dominance and likelihood-ratio dominance for compound Poisson, geometric, and Poisson laws (with positive and sharpness witnesses).
- `PaperLib.Probability.Distributions.NaturalExpFamily`: one-dimensional natural exponential families, monotone likelihood-ratio dominance to first-order stochastic dominance, Diaconis–Ylvisaker conjugate prior updating, and the Beta–geometric Jacobian correspondence.
