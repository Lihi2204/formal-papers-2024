# Optimality Conditions for Model Predictive Control: Rethinking Predictive Model Design (`arXiv:2412.18268`)

Lean 4 formalization of the mathematical results in Akhil S Anand, Arash Bahari Kordabad, Mario Zanon, and Sebastien Gros, *Optimality Conditions for Model Predictive Control: Rethinking Predictive Model Design* (`arXiv:2412.18268`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record clarifications and adjustments made while formalizing Akhil S Anand, Arash Bahari Kordabad, Mario Zanon, and Sebastien Gros, *Optimality Conditions for Model Predictive Control: Rethinking Predictive Model Design* (`arXiv:2412.18268`, compiled source `main.tex`).

### 1. Expectation Distribution Subscript in the Potential Storage Difference (Eqs. (19), (20), and (41))

- **Source location**: `main.tex`, Section 3.1, Eq. (19) and Eq. (41) of `arXiv:2412.18268`.
- **Note**: In Eq. (19) and Eq. (41), the potential-shaping term $\Lambda(\mathbf{s}, \mathbf{a})$ is written as
  $$\Lambda(\mathbf{s}, \mathbf{a}) := \lambda(\mathbf{s}) - \gamma \mathbb{E}_{\rho}[\lambda(\hat{\mathbf{s}}_+) \mid \mathbf{s}, \mathbf{a}],$$
  taking the expectation with respect to the true system distribution $\rho$ even though the integrand $\lambda(\hat{\mathbf{s}}_+)$ is evaluated at the model-predicted successor state $\hat{\mathbf{s}}_+ \sim \hat{\rho}(\cdot \mid \mathbf{s}, \mathbf{a})$. Immediately afterward, Eq. (20) asserts the modified model Bellman identity
  $$\hat{Q}_\lambda^\star(\mathbf{s}, \mathbf{a}) = L(\mathbf{s}, \mathbf{a}) + \Lambda(\mathbf{s}, \mathbf{a}) + \gamma \mathbb{E}_{\hat{\rho}}[\hat{V}_\lambda^\star(\hat{\mathbf{s}}_+) \mid \mathbf{s}, \mathbf{a}].$$
  Substituting $\hat{Q}_\lambda^\star(\mathbf{s}, \mathbf{a}) = \hat{Q}^\star(\mathbf{s}, \mathbf{a}) + \lambda(\mathbf{s})$ and $\hat{V}_\lambda^\star(\hat{\mathbf{s}}_+) = \hat{V}^\star(\hat{\mathbf{s}}_+) + \lambda(\hat{\mathbf{s}}_+)$ yields
  $$L(\mathbf{s}, \mathbf{a}) + \Lambda(\mathbf{s}, \mathbf{a}) + \gamma \mathbb{E}_{\hat{\rho}}[\hat{V}_\lambda^\star(\hat{\mathbf{s}}_+) \mid \mathbf{s}, \mathbf{a}] = \hat{Q}_\lambda^\star(\mathbf{s}, \mathbf{a}) + \gamma \left(\mathbb{E}_{\hat{\rho}}[\lambda(\hat{\mathbf{s}}_+) \mid \mathbf{s}, \mathbf{a}] - \mathbb{E}_{\rho}[\lambda(\hat{\mathbf{s}}_+) \mid \mathbf{s}, \mathbf{a}]\right),$$
  which equals $\hat{Q}_\lambda^\star(\mathbf{s}, \mathbf{a})$ in general only when $\Lambda(\mathbf{s}, \mathbf{a})$ uses $\mathbb{E}_{\hat{\rho}}$ rather than $\mathbb{E}_{\rho}$.
- **Formalized counterexample**: `Papers.arxiv_2412_18268.exists_modifiedBellman_fails_with_true_rho` in `Papers/arxiv_2412_18268/ExamplesAndErrata.lean` constructs two Markov kernels $\rho \neq \hat{\rho}$ on a two-state, two-action space with discount $\gamma = 1/2$ and bounded potential $\lambda$, showing that evaluating $\Lambda$ under $\rho$ (`paperRawStorageDiff`) provides a counterexample to Eq. (20).
- **Formalized statement**: `Papers.arxiv_2412_18268.storageDiff` and `Papers.arxiv_2412_18268.modifiedQ_eq_modifiedBellman` in `Papers/arxiv_2412_18268/MDPBellman.lean` define $\Lambda(\mathbf{s}, \mathbf{a}) := \lambda(\mathbf{s}) - \gamma \mathbb{E}_{\hat{\rho}}[\lambda(\hat{\mathbf{s}}_+) \mid \mathbf{s}, \mathbf{a}]$ under the predictive model kernel $\hat{\rho}$, under which Eq. (20), Theorem 3.1 (`theorem1_necessary_sufficient_condition`), and Corollary 3 (`corollary3_deterministic_mpc`) hold as stated.

### 2. Technical Boundedness Assumption (Assumption 1, Eq. (13)) and Topological Hypotheses

- **Source location**: `main.tex`, Section 3, Assumption 1 (Eq. (13)).
- **Note**: In `MDPBellman.lean`, `BoundedTrajectorySet` and `IsTechnicalAssumption1` formalize the literal predicate $|\mathrm{expV}\ k\ s| \le B$ over a real-valued sequence `expV : ℕ → S → ℝ`. Because every real number is bounded in absolute value by itself, `IsTechnicalAssumption1 Ω N expV` is vacuously equivalent to `Ω.Nonempty` for real-valued `expV`.
- **Formalized treatment**: Rather than relying on `IsTechnicalAssumption1` as a hypothesis in the main optimality theorems, `theorem1_necessary_sufficient_condition` and `corollary3_deterministic_mpc` replace it with the explicit topological compactness, continuity, and integrability hypotheses actually needed for the proofs (`[CompactSpace S] [Nonempty S] [CompactSpace A] [Nonempty A]`, continuous advantage functions `hA_cont` and `hAHat_cont`, and `ρHat`-integrability `hInt_diff` of `VStar - VHat`, which is discharged automatically for Dirac measures in Corollary 3).

### 3. Corollary 2 Constant Value Shift and Corollary 3 Infinite-Horizon Formulation

- **Corollary 2 (`corollary2_sufficient_condition`, `eq_sub_const_of_expected_value_diff`)**: In `main.tex` Section 3.1 (Corollary 2, Eq. (46)), the proof sets $\lambda = \Delta$ loosely while assuming $\hat{V}_\lambda^\star = V^\star$. In the formalization, `corollary2_sufficient_condition` explicitly separates the constant expected-value bias $\Delta$ from the constant value-function shift $c$ (`solHat.VStar s + c = sol.VStar s`), yielding `solHat.QStar s a = sol.QStar s a - γ * (Δ + c)`. When $0 \le \gamma < 1$, `eq_sub_const_of_expected_value_diff` proves via Bellman contraction uniqueness (assuming integrability and uniform boundedness of the value difference) that $c = \gamma \Delta / (1 - \gamma)$ holds automatically.
- **Corollary 3 (`corollary3_deterministic_mpc`, `mpcValue_unconstrained_eq_coe`)**: The paper formulates Corollary 3 (Eq. (50)) for deterministic MPC via a finite-horizon MPC problem with terminal cost $T = V^\star$ and an infinite-horizon Bellman solution. The formalization states `corollary3_deterministic_mpc` in terms of an infinite-horizon `BellmanSolution` over the deterministic Dirac kernel `Kernel.deterministic f hf` (with `detStorageDiff` and `detModelBellmanAdvantage`), and bridges to the finite-horizon unconstrained MPC formulation via `mpcValue_unconstrained_eq_coe`, which proves `mpcValue γ L VHat f (fun _ _ ↦ 0) Set.univ N s = (VHat s : EReal)` for every horizon $N$.

## Source & Attribution

- **Title**: *Optimality Conditions for Model Predictive Control: Rethinking Predictive Model Design*
- **Author(s)**: Akhil S Anand, Arash Bahari Kordabad, Mario Zanon, Sebastien Gros
- **Copyright**: Copyright © 2024 Akhil S Anand, Arash Bahari Kordabad, Mario Zanon, Sebastien Gros (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.18268 (`arXiv:2412.18268v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all compiled definitions, assumptions, lemmas, theorems, and corollaries in `main.tex` (Sections 2–4), all proved under standard Lean axioms:

- **Markov Decision Processes & Potential Modification (`Papers/arxiv_2412_18268/MDPBellman.lean`)**:
  - Infinite-horizon discounted trajectory cost (`discountedTrajectoryCost`), policy optimality (`IsOptimalPolicy`), constraint-penalized extended-real stage cost (`penalizedStageCost`), and Bellman optimality solutions (`BellmanSolution`) over Markov kernels `ProbabilityTheory.Kernel (S × A) S`.
  - Technical finite-horizon expected value boundedness assumption (`BoundedTrajectorySet`, `IsTechnicalAssumption1`, Assumption 1).
  - Strict separation between exact action-value matching and action-minimizer matching (`argMinSet_QStar_eq_of_QStar_eq`, `exists_argMinSet_QStar_eq_and_QStar_ne`).
  - Potential-based value shaping (`modifiedV`, `modifiedQ`, `storageDiff`), the modified Bellman equation (`modifiedQ_eq_modifiedBellman`), and invariance of the optimal advantage function (`modifiedAdvantage_eq_advantage`).
- **Class-$\mathcal{K}$ Advantage Comparison (`Papers/arxiv_2412_18268/ClassKComparison.lean`)**:
  - Smooth integral lower bounds (`lowerClassKOfMono`, `lowerClassKInfOfMono`) and global inverses (`classKInfInv`) for `ODE.IsClassK` and `ODE.IsClassKInf` comparison functions.
  - One-sided lower-bound characterization (`lemma1_necessary_condition_1`, Lemma 1), one-sided upper-bound characterization (`lemma2_necessary_condition_2`, Lemma 2), and two-sided sandwich equivalence (`corollary1_advantage_sandwich`, Corollary 1) on compact state-action spaces.
- **Model-Based MDP & Deterministic MPC Optimality (`Papers/arxiv_2412_18268/MPCOptimality.lean`)**:
  - Necessary and sufficient single-step class-$\mathcal{K}$ sandwich condition for model-based MDPs (`theorem1_necessary_sufficient_condition`, Theorem 3.1) and implied policy optimality (`theorem1_policy_optimality`).
  - Constant-bias sufficient condition (`corollary2_sufficient_condition`, Corollary 2), constant-potential specialization (`corollary2_constant_potential_iff`), and Bellman contraction uniqueness for `0 ≤ γ < 1` (`eq_sub_const_of_expected_value_diff`).
  - Finite-horizon deterministic MPC rollouts (`mpcRollout` built on `Dynamics.stateRollout`), extended-real MPC value and action-value functions (`mpcValue`, `mpcQValue`), Bellman recursion (`mpcValue_eq_iInf_mpcQValue`, `mpcValue_unconstrained_eq_coe`), and the necessary and sufficient optimality condition for deterministic predictive models (`corollary3_deterministic_mpc`, Corollary 3).
- **Intended-Domain Witnesses & Formalization Notes Counterexample (`Papers/arxiv_2412_18268/ExamplesAndErrata.lean`)**:
  - Concrete non-degenerate stochastic MDP and deterministic MPC model witness jointly satisfying Assumption 1, Theorem 3.1, and Corollary 3 (`nondegenerate_mpc_joint_witness`).
  - Concrete stochastic MDP on `[-1, 1] ⊆ ℝ` showing that the conventional expectation-based predictive model $f(s, a) = \mathbb{E}_{\rho}[s_+ \mid s, a]$ can fail to yield an optimal policy (`expectationModel`, `exists_expectation_model_suboptimal`).
  - Compiling counterexample (`exists_modifiedBellman_fails_with_true_rho`) supporting `## Formalization Notes`.

## Source-to-Module Mapping

| Compiled Source Item (`main.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2.1, Eqs. `(1)`–`(6)` | `Papers/arxiv_2412_18268/MDPBellman.lean` | `discountedTrajectoryCost`, `IsOptimalPolicy`, `penalizedStageCost`, `BellmanSolution` |
| Section 2.2, Eqs. `(7)`–`(11)` | `Papers/arxiv_2412_18268/MPCOptimality.lean`, `ExamplesAndErrata.lean` | `mpcRollout`, `mpcHorizonCost`, `mpcValue`, `mpcQValue`, `mpcValue_eq_iInf_mpcQValue`, `expectationModel` |
| Section 3, Assumption 1 (Eq. `(13)`), Eqs. `(14)`–`(15)` | `Papers/arxiv_2412_18268/MDPBellman.lean` | `BoundedTrajectorySet`, `IsTechnicalAssumption1`, `argMinSet_QStar_eq_of_QStar_eq`, `exists_argMinSet_QStar_eq_and_QStar_ne` |
| Section 3.1, Eqs. `(16)`–`(23)` | `Papers/arxiv_2412_18268/MDPBellman.lean` | `modifiedV`, `modifiedQ`, `storageDiff`, `modifiedQ_eq_modifiedBellman`, `modifiedAdvantage_eq_advantage` |
| Section 3.1, Lemma 1 (Eqs. `(24)`–`(32)`) | `Papers/arxiv_2412_18268/ClassKComparison.lean` | `lowerClassKOfMono`, `lowerClassKInfOfMono`, `lemma1_necessary_condition_1` |
| Section 3.1, Lemma 2 (Eqs. `(33)`–`(37)`) | `Papers/arxiv_2412_18268/ClassKComparison.lean` | `classKInfInv`, `isClassKInf_classKInfInv`, `lemma2_necessary_condition_2` |
| Section 3.1, Corollary 1 (Eqs. `(38)`–`(39)`) | `Papers/arxiv_2412_18268/ClassKComparison.lean` | `corollary1_advantage_sandwich` |
| Section 3.1, Theorem 3.1 (Eqs. `(40)`–`(45)`) | `Papers/arxiv_2412_18268/MPCOptimality.lean` | `trueBellmanAdvantage`, `modelBellmanAdvantage`, `theorem1_necessary_sufficient_condition`, `theorem1_policy_optimality` |
| Section 3.1, Corollary 2 (Eqs. `(46)`–`(49)`) | `Papers/arxiv_2412_18268/MPCOptimality.lean` | `corollary2_constant_potential_iff`, `corollary2_sufficient_condition`, `eq_sub_const_of_expected_value_diff` |
| Section 3.1, Corollary 3 (Eqs. `(50)`–`(53)`) | `Papers/arxiv_2412_18268/MPCOptimality.lean` | `detMPCBellmanSolution`, `detStorageDiff`, `detModelBellmanAdvantage`, `corollary3_deterministic_mpc` |
| Section 4 | `Papers/arxiv_2412_18268/ExamplesAndErrata.lean` | `nondegenerate_mpc_joint_witness`, `exists_expectation_model_suboptimal` |
