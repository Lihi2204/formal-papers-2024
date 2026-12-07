# Formalization of `arXiv:2412.08772`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Getachew K. Befekadu, *"On improving generalization in a class of learning problems with the method of small parameters for weakly-controlled optimal gradient systems"* (`arXiv:2412.08772`, arXiv math.OC, December 2024).

## Formalization Notes

The notes below record places where literal statements in the compiled TeX source of Getachew K. Befekadu, *"On improving generalization in a class of learning problems with the method of small parameters for weakly-controlled optimal gradient systems"* (`arXiv:2412.08772`, `Paper_On_Improving_Generalization_In_A_Class_Of_Learning_Problem_With_The_Method_Of_Small_Parameters_For_Weakly-Controlled_Optimal_Systems.tex`) require minor adjustments for formal correctness, together with Lean counterexamples and amended formulations.

### 1. Missing costate factor $p^0(t)$ in the zeroth-order adjoint equation (`Eq2.4`, Algorithm Step 1, and Appendix A)

- **Source location (`arXiv:2412.08772`)**:
  - Proposition 1 (`\label{Eq2.4}`, line 202):
    $$\dot{p}^{0}(t) = \nabla^2 J_0\bigl(\theta^{0}(t), \mathcal{Z}^{(1)}\bigr), \quad p^{0}(T) = -\nabla\Phi\bigl(\theta^{0}(T), \mathcal{Z}^{(2)}\bigr).$$
  - Algorithm Step 1 (line 246): repeats $\dot{p}^{0}(t) = \nabla^2 J_0(\theta^{0}(t), \mathcal{Z}^{(1)})$.
  - Appendix A, Proof of Proposition 2 (lines 364 and 373): substitutes $\dot{p}^{0}(t) = \nabla^2 J_0(\theta^{0}(t), \mathcal{Z}^{(1)})$ without $p^0(t)$, which also omits the inner-product pairing with $p^0(t)$ and the integral $\int_0^T$ in the displayed equation (line 373). (By contrast, the expansion step on line 330 of Appendix A writes $\nabla^2 J_0(\theta^0(t), \mathcal{Z}^{(1)}) p^0(t)$ with $p^0(t)$ present, albeit with a type mismatch in the original scalar/operator equation if $p^0(t)$ were omitted.)
- **Note**: In $\mathbb{R}^p$ with $p > 1$, the Hessian $\nabla^2 J_0(\theta^0(t), \mathcal{Z}^{(1)})$ is a $p \times p$ matrix rather than a vector in $\mathbb{R}^p$, and even for $p = 1$, equating the $\mathcal{O}(\epsilon^0)$ terms of the Pontryagin adjoint ODE `(Eq1.4)` gives the homogeneous linear adjoint equation
  $$\dot{p}^{0}(t) = \nabla^2 J_0\bigl(\theta^{0}(t), \mathcal{Z}^{(1)}\bigr)\, p^{0}(t), \quad p^{0}(T) = -\nabla\Phi\bigl(\theta^{0}(T), \mathcal{Z}^{(2)}\bigr).$$
  Without the factor $p^0(t)$, integration by parts in Proposition 2 fails to cancel the Hessian variation term $-\nabla^2 J_0(\theta^0(t), \mathcal{Z}^{(1)})\theta^1(t)$, and solving the literal ODE $\dot{p}_{\mathrm{lit}}(t) = \nabla^2 J_0(\theta^0(t), \mathcal{Z}^{(1)})$ can flip the sign of the switching function $\langle p(t), B(\theta^0(t))\rangle$.
- **Lean counterexample**: `Papers.arxiv_2412_08772.literal_eq24_false_for_zerothCostate` in `Papers/arxiv_2412_08772/Counterexamples.lean` constructs the 1D quadratic optimal control problem ($p = 1$, $m_1 = m_2 = 1$, $h_\theta(x) = \theta x$, $\ell(\hat y, y) = \tfrac{1}{2}(\hat y - y)^2$, $\mathcal{Z}^{(1)} = [(1, 0)]$, $\mathcal{Z}^{(2)} = [(1, 1)]$, $U = [-1, 1]$, $T = 1$, $\theta_0 = 1$), verifies every assumption of Proposition 1 and Proposition 2 including exact Pontryagin optimality (`ex_isOptimalControl`, `ex_costate_eq14`, `ex_asymptotic_expansions`), and proves:
  1. The true zeroth-order costate $p^0(t) = (1 - e^{-1}) e^{t-1}$ satisfies $\dot{p}^0(t) < 1 = \nabla^2 J_0(\theta^0(t), \mathcal{Z}^{(1)})$ for all $t \in [0, 1]$.
  2. The literal solution $p_{\mathrm{lit}}(t) = t - e^{-1}$ satisfies $p_{\mathrm{lit}}(0) < 0 < p^0(0)$, so maximizing $\langle p_{\mathrm{lit}}(0), v B(\theta^0(0))\rangle$ selects $v = -1$ instead of the unique optimal control $u^\epsilon \equiv u^0 \equiv 1$, strictly worsening the terminal validation cost for every $\epsilon \in (0, 1/4)$.
- **Formalized statement**: `IsZerothCostate` and `zerothCostate` in `Perturbation.lean`, `proposition1_of_asymptotic_expansion` and `proposition2_of_asymptotic_expansion` in `Asymptotics.lean`, and `proposition1_constructive_expansion`, `proposition2_convergence_rate_le`, and `proposition2_convergence_rate_isBigO` in `Convergence.lean`.

### 2. Missing $+\,\mathcal{O}(\epsilon^2)$ error term in loss improvement formulas (`Eq2.8` and `Eq2.9`)

- **Source location (`arXiv:2412.08772`)**: Section 2 (`\label{Eq2.8}` and `\label{Eq2.9}`, lines 217–225):
  $$J_0\bigl(\theta^\epsilon(T), \mathcal{Z}^{(k)}\bigr) - J_0\bigl(\theta^0(T), \mathcal{Z}^{(k)}\bigr) = \frac{1}{m_k} \sum_{i=1}^{m_k} \Bigl(\ell\bigl(h_{\theta^0(T) + \epsilon \theta^1(T)}(x_i^{(k)}), y_i^{(k)}\bigr) - \ell\bigl(h_{\theta^0(T)}(x_i^{(k)}), y_i^{(k)}\bigr)\Bigr)$$
  for $k = 1, 2$.
- **Note**: Because $\theta^\epsilon(T) = \theta^0(T) + \epsilon\theta^1(T) + \mathcal{O}(\epsilon^2)$ (`Eq2.7`), replacing $\theta^\epsilon(T)$ by its first-order truncation $\theta^0(T) + \epsilon\theta^1(T)$ inside the empirical loss functional introduces an $\mathcal{O}(\epsilon^2)$ remainder when $J_0$ is nonlinear and $\theta^\epsilon(T) \neq \theta^0(T) + \epsilon\theta^1(T)$. Exact equality does not hold in general.
- **Lean counterexample**: `Papers.arxiv_2412_08772.literal_eq28_eq29_false_exact_equality` in `Papers/arxiv_2412_08772/Counterexamples.lean` proves that along the exact optimal trajectory `exθEps ε` of the 1D quadratic optimal control problem above, strict inequality holds in both `Eq2.8` and `Eq2.9` for every $\epsilon \in (0, 1/2)$.
- **Formalized statement**: `firstOrderLossImprovement`, `empiricalLoss_sub_eq_firstOrderLossImprovement_add_O_sq`, `trainingLoss_improvement_isBigO_sq`, and `validationLoss_improvement_isBigO_sq` in `Papers/arxiv_2412_08772/Convergence.lean` establish both the explicit $K \epsilon^2$ bound and the asymptotic $\mathcal{O}(\epsilon^2)$ bound as $\epsilon \to 0^+$.

### 3. Dataset temperature range and partition sizes in Section 3 (`\label{S3}`, Table `\label{Tb3}`)

- **Source location (`arXiv:2412.08772`)**: Section 3 (lines 262 and 264) and Appendix B Table 3 (lines 390–411).
- **Discrepancy (numerical text consistency)**:
  1. Line 262 specifies the temperature interval as $273.15\,\mathrm{K} \le \mathrm{T} \le 373.15\,\mathrm{K}$ for the $m_0 = 22$ points, whereas Row 2 of Table 3 (line 391) lists $\mathrm{T} = 273\,\mathrm{K}$ (presumably a typographical rounding of $273.15\,\mathrm{K}$ or $275\,\mathrm{K}$). `waterLiquidDataset_temp_range` in `Regression.lean` formalizes the exact range of the 22 tabulated points as $273 \le \mathrm{T} \le 373.15$.
  2. Line 264 states that the $m_0 = 22$ dataset is partitioned into training and validation subsets of sizes $m_1 = 18$ and $m_2 = 6$ ($18 + 6 = 24 > 22$), which is compatible with sampling with replacement / overlapping subsets as permitted by Section 1(a) but not a disjoint partition of 22 elements; `Regression.lean` models the general sampling setup $(m_1 = 18, m_2 = 6)$ via bootstrap selection from the 22-row dataset (`waterDensity_perturbation_witness`).

## Source & Attribution

- **Title**: *On improving generalization in a class of learning problems with the method of small parameters for weakly-controlled optimal gradient systems*
- **Author(s)**: Getachew K. Befekadu
- **Copyright**: Copyright © 2024 Getachew K. Befekadu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.08772 (`arXiv:2412.08772v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All definitions, theorems, propositions, counterexamples, and regression results are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or `megatheorem` declarations.
- **Section 1 & Section 2 (`Problem.lean`, `Perturbation.lean`, `Asymptotics.lean`, `Convergence.lean`)**: Formalizes the empirical loss functional $J_0$, gradient-squared vector field $B$, Hessian operator and matrix representations, Pontryagin Hamiltonian $H^\epsilon$ and first-order necessary optimality conditions (`Eq1.1`–`Eq1.6`), regular-perturbation equations (`Eq2.3`–`Eq2.7`), four-step decomposed algorithm `decomposedApproxParam`, both the asymptotic-series derivations from `(Eq2.1)` and unconditional constructive proofs of Propositions 1 and 2 (`Eq2.2`, `Eq2.8`–`Eq2.10`), and $\mathcal{O}(\epsilon^2)$ suboptimality of the decomposed algorithm. Minor missing factors and neglected $\mathcal{O}(\epsilon^2)$ error terms in the source statements are repaired and documented with explicit counterexamples in `## Formalization Notes` and `Counterexamples.lean`.
- **Section 3 & Appendix B (`Regression.lean`)**: Formalizes the full 28-row saturated-water thermophysical dataset (`Tb3`), the 22-row liquid-phase subset, the second-order polynomial regression hypothesis and squared-error empirical loss, Bessel-corrected sample variance and standard deviation, the independent Gaussian noise perturbation law, global unperturbed gradient-flow existence, and an active 3D perturbation witness on the water-density dataset. Numerical simulation plots (`Fig1`–`Fig3`) and solver-dependent fitted parameter tables (`Tb1`, `Tb2`) depend on unspecified random noise draws, bootstrap partitions, initial guesses $\theta_0$, and final horizon $T$, and are outside the deterministic theorem scope.

## Module Overview

| Section / Source Item | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 (`S1`, `Eq1.1`–`Eq1.6`) | `Papers/arxiv_2412_08772/Problem.lean` | `empiricalLoss`, `gradSqField`, `hessianLin`, `hessianMatrix`, `jacobianMatrix`, `IsAdmissibleControl`, `IsControlledState`, `hamiltonian`, `pontryagin_necessary_optimality`, `exists_bounded_controlledState`, `costFunctional`, `IsOptimalControl` |
| Section 2 equations & algorithm (`Eq2.3`–`Eq2.7`, Steps 1–4) | `Papers/arxiv_2412_08772/Perturbation.lean` | `IsUnperturbedState`, `IsZerothCostate`, `zerothCostate`, `IsZerothExtremalControl`, `zerothExtremalControl`, `IsFirstOrderState`, `firstOrderState`, `isZerothCostate_inner_isFirstOrderState`, `approxOptimalParam`, `decomposedApproxParam` |
| Section 2 & Appendix A asymptotic proofs (`P1`, `Eq2.1`–`Eq2.7`, `P2`, `Eq2.10`) | `Papers/arxiv_2412_08772/Asymptotics.lean` | `proposition1_of_asymptotic_expansion`, `proposition2_of_asymptotic_expansion` |
| Section 2 constructive perturbation, loss improvements & rates (`P1`, `Eq2.8`–`Eq2.10`, `P2`) | `Papers/arxiv_2412_08772/Convergence.lean` | `proposition1_constructive_expansion`, `firstOrderLossImprovement`, `trainingLoss_improvement_isBigO_sq`, `validationLoss_improvement_isBigO_sq`, `proposition2_convergence_rate_le`, `proposition2_convergence_rate_isBigO`, `decomposedApproxParam_suboptimality` |
| Discrepancy counterexamples (`Eq2.4`, Step 1, App. A, `Eq2.8`–`Eq2.9`) | `Papers/arxiv_2412_08772/Counterexamples.lean` | `exHyp`, `exLoss`, `exθEps`, `exPEps`, `exPLit`, `ex_isOptimalControl`, `ex_asymptotic_expansions`, `literal_eq24_false_for_zerothCostate`, `literal_eq28_eq29_false_exact_equality` |
| Section 3 & Appendix B (`S3`, `Tb3`) | `Papers/arxiv_2412_08772/Regression.lean` | `waterSaturationTable`, `waterLiquidDataset`, `waterDensityDataset`, `polyHyp`, `sampleVariance`, `IsGaussianNoisePerturbation`, `exists_gaussianNoisePerturbation`, `convexOn_polyEmpiricalLoss`, `exists_polyUnperturbedState`, `waterDensity_perturbation_witness` |
| Root export | `Papers/arxiv_2412_08772.lean` | Exports all six submodules under `Papers.arxiv_2412_08772` |
