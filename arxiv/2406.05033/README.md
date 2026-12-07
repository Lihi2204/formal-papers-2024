# Formalization of `arXiv:2406.05033v3`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Si Yi Meng, Antonio Orvieto, Daniel Yiming Cao, and Christopher De Sa, *Gradient Descent on Logistic Regression with Non-Separable Data and Large Step Sizes* (`arXiv:2406.05033v3`).

All definitions, assumptions, facts, lemmas, propositions, theorems, and corollaries in `Papers.arxiv_2406_05033` are proved with zero `sorry`s strictly **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero conjecture axioms.

**Scope & Formalization notes:**
- Every mathematical claim in the compiled TeX source (`sections/{setup,1d-case,bifurcation,higher-dimensions}.tex` and `sections/appendix/app-*.tex`) is formalized, including `fact:logreg-strict-cvx` (`app-misc.tex:67–85`) and three statement discrepancies where literal hypotheses or formulas in `arXiv:2406.05033v3` fail as written and are paired in [Formalization Notes](#formalization-notes) with explicit compiling counterexamples under standard Lean axioms and sharp amended theorems. (Note that the two unproved `Remark` blocks — `1d-case.tex:165–182`, where the authors explicitly decline a formal proof of arbitrary period $k \ge 2$ cycles in 1D, and `higher-dimensions.tex:107–120`, sketching a period-$2$ construction for $\gamma \in (1, 2]$ while noting that `cor:lift-from-2d` already establishes higher-dimensional cycles for all $\gamma \in (0, 2]$ — are not separately formalized.)
- Empirical experiments, LIBSVM/synthetic bifurcation plots, and experimental parameter tables (`sections/bifurcation.tex`, `sections/appendix/app-toy-derivations.tex`, `sections/appendix/app-discussion.tex:60–100`) are numerical illustrations outside the scope of deductive formal proof.

## Formalization Notes

Three mathematical discrepancies in `arXiv:2406.05033v3` were identified during formalization, proved via explicit counterexamples on genuine datasets and losses under standard Lean axioms, and resolved with adjusted formulations so that every downstream theorem holds unconditionally under `IndividualLossAssumption`:

1. **2D perturbation normal `p` (`app-2d-proofs.tex:46, 414–416, 517`)**: `p = (w₂*, -w₁*)ᵀ` is orthogonal to `w*`; tilting `p = (s, -1)ᵀ` with `w₂* / w₁* < s < w_{cross,2} / w_{cross,1}` places `w*` strictly inside `{⟪p, w⟫ > 0}` while preserving `⟪p, w_cross⟫ < 0`.
2. **Missing second kink hyperplane in 2D (`app-2d-proofs.tex:508–518`)**: `ε = 0 ∧ ⟪q, w⟫ = 0` must also be excluded from the differentiability domain of `T_ε`.
3. **Uniform `C^1` regularity of `η_ε` and `T_ε` at `ε = 0` (`app-1d-proofs.tex:536–560`, `app-2d-proofs.tex:432–505`)**: `IndividualLossAssumption` guarantees continuity at `ε = 0` (and `C^1` smoothness for `ε ≠ 0` and in `w`), which already suffices for the implicit-function-theorem cycle proofs; `C^1` regularity of `η_ε` at `ε = 0` requires the additional tail decay `|z|^(5/2) ℓ'''(z) → 0` as `z → -∞` (proved for both logistic and squareplus losses).

Each substantive discrepancy is accompanied by a compiling counterexample theorem in `Papers.arxiv_2406_05033` verified strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together with the adjusted formulations used in the main formalization.

---

### 1. 2D Perturbation Normal `p = (w₂*, -w₁*)ᵀ` Is Orthogonal to `w*`

- **Source location**: `sections/appendix/app-2d-proofs.tex:46, 414–416, 517` (cf. `app-2d-proofs.tex:460`, `arXiv:2406.05033v3`).
- **Note**: Lines 46, 414–416, and 517 set the first perturbation direction to $p = (w_2^*, -w_1^*)^\top$ (in contrast to line 460, which writes $(w_1^*, -w_2^*)^\top$), and line 415 asserts $p^\top w^* = (w_1^*)^2 - (w_2^*)^2 > 0$. In fact $(w_2^*, -w_1^*)^\top w^* = 0$, placing $(0, w^*)$ on the non-differentiable hyperplane $\{(\varepsilon, w) : \varepsilon = 0 \land \langle p, w\rangle = 0\}$ where the zero-temperature term $w \mapsto \max(-\langle p, w\rangle, 0)$ is non-differentiable at $w^*$.
- **Formal counterexample**: `Papers.arxiv_2406_05033.erratum_2d_orthogonal_p_nondiff` in [Errata.lean](Papers/arxiv_2406_05033/Errata.lean), proving both $\langle p, w^*\rangle = 0$ and $\neg \mathrm{DifferentiableAt}\,\mathbb{R}\,(w \mapsto \max(-\langle p, w\rangle, 0))\,w^*$ whenever $w_1^* > 0$ and $w_2^* > 0$.
- **Formalization**: Choose a tilted normal $p = (s, -1)^\top$ with $w_2^* / w_1^* < s < w_{\text{cross}, 2} / w_{\text{cross}, 1}$ (proved in `tilted_normal_separates_ray` in [Errata.lean](Papers/arxiv_2406_05033/Errata.lean) and used in `two_dim_convergence_to_cycle` in [TwoDimCycle.lean](Papers/arxiv_2406_05033/TwoDimCycle.lean)). Note that the alternative $(w_1^*, -w_2^*)^\top$ from line 460 also satisfies $\langle p, w^*\rangle > 0$ for $w_1^* > w_2^* > 0$, but fails to guarantee $\langle p, w_{\text{cross}}\rangle < 0$ when $w_{\text{cross}, 2} / w_{\text{cross}, 1} < w_1^* / w_2^*$.

---

### 2. Omission of the Second Kink Hyperplane `{ε = 0 ∧ wᵀ q = 0}` in 2D

- **Source location**: `sections/appendix/app-2d-proofs.tex:508–518` (`\label{lemma:perturbed-T-differentiable-2d}`, `arXiv:2406.05033v3`).
- **Note**: The lemma excludes only $\{(\varepsilon, w) : \varepsilon = 0 \land \langle p, w\rangle = 0\}$ (`eq:non-differentiable-set-origin`), omitting the second kink hyperplane $\{(\varepsilon, w) : \varepsilon = 0 \land \langle q, w\rangle = 0\}$. Along $\{(\varepsilon, w) : \varepsilon = 0 \land \langle q, w\rangle = 0 \land \langle p, w\rangle > 0\}$ with $c_2 > 0$, the zero-temperature objective $L_0$ has a slope kink and $T_0$ has a jump discontinuity of size $\eta c_2 q \neq 0$.
- **Formal counterexamples**: `Papers.arxiv_2406_05033.erratum_2d_second_kick_kink_nondiff` and `Papers.arxiv_2406_05033.erratum_2d_second_kick_kink_paper_witness` in [ErrataPerturbed.lean](Papers/arxiv_2406_05033/ErrataPerturbed.lean), showing that neither differentiability of $L_0$ nor continuity of `gdStep L₀ η` holds at points on $\{\langle q, w\rangle = 0\}$ even where $\langle p, w\rangle > 0$.
- **Formalization**: Exclude both kink hyperplanes via `twoDimOffKink p q := {r | ¬ (r.1 = 0 ∧ ⟪p, r.2⟫_ℝ = 0) ∧ ¬ (r.1 = 0 ∧ ⟪q, r.2⟫_ℝ = 0)}` in [TwoDimStepSize.lean](Papers/arxiv_2406_05033/TwoDimStepSize.lean) and [TwoDimCycle.lean](Papers/arxiv_2406_05033/TwoDimCycle.lean) (`perturbed_T_differentiable_2d`). Every point along the base 2D cycle satisfies $\langle p, w\rangle \neq 0$ and $\langle q, w\rangle \neq 0$, so `twoDimOffKink p q` remains an open neighborhood of the entire unperturbed orbit.

---

### 3. `C^1` Smoothness of `η_ε` and `T_ε` at `ε = 0` Under `IndividualLossAssumption` Alone

- **Source location**: `sections/appendix/app-1d-proofs.tex:536–560` and `sections/appendix/app-2d-proofs.tex:432–505` (`\label{lemma:perturbed-stepsize-2d}`, `arXiv:2406.05033v3`).
- **Note**: In `app-1d-proofs.tex:552–557` and `app-2d-proofs.tex:486–505`, the proofs claim that $\eta_\varepsilon$ is $C^1$ at $\varepsilon = 0$ under `assmpt:individual-loss` (`setup.tex:27–39`), which assumes only $\varepsilon^{-2} \ell''(\varepsilon^{-1}) \to 0$ as $\varepsilon \to 0$ and places no tail decay assumption on $\ell'''$. Under `IndividualLossAssumption` alone, $\eta_\varepsilon$ is continuous everywhere and $C^1$ for $\varepsilon \neq 0$ in a neighborhood of $0$, and $\partial_w T_\varepsilon(w)$ is jointly continuous off the kink set, which is already sufficient for the Banach implicit function theorem used in `thm:1d-convergence-to-cycle` and `thm:2d-convergence-to-cycle`. However, $\varepsilon \mapsto \eta_\varepsilon$ and $(\varepsilon, w) \mapsto T_\varepsilon(w)$ need not be $C^1$ at $\varepsilon = 0$ without additional decay on $\ell'''$.
- **Formal counterexample**: `Papers.arxiv_2406_05033.erratum_stepsize_not_contDiffAt_zero` in [ErrataPerturbed.lean](Papers/arxiv_2406_05033/ErrataPerturbed.lean), using `spikeCurvatureLoss` (whose second derivative integrates $t^3 / (1 + t^4 + t^{16} \sin^2 t)$ so that `spikeCurvatureLoss_assumption : IndividualLossAssumption spikeCurvatureLoss` holds while $|z|^{5/2} \ell'''(z)$ is unbounded along $z_k = -(k + 1)\pi$). On the concrete 3-point dataset `oneDimCountsDataset 1 2` with $\gamma = 3/2$, the step size $\eta_\varepsilon$ is continuous at $\varepsilon = 0$ yet fails `ContDiffAt ℝ 1 ηFn 0`, and $\psi$ fails `ContDiffOn ℝ 1 ψ {p | p ≠ (0, 0)}`.
- **Adjusted formulation & verification**:
  - For canonical losses: `logisticLoss_tendsto_rpow_deriv3_atBot` and `squareplusLoss_tendsto_rpow_deriv3_atBot` in [ErrataPerturbed.lean](Papers/arxiv_2406_05033/ErrataPerturbed.lean) establish $|z|^{5/2} \ell'''(z) \to 0$ as $z \to -\infty$ unconditionally.
  - Sharp $C^1$ statements: `perturbed_T_contDiffOn_of_deriv3_decay` ([OneDimCycle.lean](Papers/arxiv_2406_05033/OneDimCycle.lean)) proves joint $C^1$ smoothness at $\varepsilon = 0$ under $|z|^{5/2} \ell'''(z) \to 0$. In 2D (`app-2d-proofs.tex:468–505`), $\eta_\varepsilon = \gamma / \lambda_{\max}(\nabla^2 L_\varepsilon(w^*_\varepsilon))$ also requires distinct Hessian eigenvalues ($\mathrm{disc}(\varepsilon) := (H_{00} - H_{11})^2 + 4 H_{01}^2 \neq 0$) at $\varepsilon \neq 0$ so `Real.sqrt` stays $C^1$, whereas the source only guarantees $H_{11}(w^*) < H_{00}(w^*)$ at $\varepsilon = 0$ via $(m_1, n_1)$-scaling (allowing eigenvalue crossings at $\varepsilon \neq 0$ outside a neighborhood of $0$ for general $(x, y, p, q, c_1, c_2)$): `perturbedStepSize2D_contDiffAt_zero_of_deriv3_decay` proves $C^1$ at $\varepsilon = 0$ under $|z|^{5/2} \ell'''(z) \to 0$ and `H(w*)₁₁ < H(w*)₀₀`, while `perturbedStepSize2D_contDiff_of_deriv3_decay` ([TwoDimStepSize.lean](Papers/arxiv_2406_05033/TwoDimStepSize.lean)) proves global `ContDiff ℝ 1` on $\mathbb{R}$ under $|z|^{5/2} \ell'''(z) \to 0$ and global separation $(H_\varepsilon)_{11}(w^*_\varepsilon) < (H_\varepsilon)_{00}(w^*_\varepsilon)$.
  - Unconditional cycle theorems: `perturbed_T_regularity` ([OneDimCycle.lean](Papers/arxiv_2406_05033/OneDimCycle.lean)), `perturbed_stepsize_2d` ([TwoDimStepSize.lean](Papers/arxiv_2406_05033/TwoDimStepSize.lean), including `ContDiffOn ℝ 1` on both `ball 0 δ \ {0}` and `{ε | ε ≠ 0 ∧ disc ε ≠ 0}`), and `perturbed_T_differentiable_2d` ([TwoDimCycle.lean](Papers/arxiv_2406_05033/TwoDimCycle.lean)) isolate the unconditional continuity and spatial $C^1$ Jacobian properties needed to prove `one_dim_convergence_to_cycle` and `two_dim_convergence_to_cycle` under `IndividualLossAssumption` alone.

---

### Minor Formalization and Typographical Notes

- **Finite minimizer vs. zero feature samples (`setup.tex:16–18`, `1d-case.tex:20`)**: Every dataset with $n > 0$ attaining a finite global minimizer is non-separable (`isNonSeparable1D_of_isMinOn`, `isNonSeparable_of_isMinOn` in [ErrataPerturbed.lean](Papers/arxiv_2406_05033/ErrataPerturbed.lean)). Conversely, `exists_zero_sample_separable_without_minimizer` shows via `x = ![1, 0]`, `y = ![1, 1]` that `IsNonSeparable1D` plus `∃ i, x i ≠ 0` can fail to admit a finite minimizer when one sample has zero feature; our theorems therefore include `IsMinOn ... Set.univ wstar` explicitly.
- **Minor display typos** (none affecting theorem validity):
  - `sections/higher-dimensions.tex:52`: displays $\eta = \gamma / \dots = \eta$ instead of $\dots = \eta_b$ (`η_b`).
  - `sections/appendix/app-1d-proofs.tex:217`: writes $\lvert 1 - \eta_0 \ell_0''(\tilde w_t)\rvert < \lvert 1 - \gamma\rvert \le 1$; when $\gamma \in (1, 2]$ and $0 < \ell_0''(\tilde w_t) < \ell_0''(w^*)$, the factor lies in $(1 - \gamma, 1)$, so its absolute value is $< 1$ (though not necessarily $< \lvert 1 - \gamma\rvert = \gamma - 1$).
  - `sections/appendix/app-1d-proofs.tex:451`: the product-rule coefficients for $\partial^2_\varepsilon \rho$ at $\varepsilon \neq 0$ omit factors of $2$ in the $\ell'$ and $\ell''$ terms.
  - `sections/appendix/app-2d-proofs.tex:178`: writes $\lvert \lambda_i(J_w T_0^k(w_0))\rvert < (1 - \gamma)^k < 1$; the true unit-circle bound needed in the implicit-function-theorem step is $< 1$.
  - `sections/appendix/app-misc.tex:49`: writes $\sqrt{(z/\varepsilon^2) + 4}$ instead of $\sqrt{(\varepsilon^{-2})^2 + 4}$ (matching line 43).
  - `sections/appendix/app-toy-derivations.tex:96`: writes `\arctan(u)` where `\mathrm{artanh}(u)` is meant (matching lines 66 and 98).

## Source & Attribution

- **Title**: *Gradient Descent on Logistic Regression with Non-Separable Data and Large Step Sizes*
- **Author(s)**: Si Yi Meng, Antonio Orvieto, Daniel Yiming Cao, Christopher De Sa
- **Copyright**: Copyright © 2026 Si Yi Meng, Antonio Orvieto, Daniel Yiming Cao, Christopher De Sa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.05033 (`arXiv:2406.05033v3`); arXiv `cs.LG`, `math.OC` (2026).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

Every Lean declaration lives inside `namespace Papers.arxiv_2406_05033`, exported from [Papers/arxiv_2406_05033.lean](Papers/arxiv_2406_05033/) across 16 leaf modules:

| Module | Scope & Key Declarations |
|:--- |:--- |
| [Setup.lean](Papers/arxiv_2406_05033/Setup.lean) | `IndividualLossAssumption` (`assmpt:individual-loss`), `classificationLoss`, `classificationLoss1D`, `IsBinaryLabels`, `IsNonSeparable`, `IsNonSeparable1D`, `IsFullRankFeatures`, `gdStep`, `gdIterate`, `gdStep1D`, `gdIterate1D`, `ConvergesToCycle`, `symmHessianMatrix`, `maxHessianEig`, `IndividualLossAssumption.tendsto_relu_limit` (`cor:limit-is-relu`). |
| [Losses.lean](Papers/arxiv_2406_05033/Losses.lean) | `logisticLoss`, `logisticLoss_assumption`, `squareplusLoss`, `squareplusLoss_assumption`, and `nonSeparable1D_logistic_witness` (`sec:assumptions-on-ell-verification`). |
| [CitedAnalysis.lean](Papers/arxiv_2406_05033/CitedAnalysis.lean) | `implicit_function_theorem`, `implicit_function_theorem_banach`, `continuous_implicit_function_banach` (`thm:implicit-function-theorem`), `horizonFun` (`defn:horizon-functions`), `horizonFun_tendsto_eq_sSup` (`thm:horizon-functions`), `existsUnique_isMinOn_of_horizonFun_pos`, `continuousOn_argmin_interior` (`cor:continuity-of-argmin`). |
| [OneDim.lean](Papers/arxiv_2406_05033/OneDim.lean) | 1D convexity/calculus API, `classificationLoss1D_convex_minimizer`, `oneDimConvergenceThreshold`, and `one_dim_convergence` (`thm:1d-convergence`). |
| [ToyDataset.lean](Papers/arxiv_2406_05033/ToyDataset.lean) | Logistic gradient/Hessian/strict convexity/smoothness (`logisticLoss_gradient`, `logisticLoss_symmHessianMatrix`, `logisticLoss_hessian_posDef_of_fullRank`, `logisticLoss_sum_strictConvex_of_fullRank`, `logisticLoss_strictConvex_of_fullRank`, `logisticLoss_maxHessianEig_zero_bound`), rank-one toy dataset (`toyDatasetX`, `toyDatasetY`, `toyDataset_nonSeparable`, `toyDataset_isMinOn_iff`, `toyDataset_sharpness_and_smoothness`), probability-space update (`probCoord`, `probCoord_gdStep_general`, `toyDataset_probCoord_gdStep`), and period-2 oscillation (`toyTwoMap`, `oscillationRatio`, `two_examples_oscillation`, `exists_two_examples_oscillation`, `prop:two-examples-oscillation`). |
| [Errata.lean](Papers/arxiv_2406_05033/Errata.lean) | 2D vector helpers (`vec2`, `inner_vec2`), counterexample `erratum_2d_orthogonal_p_nondiff` for `p = (w₂*, -w₁*)ᵀ`, and tilted normal repair `tilted_normal_separates_ray`. |
| [OneDimPerturbed.lean](Papers/arxiv_2406_05033/OneDimPerturbed.lean) | `oneDimCountsDataset`, `one_dim_cross_over` (`lemma:cross-over`), `one_dim_extending_gd_trajectory` (`lemma:extending-gd-trajectory`), `ellEps1D`, `ellEpsDerivW`, `ellEpsDerivEps`, `ellEpsDerivWW`, `ellEpsDerivEpsW`, `ellEpsDerivEpsEps`, and `ell_eps_cont_diff` (`lemma:ell-eps-cont-diff`). |
| [ErrataPerturbed.lean](Papers/arxiv_2406_05033/ErrataPerturbed.lean) | Finite-minimizer/non-separability bridges (`isNonSeparable1D_of_isMinOn`, `isNonSeparable_of_isMinOn`, `exists_zero_sample_separable_without_minimizer`), 2D second-kick nondifferentiability counterexample (`erratum_2d_second_kick_kink_nondiff`, `erratum_2d_second_kick_kink_paper_witness`), canonical tail decay (`logisticLoss_tendsto_rpow_deriv3_atBot`, `squareplusLoss_tendsto_rpow_deriv3_atBot`), and `spikeCurvatureLoss` / `erratum_stepsize_not_contDiffAt_zero`. |
| [TwoDimAxis.lean](Papers/arxiv_2406_05033/TwoDimAxis.lean) | Decoupled axis-aligned 2D dataset (`twoDimAxisDataset`, `twoDimCoordLoss`), `two_dim_cross_over_strong`, `two_dim_cross_over` (`lemma:cross-over-2d`), and `two_dim_extending_gd_trajectory` (`lemma:extending-gd-trajectory-2d`). |
| [TwoDimPerturbed.lean](Papers/arxiv_2406_05033/TwoDimPerturbed.lean) | `ellEps2D`, `ellEpsHessScale`, `ellEps2D_du`, `ellEps2D_de`, `ellEps2D_dee`, `ellEps2D_hasGradientAt`, `ellEps2D_de_hasGradientAt`, `ellEps2D_de_grad_continuousOn`, `ellEps2D_symmHessianMatrix_eq`, and `ell_eps_cont_diff_2d` (`lemma:ell-eps-cont-diff-2d`). |
| [OneDimCycle.lean](Papers/arxiv_2406_05033/OneDimCycle.lean) | `perturbedLoss1D`, `perturbedMinimizer1D`, `continuous_perturbation_wstar_epsilon` (`lemma:continuous-perturbation-wstar-epsilon`), `perturbedStepSize1D`, `perturbedGDMap1D`, `perturbed_T_regularity`, `perturbed_T_contDiffOn_of_deriv3_decay` (`lemma:perturbed-T-differentiable`), and `one_dim_convergence_to_cycle` (`thm:1d-convergence-to-cycle`). |
| [TwoDimStepSize.lean](Papers/arxiv_2406_05033/TwoDimStepSize.lean) | `twoDimOffKink`, `perturbedLoss2D`, `classificationLoss_strictConvex_of_fullRank`, `perturbedLoss2D_strictConvex`, `perturbedMinimizer2D`, `continuous_perturbation_wstar_epsilon_2d` (`lemma:continuous-perturbation-wstar-epsilon-2d`), `eigenvalues₀_zero_symm_fin2`, `perturbedStepSize2D`, `perturbed_stepsize_2d`, `perturbedStepSize2D_contDiffAt_zero_of_deriv3_decay`, and `perturbedStepSize2D_contDiff_of_deriv3_decay` (`lemma:perturbed-stepsize-2d`). |
| [TwoDimCycle.lean](Papers/arxiv_2406_05033/TwoDimCycle.lean) | `perturbedGDMap2D`, `perturbedGDJacobian2D`, `perturbed_T_differentiable_2d` (`lemma:perturbed-T-differentiable-2d`), and `two_dim_convergence_to_cycle` (`thm:2d-convergence-to-cycle`). |
| [EoSWitness.lean](Papers/arxiv_2406_05033/EoSWitness.lean) | `exists_1d_cycle_from_crossover` and `exists_logistic_1d_eos_cycle`: explicit 1D non-separable logistic regression cycle at `γ = 39 / 20` whose peak curvature exceeds `(2 / γ) * L''(w*)`. |
| [HigherDimStack.lean](Papers/arxiv_2406_05033/HigherDimStack.lean) | Spectral helpers and Kronecker stacking `stack1DFeatures` (`I_d ⊗ x'`) / `stack1DLabels` (`1_d ⊗ y'`) decoupling loss, Hessian eigenvalue, and GD trajectories. |
| [HigherDim.lean](Papers/arxiv_2406_05033/HigherDim.lean) | `embed2DVec`, `higher_dim_convergence_to_cycle` (`cor:lift-from-2d`, `d > 2`, `γ ∈ (0, 2]`), `cyclic_permutation_eos_violation`, and `exists_logistic_eos_violation`. |

## Source Correspondence

| Source Label | Section / Appendix | Formalization |
|:--- |:--- |:--- |
| `\label{assmpt:individual-loss}` | `setup.tex:27–39` | `IndividualLossAssumption` (`Setup.lean`) |
| `\label{cor:limit-is-relu}` | `setup.tex:55–59`, `app-misc.tex:52–65` | `IndividualLossAssumption.tendsto_relu_limit` (`Setup.lean`) |
| `sec:assumptions-on-ell-verification` | `app-misc.tex:5–50` | `logisticLoss_assumption`, `squareplusLoss_assumption` (`Losses.lean`) |
| `\label{fact:logreg-strict-cvx}` | `bifurcation.tex:7`, `app-misc.tex:67–85` | `logisticLoss_hessian_posDef_of_fullRank`, `logisticLoss_sum_strictConvex_of_fullRank`, `logisticLoss_strictConvex_of_fullRank` (`ToyDataset.lean`) |
| `\label{thm:implicit-function-theorem}` | `app-misc.tex:92–107` | `implicit_function_theorem` (`CitedAnalysis.lean`) |
| `\label{defn:horizon-functions}` | `app-misc.tex:114–122` | `horizonFun` (`CitedAnalysis.lean`) |
| `\label{thm:horizon-functions}` | `app-misc.tex:124–134` | `horizonFun_tendsto_eq_sSup` (`CitedAnalysis.lean`) |
| `\label{cor:continuity-of-argmin}` | `app-misc.tex:136–143` | `existsUnique_isMinOn_of_horizonFun_pos`, `continuousOn_argmin_interior` (`CitedAnalysis.lean`) |
| Toy derivations & `\label{prop:two-examples-oscillation}` | `bifurcation.tex:70–156`, `app-toy-derivations.tex:1–100` | `logisticLoss_*`, `toyDataset_*`, `probCoord_gdStep_general`, `two_examples_oscillation` (`ToyDataset.lean`) |
| `\label{thm:1d-convergence}` | `1d-case.tex:16–28`, `app-1d-proofs.tex:18–105` | `oneDimConvergenceThreshold`, `one_dim_convergence` (`OneDim.lean`) |
| `\label{lemma:cross-over}` | `app-1d-proofs.tex:276–355` | `one_dim_cross_over` (`OneDimPerturbed.lean`) |
| `\label{lemma:extending-gd-trajectory}` | `app-1d-proofs.tex:358–371` | `one_dim_extending_gd_trajectory` (`OneDimPerturbed.lean`) |
| `\label{lemma:ell-eps-cont-diff}` | `app-1d-proofs.tex:373–483` | `ellEps1D`, `ell_eps_cont_diff` (`OneDimPerturbed.lean`) |
| `\label{lemma:continuous-perturbation-wstar-epsilon}` | `app-1d-proofs.tex:485–534` | `continuous_perturbation_wstar_epsilon` (`OneDimCycle.lean`) |
| `\label{lemma:perturbed-T-differentiable}` | `app-1d-proofs.tex:536–560` | `perturbed_T_regularity`, `perturbed_T_contDiffOn_of_deriv3_decay` (`OneDimCycle.lean`; Note 3 in `ErrataPerturbed.lean`) |
| `\label{thm:1d-convergence-to-cycle}` | `1d-case.tex:41–50`, `app-1d-proofs.tex:110–274` | `one_dim_convergence_to_cycle` (`OneDimCycle.lean`) |
| `\label{lemma:cross-over-2d}` | `app-2d-proofs.tex:229–310` | `two_dim_cross_over` (`TwoDimAxis.lean`) |
| `\label{lemma:extending-gd-trajectory-2d}` | `app-2d-proofs.tex:313–327` | `two_dim_extending_gd_trajectory` (`TwoDimAxis.lean`) |
| `\label{lemma:ell-eps-cont-diff-2d}` | `app-2d-proofs.tex:330–389` | `ellEps2D`, `ellEps2D_de_hasGradientAt`, `ell_eps_cont_diff_2d` (`TwoDimPerturbed.lean`) |
| `\label{lemma:continuous-perturbation-wstar-epsilon-2d}` | `app-2d-proofs.tex:391–430` | `continuous_perturbation_wstar_epsilon_2d` (`TwoDimStepSize.lean`) |
| `\label{lemma:perturbed-stepsize-2d}` | `app-2d-proofs.tex:432–505` | `perturbed_stepsize_2d`, `perturbedStepSize2D_contDiffAt_zero_of_deriv3_decay`, `perturbedStepSize2D_contDiff_of_deriv3_decay` (`TwoDimStepSize.lean`; Note 3 in `ErrataPerturbed.lean`) |
| `\label{lemma:perturbed-T-differentiable-2d}` | `app-2d-proofs.tex:508–529` | `perturbed_T_differentiable_2d` (`TwoDimCycle.lean`; Note 2 in `ErrataPerturbed.lean`) |
| `\label{thm:2d-convergence-to-cycle}` | `higher-dimensions.tex:17–26`, `app-2d-proofs.tex:7–227` | `two_dim_convergence_to_cycle` (`TwoDimCycle.lean`; Note 1 in `Errata.lean`) |
| `\label{cor:lift-from-2d}` | `higher-dimensions.tex:121–166` | `higher_dim_convergence_to_cycle` (`HigherDim.lean`) |
| EoS violation | `higher-dimensions.tex:169–194`, `app-discussion.tex:36–58` | `cyclic_permutation_eos_violation`, `exists_logistic_eos_violation` (`EoSWitness.lean`, `HigherDimStack.lean`, `HigherDim.lean`) |
