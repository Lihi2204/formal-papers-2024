# Windowing Regularization Techniques for Unsteady Aerodynamic Shape Optimization

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, convergence theorems, sensitivity estimates, and discrete adjoint KKT framework of *Windowing Regularization Techniques for Unsteady Aerodynamic Shape Optimization* (`arXiv:2412.00604`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record three mathematical statement discrepancies identified in the compiled LaTeX source of Steffen Schotthöfer, Beckett Y. Zhou, Tim Albring, and Nicolas R. Gauger, *Windowing Regularization Techniques for Unsteady Aerodynamic Shape Optimization* (`arXiv:2412.00604v1`, submitted 2024-11-30; DOI `10.2514/1.J059983`), together with explicit counterexamples formalized in Lean 4.

### 1. Missing Piecewise Interior Smoothness Hypothesis in Theorem 1 (Section 2)

- **Source statement**: Section 2 (Eq. (8)) defines a windowing function of regularity $l$ solely by $w \in C^l(\mathbb{R}, \mathbb{R})$, $w(s) = 0$ for $s \notin (0, 1)$, and $\int_0^1 w(s)\,\mathrm{d}s = 1$. Theorem 1 (Section 2, Eqs. (11)–(13)) states that for any such $w \in C^l(\mathbb{R}, \mathbb{R})$, $|J_w(\sigma, M) - J(\sigma)| \le \|h\|_\infty \mathcal{O}(k^{-p})$ where $p = l + 1$ for even $l \ge 0$ and $p = l + 2$ for odd $l > 0$ (in particular $p = 1$ for $l = 0$ and $p = 3$ for $l = 1$).
- **Note**: Global $C^l(\mathbb{R}, \mathbb{R})$ regularity alone does not imply that $w^{(l)}$ is of bounded variation or piecewise $C^2$ on $[0, 1]$ (which is needed for the final one or two integrations by parts in Krakos et al., *AIAA Journal* 2012). Without piecewise $C^{l+2}$ regularity on $[0, 1]$, the decay rate $k^{-p}$ fails even for the smooth $1$-periodic observable $g(t) = \cos(2\pi t)$ with $T = 1$:
  - **Case $l = 0$ ($p = 1$)**: Defining $w_0(s) = c_0^{-1} \sum_{j=0}^\infty (j + 2)^{-2} (1 - \cos(2\pi \cdot 2^{j+2} s))$ on $(0, 1)$ and $0$ otherwise (`lacunaryC0Window`), we have $w_0 \in C^0(\mathbb{R}, \mathbb{R})$, $w_0(s) = 0$ outside $(0, 1)$, and $\int_0^1 w_0(s)\,\mathrm{d}s = 1$ (`isSmoothWindow_lacunaryC0Window`), yet along $M_m = 2^{m+2}$ periods,
    $$|J_{w_0}(2^{m+2}) - J| = \frac{1}{2 c_0 (m + 2)^2} \ne \mathcal{O}(2^{-(m+2)})$$
    (`windowedAverage_lacunaryC0Window_cos`, `not_bigO_inv_k_lacunaryC0Window`).
  - **Case $l = 1$ ($p = 3$)**: Defining $w_1(s) = c_1^{-1} \sum_{j=0}^\infty (2\pi \cdot 2^{j+2} (j + 2)^2)^{-1} (1 - \cos(2\pi \cdot 2^{j+2} s))$ on $(0, 1)$ and $0$ otherwise (`lacunaryC1Window`), we have $w_1 \in C^1(\mathbb{R}, \mathbb{R})$, $w_1(s) = 0$ outside $(0, 1)$, and $\int_0^1 w_1(s)\,\mathrm{d}s = 1$ (`isSmoothWindow_lacunaryC1Window`), yet along $M_m = 2^{m+2}$ periods,
    $$|J_{w_1}(2^{m+2}) - J| = \frac{1}{4\pi c_1 \cdot 2^{m+2} (m + 2)^2} \ne \mathcal{O}(2^{-3(m+2)})$$
    (`windowedAverage_lacunaryC1Window_cos`, `not_bigO_inv_k_cube_lacunaryC1Window`).
- **Formalization resolution**: In `ConvergenceRates.lean` (`windowedAverage_sub_periodAverage_le`, `windowedAverage_sub_periodAverage_int_le`) and `SensitivityConvergence.lean` (`windowedSensitivity_sub_periodSensitivity_vec_le`, `windowedSensitivity_sub_periodSensitivity_le`, `hasGradientAt_windowedAverage_sub_hasGradientAt_periodAverage_l1_le`), Theorem 1 for $l \ge 0$ is formalized in full generality under the standard piecewise interior smoothness hypothesis (`PiecewiseContDiffOn (l + 2) w`), which covers all piecewise-$C^{l+2}$ windows as well as all concrete polynomial, trigonometric, and bump windows used in the paper (`hannWindow`, `hannSquareWindow`, `bumpWindow`), with a uniform constant $C_{l,w} > 0$ depending only on $l$ and $w$. For $l = -1$ ($p = 1$), Theorem 1 is likewise proved for the general class of normalized bounded-variation and piecewise-$C^1$ windows (`BoundedVariationOn w (Icc 0 1)` and `PiecewiseContDiffOn 1 w` in `windowedAverage_sub_periodAverage_bv_le`, `windowedAverage_sub_periodAverage_piecewiseC1_le`, `windowedSensitivity_sub_periodSensitivity_bv_le`, `windowedSensitivity_sub_periodSensitivity_piecewiseC1_le`, and `periodIndependent_sensitivity_bv_rate`), in addition to the multidimensional parameter vector $\sigma \in \mathbb{R}^{n_d}$ formulation of Eq. (12) with the exact $\ell_1$-norm period-drift factor $\|\frac{1}{T}\frac{\mathrm{d}T}{\mathrm{d}\sigma}\|_1$ (`hasGradientAt_windowedAverage_sub_hasGradientAt_periodAverage_l1_le`).

### 2. Super-Polynomial vs. Exponential Convergence for $C^\infty$ Windows (Theorem 1 and Section 4.1)

- **Source statement**: Theorem 1 (Section 2) states: *"For $f \in C^\infty(\mathbb{R}, \mathbb{R})$, we get an exponential rate of convergence"*, and Section 4.1 writes *"exponential rate of convergence"* for the $C^\infty$ Bump window $w_{\mathrm{bmp}}$.
- **Note**: Because any windowing function $w$ vanishes identically outside $(0, 1)$ while satisfying $\int_0^1 w(s)\,\mathrm{d}s = 1$, $w$ is compactly supported and nonzero, hence cannot extend holomorphically to any neighborhood of the real axis. By Paley–Wiener Fourier decay, if there existed constants $C > 0$ and $\alpha > 0$ such that $|J_w(M) - J| \le C e^{-\alpha M}$ for all smooth $1$-periodic observables $g$ with $\|g\|_\infty \le 1$ and all $M \ge 1$, then the Fourier series of $w$ on $[0, 2]$ would converge uniformly on a horizontal strip $\{z \in \mathbb{C} : |\operatorname{Im} z| < \alpha / (2\pi)\}$ and vanish identically on $[1, 2]$, forcing $w \equiv 0$ by the identity theorem and contradicting $\int_0^1 w(s)\,\mathrm{d}s = 1$.
- **Lean counterexample & resolution**: Formalized in `ErrataCounterexamples.lean` for every $C^1$ windowing function (`no_exponential_convergence_for_smooth_window`) and specifically for `bumpWindow` (`no_exponential_convergence_bumpWindow`). In `ConvergenceRates.lean` (`windowedAverage_sub_periodAverage_superpolynomial`, `windowedAverage_sub_periodAverage_bumpWindow_isBigO`) and `SensitivityConvergence.lean` (`windowedSensitivity_superpolynomial`), the $C^\infty$ rate is formalized as super-polynomial convergence $\mathcal{O}(k^{-m})$ for every finite order $m \in \mathbb{N}$ with uniform constant $C_{w,m} > 0$.

### 3. Continuity Classification of the Square Window (Section 4.1 vs. Section 2)

- **Source statement**: Section 2 notes that $w_{\mathrm{sq}} = \mathbf{1}_{(0,1)}$ is a piecewise continuous ($C^{-1}$) window, whereas Section 4.1 writes *"${w_{sq} \in C^0 \Rightarrow p = 1}$ and ${p_s = 0}$"*.
- **Note**: The characteristic function $w_{\mathrm{sq}} = \mathbf{1}_{(0,1)}$ has jump discontinuities at $s = 0$ and $s = 1$ and therefore does not lie in $C^0(\mathbb{R}, \mathbb{R})$, though it is piecewise $C^1$ and of bounded variation on $[0, 1]$ and yields convergence order $p = 1$ for $J_{w_{\mathrm{sq}}}$.
- **Lean witness & resolution**: Formalized in `WindowingDefs.lean` via `not_continuous_squareWindow`, `piecewiseContDiffOn_squareWindow`, and `boundedVariationOn_squareWindow`, and in `ConvergenceRates.lean` via `windowedAverage_sub_periodAverage_squareWindow_le`, `windowedAverage_sub_periodAverage_piecewiseC1_le`, and `windowedAverage_sub_periodAverage_bv_le`.

## Source & Attribution

- **Title**: *Windowing Regularization Techniques for Unsteady Aerodynamic Shape Optimization*
- **Author(s)**: Steffen Schotthöfer, Beckett Y. Zhou, Tim Albring, Nicolas R. Gauger
- **Copyright**: Copyright © 2024 Steffen Schotthöfer, Beckett Y. Zhou, Tim Albring, Nicolas R. Gauger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.00604 (`arXiv:2412.00604v1`, submitted 2024-11-30); DOI: https://doi.org/10.2514/1.J059983; Published (`math.NA`, DOI `10.2514/1.J059983`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

All formalizable analytical definitions, statements, and proofs from `arXiv:2412.00604v1` (Sections 2, 3, 4.1, and 5.1) are formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2412_00604`, building directly on canonical `Mathlib` and `PaperLib` carriers (`Dynamics.expBumpWeight`, `LinearMultistep.bdf2`, `ContDiff`, `BoundedVariationOn`, `intervalIntegral`, `InnerProductSpace`, `EuclideanSpace`, `PiLp`, and `ContractingWith`).

- **Scope boundary**: Every mathematical theorem, convergence rate, sensitivity bound, discrete Lagrangian/KKT derivation, and source-discrepancy counterexample in Sections 2, 3, 4.1, and 5.1 is formalized and proved. The SU2 finite-volume URANS simulations on the NACA0012 and NACA64A010 airfoils and the SLSQP numerical optimization trajectories in Sections 4 and 5 are empirical computational fluid dynamics experiments and are outside the formalized analytical theorems.

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2412_00604/WindowingDefs.lean` | Normalized window predicates (`IsWindowFunction`, `IsSmoothWindow`), piecewise interior smoothness (`PiecewiseContDiffOn`) and bounded-variation embedding, endpoint derivative vanishing, $C^l$ zero-extension regularity, the four concrete windows (`squareWindow`, `hannWindow`, `hannSquareWindow`, `bumpWindow`), and unit-period rescaling identities. |
| `Papers/arxiv_2412_00604/ConvergenceRates.lean` | Iterated zero-mean periodic antiderivatives in Banach spaces, rescaled integration-by-parts and bounded-variation bounds, Theorem 1 objective convergence for piecewise-$C^{l+2}$ and bounded-variation / piecewise-$C^1$ windows (`windowedAverage_sub_periodAverage_le`, `windowedAverage_sub_periodAverage_bv_le`, `windowedAverage_sub_periodAverage_piecewiseC1_le`, `windowedAverage_sub_periodAverage_int_le`, `windowedAverage_sub_periodAverage_isBigO`), super-polynomial $C^\infty$ convergence, and concrete rates for Square ($p = 1$), Hann ($p = 3$), Hann-Square ($p = 5$), and Bump ($p = \infty$) windows. |
| `Papers/arxiv_2412_00604/SensitivityConvergence.lean` | Chain-rule differentiation of parameter-dependent limit cycles (scalar and Hilbert-space `Param`), non-commutativity of $\mathrm{d}/\mathrm{d}\sigma$ and period averaging, Theorem 1 sensitivity convergence in Banach spaces and multidimensional $\sigma \in \mathbb{R}^{n_d}$ with $\ell_1$-norm period drift (`windowedSensitivity_sub_periodSensitivity_vec_le`, `windowedSensitivity_sub_periodSensitivity_le`, `windowedSensitivity_sub_periodSensitivity_bv_le`, `windowedSensitivity_sub_periodSensitivity_piecewiseC1_le`, `hasDerivAt_windowedAverage_sub_hasDerivAt_periodAverage_le`, `hasGradientAt_windowedAverage_sub_hasGradientAt_periodAverage_le`, `hasGradientAt_windowedAverage_sub_hasGradientAt_periodAverage_l1_le`), Square-window non-convergence when $T'(\sigma) \ne 0$, and Section 5.1 period-independent convergence upgrade when $T'(\sigma) = 0$ (`periodIndependent_sensitivity_rate`, `periodIndependent_sensitivity_bv_rate`). |
| `Papers/arxiv_2412_00604/ErrataCounterexamples.lean` | Lacunary cosine-series counterexamples (`lacunaryC0Window`, `lacunaryC1Window`) showing the necessity of piecewise higher regularity in Theorem 1, and a Paley–Wiener proof refuting exponential convergence $\mathcal{O}(e^{-\alpha M})$ for compactly supported smooth windows. |
| `Papers/arxiv_2412_00604/DiscreteAdjoint.lean` | Section 3 BDF2 residual equivalence with `LinearMultistep.bdf2`, linearized dual-time Banach contraction, discrete Lagrangian KKT adjoint equivalence, backward-in-time adjoint contraction and unique solvability, state-sensitivity elimination in the design gradient, and a concrete verification on `EuclideanSpace ℝ (Fin 2)`. |

## Source-to-Lean Correspondence

| Source Reference (`arXiv:2412.00604v1`) | Lean Declaration(s) |
|:--- |:--- |
| Section 2, Eq. (3) | `periodAverage`, `periodAverage_eq_shifted`, `periodAverage_eq_of_periodic` |
| Section 2, Eq. (4) | `unwindowedAverage` |
| Section 2, Eq. (5) | `hasDerivAt_limitCycleOutput`, `hasDerivAt_periodAverage_limitCycle`, `hasGradientAt_limitCycleOutput`, `hasGradientAt_periodAverage_limitCycle`, `periodAverage_deriv_ne_integral_deriv_witness` |
| Section 2, Eqs. (7)–(8) | `IsWindowFunction`, `IsSmoothWindow`, `PiecewiseContDiffOn`, `squareWindow`, `windowedAverage`, `windowedAverageVec`, `windowedAverage_squareWindow_eq`, `windowedAverage_eq_unit_integral` |
| Section 2, Eq. (9) | `hasDerivAt_windowedAverage_limitCycle`, `hasGradientAt_windowedAverage_limitCycle` |
| Section 2, Eq. (10) | `periodRescaled`, `periodic_one_periodRescaled`, `periodAverage_eq_unit_integral`, `windowedAverage_eq_periodRescaled` |
| Section 2, Theorem 1, Eqs. (11), (13) | `windowConvergenceOrder`, `windowConvergenceOrderInt`, `IsPiecewiseWindowOrder`, `windowedAverage_sub_periodAverage_bv_le`, `windowedAverage_sub_periodAverage_piecewiseC1_le`, `windowedAverage_sub_periodAverage_bv_isBigO`, `windowedAverage_sub_periodAverage_le`, `windowedAverage_sub_periodAverage_int_le`, `windowedAverage_sub_periodAverage_isBigO`, `windowedAverage_sub_periodAverage_superpolynomial` |
| Section 2, Theorem 1, Eqs. (12)–(13) | `windowedSensitivity_sub_periodSensitivity_vec_le`, `windowedSensitivity_sub_periodSensitivity_le`, `windowedSensitivity_sub_periodSensitivity_bv_le`, `windowedSensitivity_sub_periodSensitivity_piecewiseC1_le`, `hasDerivAt_windowedAverage_sub_hasDerivAt_periodAverage_le`, `hasGradientAt_windowedAverage_sub_hasGradientAt_periodAverage_le`, `hasGradientAt_windowedAverage_sub_hasGradientAt_periodAverage_l1_le`, `windowedSensitivity_superpolynomial` |
| Section 2, Square-window sensitivity remark | `squareWindow_sensitivity_nonconvergence_witness`, `not_tendsto_squareWindow_sensitivity` |
| Section 3, Eq. (14) | `bdf2Residual`, `bdf2Residual_eq_bdf2`, `bdf2Residual_eq_zero_iff_bdf2`, `bdf2Residual_seq_eq_bdf2` |
| Section 3, Eqs. (16)–(20) | `dualTimeLinearizedMap`, `dualTimeLinearizedMap_eq`, `dualTimeLinearizedMap_fixedPoint_iff`, `pseudoTimeIterate`, `contractingWith_pseudoTime`, `tendsto_pseudoTimeIterate` |
| Section 3, Eqs. (21)–(22b) | `seedingWeight`, `discreteWindowedObjective`, `discreteWindowedObjective_eq_sum` |
| Section 3, Eq. (23) | `totalDesignGradient`, `totalDesignGradient_eq_sens` |
| Section 3, Eqs. (25), (27), (29) | `discreteLagrangian`, `discreteAdjointRHS`, `IsDiscreteAdjointSolution`, `gradient_discreteLagrangian_state`, `kktStationary_iff_isDiscreteAdjointSolution` |
| Section 3, Eqs. (30)–(31) | `adjointFixedPointStep`, `adjointFixedPointIterate`, `fderiv_adjointFixedPointStep`, `opNorm_adjoint_step_eq`, `contractingWith_adjointFixedPointStep`, `tendsto_adjointFixedPointIterate`, `exists_unique_isDiscreteAdjointSolution` |
| Section 3, Eq. (32) | `lagrangianDesignGradient`, `lagrangianDesignGradient_eq`, `totalDesignGradient_eq_design_eq` |
| Section 4.1, concrete window definitions and convergence rates | `squareWindow`, `hannWindow`, `hannSquareWindow`, `bumpWindow`, `windowedAverage_sub_periodAverage_squareWindow_le`, `windowedAverage_sub_periodAverage_hannWindow_isBigO`, `windowedAverage_sub_periodAverage_hannSquareWindow_isBigO`, `windowedAverage_sub_periodAverage_bumpWindow_isBigO`, `hannWindow_sensitivity_rate`, `hannSquareWindow_sensitivity_rate` |
| Section 5.1, period-independent sensitivity convergence | `limitCycleOutputDeriv_of_deriv_period_eq_zero`, `periodIndependent_sensitivity_rate`, `periodIndependent_sensitivity_bv_rate`, `squareWindow_sensitivity_rate_of_deriv_period_eq_zero` |
