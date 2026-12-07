# Optimal Regularity of Subsonic Steady-States Solution of Euler–Poisson Equations for Semiconductors with Sonic Boundary

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2409.00990v1` in `namespace Papers.arxiv_2409_00990`.

## Formalization Notes

None.

## Source & Attribution

- **Title**: *Optimal regularity of subsonic steady-states solution of Euler-Poisson equations for semiconductors with sonic boundary*
- **Author(s)**: Siying Li, Ming Mei, Kaijun Zhang, Guojing Zhang
- **Copyright**: Copyright © 2024 Siying Li, Ming Mei, Kaijun Zhang, Guojing Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.00990 (`arXiv:2409.00990v1`); arXiv math.AP (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Overview

Every formalizable definition, lemma, theorem, and remark of `arXiv:2409.00990v1` is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or conditional hypotheses:

1. **Stationary semiconductor Euler–Poisson model and weak formulations (`Section 1`)**:
   - Normalized 1-D unipolar isothermal Euler–Poisson equations on `[0, 1]` with relaxation time $\tau > 0$, doping profile $b \in L^\infty(0, 1)$ ($\underline{b} := \operatorname*{ess\,inf}_{(0,1)} b > 1$, $\bar{b} := \operatorname*{ess\,sup}_{(0,1)} b$), spatial reflection symmetry, and sonic boundary data $\rho(0) = \rho(1) = 1$.
   - Enthalpy-type potential transform $w = F(\rho) = \ln \rho + \frac{1}{2\rho^2}$, its global $C^1$ lift in the quadratic variable $\sigma = (\rho - 1)^2$, its inverse $f = F^{-1}$ on $[\frac{1}{2}, \infty)$, and weak formulations in $H_0^1(0, 1)$ and $H^1(0, 1)$.
2. **Existence, uniqueness, and degenerate elliptic comparison (`Lemma 1.1`, `Section 2`)**:
   - Regularized non-degenerate approximations via Schauder fixed point, uniform $H^1$ energy estimates, Arzelà–Ascoli compactness, and interior strict subsonicity ($\rho > 1$ on $(0, 1)$).
   - Degenerate elliptic comparison principle on arbitrary subintervals $[a, d]$ via logarithmic and fractional $H_0^1(a, d)$ truncations, proving uniqueness of sonic-subsonic pairs $(\rho, E) \in C^{1/2}[0, 1] \times H^1(0, 1)$ and the interior sine bound $1 + m \sin(\pi x) \le \rho(x) \le \bar{b}$ with $0 < m(\tau, \underline{b}) < \bar{b} - 1$.
3. **Optimal Hölder and Sobolev regularity (`Theorem 1.1`, `Section 2` & `Section 3`)**:
   - Positive regularity: $\rho \in C^{1/2}[0, 1] \cap W^{1,p}(0, 1)$ and $w \in C^{1, 1/2}[0, 1] \cap W^{2,p}(0, 1)$ for all $1 \le p < 2$, built from the weighted gradient estimate $(\rho - 1)^\alpha \rho_x \in L^2(0, 1)$ ($\alpha > 0$) and the sine lower barrier.
   - Optimality: $\rho \notin C^\nu[0, 1]$ and $w_x \notin C^\nu[0, 1]$ for every $\nu > \frac{1}{2}$, and $\rho \notin W^{1,\kappa}(0, 1)$ and $w \notin W^{2,\kappa}(0, 1)$ for every $\kappa \ge 2$ (including $\kappa = \infty$).
4. **Semiconductor relaxation-time effect on boundary singularities (`Lemmas 3.1–3.2`, `Theorem 1.1`)**:
   - At $x = 1$: $w_x(1) < 0$ for **every** $\tau > 0$, producing a two-sided $(1 - x)^{1/2}$ cusp for $\rho - 1$ and $-(1 - x)^{-1/2}$ blow-up for $\rho'$.
   - At $x = 0$: for $\tau \ge \tau_{\mathrm{large}}(\underline{b})$, $w_x(0) > 0$ and $\rho$ exhibits the symmetric $x^{1/2}$ / $x^{-1/2}$ singularity near $x = 0$; conversely, for $0 < \tau \le \tau_{\mathrm{small}}(\bar{b})$, comparison against $\bar{w}(x) = F(1 + \bar{b} x)$ yields $\rho(x) - 1 \le \bar{b} x$, $w_x(0) = 0$, and no $x^{1/2}$ lower singularity at $x = 0$.
5. **Higher regularity of strictly subsonic solutions (`Abstract`, `Remark 1.2`)**:
   - For subsonic boundary data $\rho(0) = \rho_L > 1$ and $\rho(1) = \rho_R > 1$, there exists a unique pure subsonic weak solution $\rho$, and every pure subsonic weak solution belongs to $W^{2,\infty}(0, 1) \hookrightarrow C^{1,1}[0, 1]$.

## Module & Source Correspondence

| Source Reference (`arXiv:2409.00990v1`) | Lean Module | Key Declarations (`Papers.arxiv_2409_00990`) |
|:--- |:--- |:--- |
| Section 1, `(1.2)`–`(1.10)`, Definition 1.1 | `Defs.lean` | `isothermalPressure`, `soundSpeed`, `IsSubsonicVelocity`, `IsSonicVelocity`, `IsSupersonicVelocity`, `IsClassicalSteadySystem`, `IsClassicalSteadySystem.reflect`, `dopingLower`, `dopingUpper`, `potentialF`, `potentialInv`, `IsInteriorSubsonicSolution`, `IsTransformedWeakSolution`, `IsSonicSubsonicPair`, `IsPureSubsonicSolution` |
| Section 2, `(2.1)`–`(2.5)`, `(1.8)` Hölder regularity | `HolderRegularity.lean` | `IsInteriorSubsonicSolution.le_dopingUpper`, `IsInteriorSubsonicSolution.transformedPotential_bounds`, `IsInteriorSubsonicSolution.energy_estimate`, `electricFieldFun`, `contDiffOn_transformedPotential`, `holderOnWith_density`, `exists_holderSpace_density`, `holderOnWith_derivWithin_transformedPotential`, `exists_holderSpace_derivWithin_transformedPotential` |
| Section 2, `(2.19)`–`(2.31)` comparison & uniqueness | `Comparison.lean` | `degenerate_elliptic_comparison`, `eqOn_of_isInteriorSubsonicSolution`, `eq_of_isSonicSubsonicPair` |
| Regularized BVP & Arzelà–Ascoli compactness | `Approximation.lean` | `clampedInv`, `exists_unclamped_bvp_solution`, `exists_subsonic_arzela_limit` |
| Lemma 1.1 existence & Remark 1.2 | `Existence.lean` | `exists_interiorSubsonicSolution`, `exists_pureSubsonicSolution`, `memWkp_two_top_of_pureSubsonicSolution`, `wkp_top_two_contDiffOn_and_holderOnWith_one`, `IsPureSubsonicSolution.exists_wkp_top_two_and_c11` |
| Section 2, `(1.11)`, `(1.9)`, `(2.6)`–`(2.18)`, `(2.32)` | `SobolevRegularity.lean` | `sineBarrier`, `tendstoUniformlyOn_sineBarrierResidual`, `subsonicSineConst`, `IsInteriorSubsonicSolution.sine_bounds`, `contDiffOn_density_Ioo`, `memLp_rpow_sub_one_mul_deriv_density`, `memLp_deriv_density`, `exists_w1p_density`, `exists_wkp_two_transformedPotential` |
| Section 3, Lemma 3.1, Lemma 3.2, `(1.12)`, `(3.1)`–`(3.12)` | `BoundarySingularity.lean` | `derivWithin_transformedPotential_one_neg`, `right_boundary_singularity`, `not_holderOnWith_density_of_half_lt`, `not_exists_holderSpace_density_of_half_lt`, `not_holderOnWith_derivWithin_transformedPotential_of_half_lt`, `not_exists_w1p_density_of_two_le`, `not_exists_wkp_two_transformedPotential_of_two_le`, `largeRelaxationThreshold`, `derivWithin_transformedPotential_zero_pos`, `left_boundary_singularity_of_large_relaxation`, `smallRelaxationThreshold`, `density_sub_one_le_linear_of_small_relaxation`, `derivWithin_transformedPotential_zero_eq_zero_of_small_relaxation`, `not_left_sqrt_singularity_of_small_relaxation` |
| Full Lemma 1.1, Theorem 1.1, Remark 1.2, & intended-domain witness | `MainResults.lean` | `existsUnique_sonicSubsonicSolution`, `optimal_regularity_and_singularity_of_sonicSubsonicSolution`, `eqOn_of_isPureSubsonicSolution`, `existsUnique_pureSubsonicSolution_wkp_top_two_c11`, `sampleSubsonicDoping`, `sampleSubsonicDoping_instantiates_all_main_results` |
