# Narayana Numbers in "Explicit Sufficient Invariants for an Interacting Particle System (by Itoh, Mallows, and Shepp)"

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2412.14777v2` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Narayana numbers in "explicit sufficient invariants for an interacting particle system ( by Itoh, Mallows, and Shepp)"*
- **Author(s)**: Yoshiaki Itoh
- **Copyright**: Copyright © 2024 Yoshiaki Itoh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.14777 (`arXiv:2412.14777v2`); arXiv nlin.SI (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This directory formalizes the results of `arXiv:2412.14777v2` in `namespace Papers.arxiv_2412_14777`
under standard Lean axioms:

1. **Interacting particle system on graphs and Narayana martingale invariants on $S_2$ (Sections 1 & 2, `Papers/arxiv_2412_14777/GraphDiffusion.lean`)**:
   - Positive support $J(X) = \{i \in V \mid X_i > 0\}$ (`positiveSupport`) and death states as
     vertex configurations whose positive support is an independent subset (`SimpleGraph.IsIndepSet`)
     of $G$ (`IsGraphDeathState`, `IsNormalizedGraphDeathState`).
   - The star graph $S_2$ (`starGraphS2`, `SimpleGraph.starGraph (0 : Fin 3)`) with central root `0`
     and leaves `1, 2`, complete classification of its nonempty independent vertex subsets as
     $\{\{1\}, \{0\}, \{2\}, \{1, 2\}\}$ (`indepFinsetsS2`, `mem_indepFinsetsS2_iff`), and the
     death-state leaf monomial reduction $X_1^i X_2^{n-i} = X_1^i (1 - X_1)^{n-i}$
     (`IsNormalizedGraphDeathState.leaf_monomial_eq`).
   - The Itô multiplication table $(dX_i)^2 = X_i \sum_{j \in \mathcal{N}_i} X_j\, dt$ and
     $(dX_i)(dX_j) = -X_i X_j\, dt$ for $j \in \mathcal{N}_i$ ($0$ otherwise) (`itoCovariation`),
     the second-order Itô drift operator $R$ on `MvPolynomial V ℝ` (`itoDrift`), and preservation
     of degree-$n$ homogeneity (`isHomogeneous_itoDrift`).
   - The degree-$n$ homogeneous polynomial martingale invariants
     $Y_n = \sum_{i=1}^{n-1} \binom{n}{i}\binom{n-2}{i-1}(-1)^i X_1^i X_2^{n-i}$
     (`narayanaMartingalePoly`, `isHomogeneous_narayanaMartingalePoly`), the identity showing that
     $\frac{1}{n} Y_n$ has signed Narayana-number coefficients `Nat.narayanaNumber (n - 1) i`
     (`choose_mul_choose_sub_two_eq_mul_narayanaNumber`,
     `inv_smul_narayanaMartingalePoly_eq_sum_narayanaNumber`), and the explicit factorial expansion
     and telescoping cancellation of the Itô drift $R(Y_n) = 0$ on $S_2$
     (`itoDrift_narayanaMartingalePoly_eq_add_factorial_sums`,
     `narayanaDriftFirstSum_eq_neg_secondSum`, `itoDrift_narayanaMartingalePoly_eq_zero`).

2. **Graph diffusion SDE, multivariate polynomial Itô formula, and martingales (Sections 1 & 2, `Papers/arxiv_2412_14777/GraphSDE.lean` & `Papers/arxiv_2412_14777/GraphSDEMartingale.lean`)**:
   - Skew-symmetric edge orientation (`edgeSign`), edge-indexed diffusion coefficients
     $\sigma_{i,e}(x)$ (`graphDiffusionCoeff`), and weak multi-Brownian Itô solutions to Eq. (1)
     $dX_i = \sum_{j \in \mathcal{N}_i} \sqrt{X_i X_j}\, dB_{ij}$ (`IsGraphDiffusionSolution`)
     on an arbitrary filtered probability space $(\Omega, m_\Omega, \mathcal{F}, P)$ driven by an
     independent filtered Brownian family (`IsFilteredIndepPreBrownian` and `IsMultiItoProcess`).
   - Explicit specialization to the star graph $S_2$ (`edge01S2`, `edge02S2`,
     `graphDiffusionCoeff_starGraphS2`, `IsGraphDiffusionSolution.starGraphS2_sde_ae_eq`, Eq. `\ref{s2}`).
   - Derivation of McKean's Itô multiplication table from the edge-indexed diffusion vectors
     (`sum_graphDiffusionCoeff_mul_eq_eval_itoCovariation`), algebraic product rule for `itoDrift`
     (`itoDrift_mul_X`), and the multivariate polynomial Itô formula in `GraphSDEMartingale.lean`
     (`IsGraphDiffusionSolution.eval_mvPolynomial`).
   - Proofs that zero-drift bounded multi-Itô processes are `MeasureTheory.Martingale`s
     (`martingale_of_isMultiItoProcess_zero_drift`), yielding the martingale property of all
     coordinates $X_i(t)$ (`IsGraphDiffusionSolution.martingale_coord`) and all zero-drift or
     Narayana polynomial invariants $Y_n(X(t))$
     (`IsGraphDiffusionSolution.martingale_eval_of_itoDrift_eq_zero`,
     `IsGraphDiffusionSolution.martingale_narayanaMartingalePoly`).

3. **Enumeration of plane unlabeled trees and Lagrange inversion (Section 4, `Papers/arxiv_2412_14777/TreeEnumeration.lean` & `Papers/arxiv_2412_14777/PlaneTrees.lean`)**:
   - Canonical ordered rooted trees `OrderedTree Unit` (`OrderedTree.nodeCount`,
     `OrderedTree.numLeaves`, `OrderedTree.planeTreesOfSize`), exact finite enumeration
     `planeTreeCount n i` (`planeTreesOfSizeLeaves`, `instFintypePlaneTreeSubtype`,
     `card_planeTreeSubtype_eq_planeTreeCount`), combinatorial bivariate generating function
     $G(s, w) \in \mathbb{R}[s]\llbracket w \rrbracket$ (`planeTreeBivariateSeries`) satisfying
     $G = ws + w(G + G^2 + \cdots) = w(s + \frac{G}{1 - G})$
     (`planeTreeBivariateSeries_eq_X_mul_subst`, `coeff_succ_planeTreeBivariateSeries_eq_sum_pow`),
     and Lagrange inversion in Laurent polynomials proving
     `planeTreeCount n i = Nat.narayanaNumber (n - 1) i` (`planeTreeCount_eq_planeTreeNarayana`,
     `planeTreeCount_eq_narayanaNumber`, `mul_planeTreeCount_eq_choose_mul_choose`).
   - The plane unlabeled tree numbers $G_{n,i} = \frac{1}{n}\binom{n}{i}\binom{n-2}{i-1}$
     (`planeTreeNarayana`, `planeTreeNarayana_eq_narayanaNumber`), formal power series kernel
     $\phi_s(y) = s + \frac{y}{1 - y}$ (`planeTreeKernel`), unique Lagrange series solution
     (`planeTreeLagrangeSeries`, `existsUnique_planeTreeLagrangeSeries`), and Lagrange Inversion
     Theorem coefficient extraction (`coeff_lagrangeSeries_of_pos`, `coeff_planeTreeLagrangeSeries`,
     `coeff_poly_coeff_planeTreeKernel_pow`).
   - The Touchard–Catalan polynomial identity (`sum_planeTreeNarayana_mul_pow_eq_sum_catalan`),
     convergent bivariate generating function (`hasSum_bivariate_planeTreeNarayana`), equivalence of
     the bivariate series $G(s, w)$ (`planeTreeGenFunSeries`, Eq. `\ref{series}`) and the radical
     solution (`planeTreeGenFunQuad`, Eq. `\ref{quad}`, `planeTreeGenFunSeries_eq_quad`), the
     functional and geometric series equations (`planeTreeGenFunQuad_functional_eq`, Eq. `\ref{tree}`;
     `planeTreeGenFunQuad_hasSum_geom`, Eq. `\ref{tree0}`), and the change of variables
     $w = v(1 - x), s = -x / (1 - x)$ (`planeTreeGenFun_change_of_variables`).

4. **Generating function of the invariants and fundamental equation (Section 3, `Papers/arxiv_2412_14777/GeneratingFunction.lean`)**:
   - The key identity (`hasSum_mallows_key_identity`, `tsum_mallows_key_identity`, Eq. `\ref{mallows}`)
     for $|v| < 1/4$ and $0 \le x \le 1$, and its link to the Section 4 change of variables
     (`mallows_key_identity_of_planeTreeGenFun_change_of_variables`).
   - The generating function $Z_u(t) = \sum_{n \ge 2} \frac{u^n}{n} Y_n(t)$
     (`narayanaInvariantGenFun`, `narayanaInvariantProcess`, Eq. `\ref{zmartingale}`), uniform
     bound (`abs_narayanaInvariantGenFun_le`), and proof that $Z_u(t)$ is a bounded martingale
     (`martingale_narayanaInvariantProcess`).
   - The initial value formula $Z_u(0)$ via $v = u(X_1(0) + X_2(0))$ and
     $x = X_1(0) / (X_1(0) + X_2(0))$ (`narayanaInvariantGenFun_eq_mallowsKernel_of_add_pos`,
     `narayanaInvariantGenFun_initial_eq`, Eq. `\ref{zero}`).
   - Pointwise evaluation of $Z_u(X(\tau))$ on normalized death states of $S_2$
     (`IsNormalizedGraphDeathState.narayanaInvariantGenFun_eq_mallowsKernel`) and the death-state
     integral formula for $E Z_u(\tau)$ (`integral_narayanaInvariantGenFun_deathState_eq_setIntegral_Icc`,
     Eq. `\ref{tau}`).
   - The fundamental equation $E Z_u(\tau) = Z_u(0)$ (`integral_narayanaInvariantGenFun_eq_initial`,
     `fundamental_equation_deathState_law`, Eq. `\ref{fundamental}`) and discrete `PMF.ofFintype`
     non-vacuity witness (`nonvacuous_fundamental_equation_starGraphS2`).

5. **Finite-time hitting via Shannon entropy and Wright–Fisher diffusion witness (`Papers/arxiv_2412_14777/SDEHittingHelpers.lean` & `Papers/arxiv_2412_14777/WrightFisherWitness.lean`)**:
   - Hitting-time indistinguishability and monotonicity (`hittingAfter_ae_eq_of_indist`,
     `stoppedValue_hittingAfter_ae_eq_of_indist`, `hittingAfter_anti_set`), binary Shannon entropy
     Lyapunov bounds via Mathlib's `Real.binEntropy` (`Real.binEntropy_le_log_two`,
     `Real.deriv2_binEntropy`), and finite-time absorption at $\{0, 1\}$ with expected exit time
     $\le 2 \log 2$ (`lintegral_hittingAfter_exit_le_of_multiLocalIto`,
     `ae_ne_top_hittingAfter_boundary_of_multiLocalIto`).
   - Explicit construction of an everywhere-continuous Wright–Fisher half-diffusion
     $dY_t = \sqrt{Y_t (1 - Y_t)}\, dB_t$ started at $Y_0 = 1/2$ on `piGluedWienerMeasure` /
     `piGluedWienerProcess` (`exists_wrightFisher_half_itoProcess`).

6. **End-to-end $S_2$ law, continuous-time optional stopping, and plane-tree bridge (`Papers/arxiv_2412_14777/StarGraphLaw.lean`)**:
   - Continuous-time Optional Stopping Theorem for uniformly bounded, (a.e.) sample-path-continuous
     `ℝ≥0`-indexed martingales at an a.s. finite stopping time $\tau: \Omega \to \mathrm{WithTop}\
     \mathbb{R}_{\ge 0}$ (`aestronglyMeasurable_stoppedValue_of_continuous`,
     `integral_stoppedValue_eq_integral_zero_of_bdd_continuous`,
     `integral_stoppedValue_eq_integral_zero_of_bdd_continuous_ae`).
   - Closedness of death states (`isClosed_isGraphDeathState`) and direct proof of finite-time
     death-state hitting (`IsGraphDiffusionSolution.hittingTime_deathState`: for the first
     death-state hitting time $\tau$, $\tau$ is an `ℱ.nullAugment P`-stopping time agreeing a.e.
     with an `ℱ.ambientNullAugmentation P`-stopping time — and directly an `ℱ`-stopping time
     under everywhere path continuity via `isStoppingTime_hittingTime_deathState_of_continuous` —
     with $P(\tau < \infty) = 1$, $\mathbb{E}[\tau] \le 2 \log 2$, and a.s. absorption in a
     normalized death state).
   - Direct SDE-level proofs that $Z_u(t)$ is an a.s. bounded martingale
     (`IsGraphDiffusionSolution.martingale_narayanaInvariantProcess`), that
     $E[Y_n(X(\tau))] = Y_n(x_0)$ (`IsGraphDiffusionSolution.integral_eval_narayanaMartingalePoly_stopped`),
     and that the death-state law $\mu = P \circ X_1(\tau)^{-1}$ at the first death-state hitting
     time $\tau$ satisfies the fundamental equation Eq. `\ref{fundamental}`
     (`IsGraphDiffusionSolution.fundamental_equation_deathState_law`).
   - Direct combinatorial coefficient identity expressing $\frac{1}{n} Y_n$ via `planeTreeCount`
     (`inv_smul_narayanaMartingalePoly_eq_sum_planeTreeCount`), death-state absorption characterization
     on $S_2$ (`isNormalizedGraphDeathState_starGraphS2_iff`), stationary death-state SDE solutions
     (`IsGraphDiffusionSolution.const_of_isNormalizedGraphDeathState`), and an interior non-death
     diffusing Wright–Fisher witness started at $x_0 = (1/2, 1/2, 0)$
     (`nonvacuous_graphDiffusionSolution_fundamental_equation`).

## Formalization Notes

None. All compiled claims in `arXiv:2412.14777v2` are formalized faithfully on standard Lean axioms.
