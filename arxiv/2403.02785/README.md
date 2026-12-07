# Lean 4 Formalization of `arXiv:2403.02785v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A Fully-discrete Semi-Lagrangian scheme for a price formation MFG model*
- **Author(s)**: Yuri Ashrafyan, Diogo Gomes
- **Copyright**: Copyright © 2024 Yuri Ashrafyan, Diogo Gomes (retained under CC BY 4.0).
- **Source**: <https://arxiv.org/abs/2403.02785> (`arXiv:2403.02785v2`); arXiv `math.NA` (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (<https://creativecommons.org/licenses/by/4.0/>, legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all mathematical definitions, assumptions, constructions, lemmas, propositions, theorems, remarks, and analytical benchmark derivations in `arXiv:2403.02785v2` (Yuri Ashrafyan and Diogo Gomes, *"A Fully-discrete Semi-Lagrangian scheme for a price formation MFG model"*), strictly inside `namespace Papers.arxiv_2403_02785` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero unproved conjecture hypotheses.

- **Scope boundary**: All mathematical claims and analytical benchmark formulas across Sections 1–8 of the compiled source (`ashrafyan_Gomes_sl_price_mfg.tex`) are formalized. In Section 8 (*Numerical results*), the seasonal Ornstein–Uhlenbeck supply ODE, exact Riccati ODE / closed-form price formulas, classical MFG solution verifications, and explicit/implicit discrete price-update equations are proved in Lean (`AnalyticalBenchmarks.lean`), whereas empirical Mathematica simulation outputs, numerical error tables (`Table 1`, `Table 2`), timing comparisons, and figures (`Figures 1–12`) are computational experiments rather than mathematical theorems. The inactive `\begin{comment}` block (lines 1685–1700) is outside the compiled paper and not formalized.
- **Errata**: Mathematical discrepancies identified during formalization—along with compiling genuine-carrier counterexamples and repaired theorems—are documented in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Paper Section(s) | Key Contents & Main Declarations |
| --- | --- | --- |
| [`ModelAssumptions.lean`](Papers/arxiv_2403_02785/ModelAssumptions.lean) | Sections 1–3 | Continuous control model, DPP (`valueFunction_dpp`), Legendre-Fenchel duality, standing assumptions (`IsLegendreMFGHamiltonian`, `HasHamiltonianDerivBounds`, `HasBoundedSecondDerivatives`, `HasLipschitzConvexData`, `IsC1SupplyOn`, `IsCompactlySupportedProbDensity`), joint non-degenerate witness (`exists_joint_nondegenerate_assumptions`). |
| [`Discretization.lean`](Papers/arxiv_2403_02785/Discretization.lean) | Section 4 | Uniform space-time grid (`gridX`, `gridT`), $\mathbb{P}_1$ hat basis (`p1Basis`, `p1Interp`), discrete HJB (`slStepOp`, `slMinSelector`), transport (`slDensityGrid`), market-clearing step, fixed-point iteration, `IsDiscreteMFGSolution`. |
| [`OperatorProperties.lean`](Papers/arxiv_2403_02785/OperatorProperties.lean) | Section 5.1 (Lemma 5.1) | Attainment, monotonicity, translation invariance, $C^2$ consistency under uniform spatial derivative bounds (`tendsto_slStepOp_consistency`), quartic counterexample (`slStepOp_quartic_neg_consistency_counterexample`), discrete witness. |
| [`Estimates.lean`](Papers/arxiv_2403_02785/Estimates.lean) | Section 5.2 (Lemmas 5.2–5.5) | Mass conservation, spatial Lipschitz (`slValueGrid_gridLipschitz`), compact-interval bounds (`slValueGrid_abs_le_on_Icc`), price solvability/bounds (`abs_price_le_of_discreteMFGSolution`), control bounds, temporal Lipschitz, compact support propagation, Chernoff exponential tightness. |
| [`Existence.lean`](Papers/arxiv_2403_02785/Existence.lean) | Section 6 | Discrete convexity (`IsGridConvex`), singleton minimizers, $1/2$-Hölder price dependence, Kakutani fixed-point existence (`exists_isDiscreteMFGSolution`), Step 4 sign counterexample (`relaxed_subdiff_sign_counterexample`). |
| [`Monotonicity.lean`](Papers/arxiv_2403_02785/Monotonicity.lean) | Section 7 (opening) | Continuous monotone operator $\mathcal{A}$, test domain `IsSmoothCompactTestTriple`, `continuousMFG_monotone`, `IsContinuousWeakMFGSolution`, classical-to-weak bridge. |
| [`DiscreteMonotonicity.lean`](Papers/arxiv_2403_02785/DiscreteMonotonicity.lean) | Section 7.1 Part 1 (Lemma 7.2) | Relaxed controls on `ProbabilityMeasure ℝ`, multivalued operator $A_{\rho,h}$, summation-by-parts (`discreteMFGPairing_sub_eq`), boundary-constrained monotonicity (`discreteMFGPairing_sub_nonneg`), boundary counterexample. |
| [`SmoothWeakRecovery.lean`](Papers/arxiv_2403_02785/SmoothWeakRecovery.lean) | Section 7 (lines 1116–1131) | Directional Minty linearization (`linearized_continuousWeakPairing_nonneg`), classical Fokker–Planck/balance recovery globally and Hamilton–Jacobi recovery on $\{m > 0\}$, outside-support sharpness counterexample. |
| [`DiscreteWeakSolutions.lean`](Papers/arxiv_2403_02785/DiscreteWeakSolutions.lean) | Section 7.1 Part 2 (Def 7.3, Lem 7.4, Prop 7.5) | `IsDiscreteWeakMFGSolution`, weak-to-strong equivalence via convex-hull compactness and Hahn–Banach (`exists_interior_strong_of_isDiscreteWeakMFGSolution`, `exists_repaired_strong_of_isDiscreteWeakMFGSolution`), common minimizers (`common_minimizers_of_isDiscreteWeakMFGSolution`). |
| [`SmoothTestCutoffs.lean`](Papers/arxiv_2403_02785/SmoothTestCutoffs.lean) | Section 7.2 infrastructure | Smooth spatial cutoff extensions (`cutoffSmoothTestValue_spec`), $C^2$ spline box approximation, sampled relaxed controls, uniform optimal-control convergence. |
| [`ResidualConsistency.lean`](Papers/arxiv_2403_02785/ResidualConsistency.lean) | Section 7.2 consistency | Spatial/temporal quadrature, discrete HJ & balance residual consistency, discrete Fokker–Planck transport duality and smooth pairing limits. |
| [`Consistency.lean`](Papers/arxiv_2403_02785/Consistency.lean) | Section 7.2 Part 1 (Lemma 7.6) | Full self-pairing consistency (`tendsto_discreteMFGPairing_self_consistency`) and grid-Lipschitz FP cross-term pairing consistency (`tendsto_discreteFPRes_gridLipschitz_pairing`). |
| [`WeakCompactness.lean`](Papers/arxiv_2403_02785/WeakCompactness.lean) | Section 7.2 compactness | Step/piecewise-linear grid reconstructions (`stepGridDensity`, `stepGridValue`, `stepGridPrice`, `interpGridValue`), diagonal extraction, Arzelà–Ascoli uniform convergence (`exists_subseq_tendsto_interpGridValue`). |
| [`MeasureCompactness.lean`](Papers/arxiv_2403_02785/MeasureCompactness.lean) | Section 7.2 compactness | `discreteSpacetimeMeasure`, total mass/support lemmas, Prokhorov weak compactness on compact spacetime boxes (`exists_subseq_tendsto_discreteSpacetimeMeasure`). |
| [`PriceCompactness.lean`](Papers/arxiv_2403_02785/PriceCompactness.lean) | Section 7.2 compactness | $L^\infty([0, T])$ weak-* compactness via Helly/absolutely-continuous primitive selection (`exists_subseq_weakStar_Linfty_Icc`, `exists_subseq_tendsto_stepGridPrice`). |
| [`ResidualPairings.lean`](Papers/arxiv_2403_02785/ResidualPairings.lean) | Section 7.2 pairings | Scaling laws under asymptotically normalized initial mass (`discreteFPRes_smul`, `discreteBalRes_smul_div`), continuous residual regularity, measure/price pairing limits. |
| [`Convergence.lean`](Papers/arxiv_2403_02785/Convergence.lean) | Section 7.2 Part 2 (Prop 7.7, Rem 7.8) | Subsequential convergence (`prop_convergence`, `prop_convergence_rescaled_of_discreteMFGSolution`, `prop_convergence_of_estimates`, `prop_convergence_rescaled`), whole-sequence convergence (`remark_whole_sequence_uniform_convergence`, `remark_whole_sequence_uniform_convergence_of_unique_limit`, `exists_whole_sequence_uniform_convergence_witness`), and Proposition 7.7 errata counterexamples (`prop_convergence_weak_boundary_blowup_counterexample`, `prop_convergence_cfl_counterexample`, `bumpDensity_grid_mass_ne_one`). |
| [`ContinuousExistence.lean`](Papers/arxiv_2403_02785/ContinuousExistence.lean) | Section 7.2 (Prop 7.7 synthesis) | End-to-end existence of continuous Minty weak MFG solutions from standing assumptions (`exists_isContinuousWeakMFGSolution_of_assumptions`) and joint non-degenerate witness (`exists_convergence_witness`). |
| [`AnalyticalBenchmarks.lean`](Papers/arxiv_2403_02785/AnalyticalBenchmarks.lean) | Section 8 | Seasonal OU supply ODE (`ouSupply`), quadratic Riccati ODE reduction (`quadBenchmarkPrice_eq_of_riccati_balance`), $4/3$-power benchmark classical solution (`isClassicalMFGSolution_quarticBenchmark`), discrete price-update characterizations. |

## Verification

All declarations are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) via:

- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system Papers.arxiv_2403_02785`
- `lake exe axioms --module Papers.arxiv_2403_02785`

## Formalization Notes

### Mathematical Errata for `arXiv:2403.02785v2`

This note documents mathematical discrepancies identified in the compiled source of Yuri Ashrafyan and Diogo Gomes, *"A Fully-discrete Semi-Lagrangian scheme for a price formation MFG model"* (`arXiv:2403.02785v2`, `ashrafyan_Gomes_sl_price_mfg.tex`), together with Lean 4 counterexamples and repaired formulations verified in `Papers/arxiv_2403_02785/`.

### 1. Global $C^2$ Bounds vs. Convexity (Assumption 3, Assumption 4, and Lemma 5.2(ii))

- **Compiled locations**: Section 3, Assumption 3 (lines 320–326) and Assumption 4 (lines 328–330); Section 5.2, Lemma 5.2(ii) (line 627).
- **Discrepancy**: The global boundedness clash is specifically between Assumption 3 and Assumption 4: Assumption 3 assumes $\|V\|_{C^2} \le C$ and $\|\bar{u}\|_{C^2} \le C$ (which bounds the zeroth-order supremum norm over $\mathbb{R}$) simultaneously with global convexity of $V$ and $\bar{u}$ on $\mathbb{R}$ in Assumption 4. Every convex function on $\mathbb{R}$ that is bounded above is constant (`convexOn_univ_const_of_bddAbove` in `ModelAssumptions.lean`). Note that Lemma 5.2(ii) in the source already specifies that $|u_k| \le C$ holds "uniformly over compact sets"; indeed, for non-constant convex Lipschitz data such as $V(x) = \bar{u}(x) = \sqrt{1 + x^2}$, `slValueGrid` grows linearly without a global uniform bound (`slValueGrid_unbounded_linear_counterexample` in `Estimates.lean`), confirming that the uniform-over-compact-sets qualification is necessary.
- **Repair**: `HasBoundedSecondDerivatives` (`ModelAssumptions.lean`) imposes uniform bounds on first and second derivatives (`|deriv V|`, `|iteratedDeriv 2 V|`, `|deriv uBar|`, `|iteratedDeriv 2 uBar|`, `|iteratedDeriv 2 mBar|`) without requiring global boundedness of $V$ or $\bar{u}$. In `Estimates.lean`, `slValueGrid_abs_le_on_Icc` establishes uniform bounds on every compact interval `[-R, R]` and `slValueGrid_gridLipschitz` proves global spatial Lipschitz continuity.

### 2. Unbounded-Growth Consistency in Lemma 5.1(iii)

- **Compiled location**: Section 5.1, Lemma 5.1(iii) (lines 552–556).
- **Discrepancy**: Lemma 5.1(iii) asserts consistency of $S_{\rho_n, h_n}(f, i, k)$ for every $f \in C^2(\mathbb{R} \times [0, T])$ without a growth or spatial Lipschitz bound on $x \mapsto f(x, t)$. For quadratic trading cost $l_0(\alpha) = \frac{1}{2}\alpha^2$, $V = 0$, $\varpi = 0$, and $f(x, t) = -x^4$, the infimum in `slStepOp` is $-\infty$ (`¬ BddBelow`) for every $\rho > 0$ and $h > 0$, so consistency fails (`not_bddBelow_slObjective_quartic_neg` and `slStepOp_quartic_neg_consistency_counterexample` in `OperatorProperties.lean`).
- **Repair**: Imposing a uniform spatial derivative bound $|\partial_x f(x, s)| \le M$ confines discrete minimizers uniformly and yields the repaired consistency theorem `tendsto_slStepOp_consistency` (and `tendsto_slStepOp_consistency_of_lipschitzConvex` in `OperatorProperties.lean`).

### 3. Subdifferential Sign Discrepancy in Section 6 Step 4

- **Compiled location**: Section 6, Step 4 (line 1010).
- **Discrepancy**: Line 1010 defines the conjugate set $\hat{\Lambda}_{ik} = \tilde{\varpi} + l_0'(\Lambda_{ik})$, whereas Step 1 (line 874) transports by $(l_0')^{-1}(-\varpi_k - p)$ and Step 3 (line 925) gives $p_{i,k} = -\tilde{\varpi}_k - l_0'(\alpha_{i,k})$. With the `+` sign at a fixed point, $(l_0')^{-1}(-\varpi_k - (\varpi_k + l_0'(\alpha^*))) = (l_0')^{-1}(-2\varpi_k - l_0'(\alpha^*)) \neq \alpha^*$ whenever $\varpi_k \neq -l_0'(\alpha^*)$ (`relaxed_subdiff_sign_counterexample` in `Existence.lean`).
- **Repair**: Using $\hat{\Lambda}_{ik} = -\tilde{\varpi}_k - l_0'(\Lambda_{ik})$ aligns Step 4 with Steps 1 and 3 and yields existence of a genuine discrete solution (`exists_isDiscreteMFGSolution` in `Existence.lean`).

### 4. Omitted Boundary Conditions in Discrete Monotonicity (Lemma 7.2)

- **Compiled location**: Section 7.1, Lemma 7.2 (lines 1171–1175).
- **Discrepancy**: Lemma 7.2 asserts $\langle A_{\rho, h}(w) - A_{\rho, h}(\tilde{w}), w - \tilde{w} \rangle \ge 0$ for nonnegative triples $w, \tilde{w}$ without specifying shared boundary conditions $m_{i,0} = \tilde{m}_{i,0}$ and $u_{i,N} = \tilde{u}_{i,N}$ (which are imposed on $D_+^b$ and discrete test triples). Discrete summation by parts produces the boundary residual $h \rho \sum_i ((m_{i,N} - \tilde{m}_{i,N})(u_{i,N} - \tilde{u}_{i,N}) - (m_{i,0} - \tilde{m}_{i,0})(u_{i,0} - \tilde{u}_{i,0}))$, which can be strictly negative when $m_0 \neq \tilde{m}_0$ (`discreteMFGPairing_not_monotone_without_bc` in `DiscreteMonotonicity.lean`).
- **Repair**: `discreteMFGPairing_sub_eq` isolates the exact boundary remainder, and `discreteMFGPairing_sub_nonneg` proves nonnegativity whenever $m_0 = \tilde{m}_0$ and $u_N = \tilde{u}_N$ (`DiscreteMonotonicity.lean`).

### 5. Strictly Positive Test Density and Boundary Slices in Discrete Weak Solutions (Definition 7.3 & Lemma 7.4)

- **Compiled locations**: Section 7.1, Definition 7.3 (line 1338) and Lemma 7.4 (lines 1347 and 1459–1461).
- **Discrepancy (1)**: Definition 7.3 requires test densities $\tilde{m} > 0$ together with $\tilde{m}_{i,0} = \bar{m}_i$, which is unsatisfiable whenever $\bar{m}$ is compactly supported per Assumption 6 (`not_exists_strictly_positive_test_density_of_compact_mBar` in `DiscreteWeakSolutions.lean`).
- **Discrepancy (2)**: Because admissible tests satisfy $\tilde{m}_{i,0} = m_{i,0}$ and $\tilde{u}_{i,N} = u_{i,N}$, the discrete Minty inequality assigns zero weight to $u_{i,0}$ and $m_{i,N}$; arbitrary perturbations of $u_{i,0}$ and $m_{i,N}$ preserve `IsDiscreteWeakMFGSolution` while breaking both strong equations at $k = 0$ even where $m_{0,0} > 0$ (`discreteWeakSolution_boundary_slice_unconstrained_counterexample` in `DiscreteWeakSolutions.lean`).
- **Repair**: Replacing $\tilde{m} > 0$ by $\tilde{m} \ge 0$ (`IsCompactGridDensity`) gives the weak formulation used in `DiscreteWeakSolutions.lean`; `exists_interior_strong_of_isDiscreteWeakMFGSolution` establishes strong discrete equations on all interior slices, and `exists_repaired_strong_of_isDiscreteWeakMFGSolution` / `exists_strong_of_isDiscreteWeakMFGSolution` reconstruct the $k = 0$ value and $k = N$ density slices.

### 6. Missing $1/c$ Factor in Eq. (8.1) (Numerical Test 1)

- **Compiled location**: Section 8.1, Eq. (8.1) (lines 1719 and 1721).
- **Discrepancy**: For $H(x, p) = |p|^2 / (2 c) - V(x)$ ($c > 0$), $D_p H(x, p) = p / c$, whereas lines 1719 and 1721 write the continuity and balance equations with $p = \varpi + u_x$ instead of $(\varpi + u_x)/c$ (while lines 1736 and 1740 include $c$ and $1/c$). These agree if and only if $c = 1$ (`deriv_quadBenchmarkHamiltonian_eq_self_iff`, `deriv_quadBenchmarkHamiltonian_one_ne_one` in `AnalyticalBenchmarks.lean`), which is the value fixed in line 1746.
- **Repair**: `AnalyticalBenchmarks.lean` retains the exact $1/c$ factor for general $c > 0$ (`quadBenchmarkDrift`, `quadBenchmarkPrice_eq_of_riccati_balance`, `isClassicalMFGSolution_quadBenchmark_zero_eta`) and specializes to $c = 1$ in `quad_discrete_price_update_iff`.

### 7. Missing Boundary-Slice Control, CFL Condition, and Discrete Quadrature Mass in Proposition 7.7

- **Compiled location**: Section 7.2, Proposition 7.7 (lines 1586–1660).
- **Discrepancy (1) — Unconstrained initial boundary slice $u^n_{i,0}$**: Proposition 7.7 takes arbitrary discrete weak solutions `(m^n, u^n, \varpi^n)` satisfying Eq. (7.7) (`IsDiscreteWeakMFGSolution`) and claims compact-uniform convergence of $u^n$ without additional hypotheses at $k = 0$. As shown in §5 (`discreteWeakSolution_boundary_slice_unconstrained_counterexample`), `IsDiscreteWeakMFGSolution` leaves $u^n_{i,0}$ unconstrained. Even for fixed smooth non-degenerate data satisfying all six standing assumptions, CFL $\rho_n / h_n \le 1$, and exact discrete quadrature mass $\sum_{i \in \mathbb{Z}} \bar{m}(i\rho_n)\rho_n = 1$ for every $n$, perturbing $u^n_{i,0}$ by $+n$ preserves `IsDiscreteWeakMFGSolution`, uniform compact support, unit mass, uniform price bounds, and global spatial Lipschitz continuity, while driving $|u^n_{0,0}| \to \infty$ so no subsequence of `stepGridValue` or `interpGridValue` converges uniformly on $[-1, 1] \times [0, T]$ (`prop_convergence_weak_boundary_blowup_counterexample` in `Convergence.lean`).
- **Discrepancy (2) — Omitted CFL condition $\rho_n / h_n \le C_0$**: Proposition 7.7 assumes only $\rho_n \to 0$, $h_n \to 0$, and $\rho_n^2 / h_n \to 0$, omitting the CFL condition $\rho_n / h_n \le C_0$ used in Lemma 5.5 (lines 798 and 823) to guarantee uniform compact support of $m^n$. The sequence $\rho_n = (n+1)^{-2}$, $h_n = (n+1)^{-3}$, $N_n = (n+1)^3$ ($T = 1$) satisfies $\rho_n \to 0$, $h_n \to 0$, $N_n h_n = 1$, and $\rho_n^2 / h_n = (n+1)^{-1} \to 0$, yet $\rho_n / h_n = n + 1 \to \infty$, and even under constant control $\alpha \equiv 1$ on `bumpDensity` the transported support escapes every $[-R, R]$ (`prop_convergence_cfl_counterexample` in `Convergence.lean`).
- **Discrepancy (3) — Continuous $\int_{\mathbb{R}} \bar{m} = 1$ vs. discrete quadrature mass $\sum_i \bar{m}(i\rho_n)\rho_n = 1$**: Assumption 6 gives continuous unit mass $\int_{\mathbb{R}} \bar{m}(x)\,dx = 1$, whereas Lemma 5.2(i) and Section 6 rely on discrete quadrature mass $\sum_{i \in \mathbb{Z}} \bar{m}(i\rho_n)\rho_n = 1$ to conserve discrete mass $1$ and yield total spacetime mass $\mu(\mathbb{R} \times [0, T]) = T$. Even for smooth compactly supported probability densities such as `bumpDensity`, $\sum_{i \in \mathbb{Z}} \bar{m}(i \cdot 1) \cdot 1 = 35/32 \ne 1$ (`bumpDensity_grid_mass_ne_one` in `Convergence.lean`).
- **Repair**: Restricting to discrete Semi-Lagrangian fixed-point solutions `IsDiscreteMFGSolution` together with $\rho_n / h_n \le C_0$ and either exact discrete initial quadrature mass (`prop_convergence` and `remark_whole_sequence_uniform_convergence_of_unique_limit` in `Convergence.lean`) or asymptotically normalized initial data $c_n \bar{m}$ with $c_n \to 1$ (`prop_convergence_rescaled_of_discreteMFGSolution` in `Convergence.lean`, used directly from the raw standing assumptions in `exists_isContinuousWeakMFGSolution_of_assumptions` in `ContinuousExistence.lean`) yields all uniform estimates and subsequential convergence to `IsContinuousWeakMFGSolution` with $\mu(\mathbb{R} \times [0, T]) = T$. (The estimate-explicit form for bounded discrete weak solutions is kept as `prop_convergence_of_estimates` in `Convergence.lean`.)

### Additional Notation & Hypothesis Clarifications

- **Classical solution mass conservation and differentiability (`IsClassicalMFGSolution`, `ModelAssumptions.lean`)**: Includes unit probability mass conservation ($\int_{\mathbb{R}} m(x, t)\,dx = 1$ on $[0, T]$) and explicit `DifferentiableAt ℝ` guards for every `deriv` occurring in the Hamilton–Jacobi and Fokker–Planck equations (`u_t`, `u_x`, `D_p H`, `m_t`, and the flux derivative) so the PDE predicate never depends on Lean's `deriv = 0` totalization.
- **Dynamic Programming Principle (Eq. (2.5), line 230)**: Printed with $\alpha \in \mathcal{A}_t$ and frozen $L(X(t-h), t-h, \alpha(s))$; formalized with $\alpha \in \mathcal{A}_{t-h}$ and running integrand $L(X(s), s, \alpha(s))$ in `valueFunction_dpp` (`ModelAssumptions.lean`).
- **Second-derivative upper bound on $H$ (Section 3, line 317)**: The text cites Assumption 2 (`|D^3_{ppp} H| < C`) for $|D^2_{pp} H| < C$; the upper bound $0 < D^2_{pp} H \le \kappa^{-1}$ actually follows from Assumption 1 (`IsLegendreMFGHamiltonian.iteratedDeriv_two_le_inv` in `ModelAssumptions.lean`).
- **Circularity in Lemma 5.2(iii) (lines 685–701)**: The proof writes $U_i = D_p H^{-1}(-\alpha_{i,k}) = -l_0'(\alpha_{i,k})$ bounded independently of $\varpi$; this holds non-circularly at a coupled discrete solution via the first-order optimality condition (`abs_price_le_of_discreteMFGSolution` in `Estimates.lean`).
- **Cutoff test extension in Proposition 7.7 (line 1603)**: Applying uniform discrete consistency to $(m_T, u_T, \varpi_T) \in D_+^b$ uses a smooth spatial cutoff `cutoffSmoothTestValue` (`SmoothTestCutoffs.lean`) matching $u_T$ on compact support of $m, m_T$ while keeping bounded derivatives on $\mathbb{R} \times [0, T]$.
- **Signed cube-root and $4/3$ power in Numerical Test 2 (lines 1958, 1965)**: Since $Q(t)$ changes sign ($q_0 = -0.5$), `AnalyticalBenchmarks.lean` uses $|Q(s)|^{4/3}/4$ and the real odd cube root `realCbrt (Q t)` in `quarticBenchmarkValue` and `quarticBenchmarkPrice` (`isClassicalMFGSolution_quarticBenchmark`).
