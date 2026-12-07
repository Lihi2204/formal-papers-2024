# A Universal Transfer Theorem for Convex Optimization Algorithms Using Inexact First-order Oracles (`arXiv:2406.00576v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Phillip Kerger, Marco Molinaro, Hongyi Jiang, and Amitabh Basu,
*A Universal Transfer Theorem for Convex Optimization Algorithms Using Inexact First-order Oracles*
(`arXiv:2406.00576v1`, 2024-06-01), inside `namespace Papers.arxiv_2406_00576`.

## Formalization Notes

The following notes document statement discrepancies encountered when formalizing the compiled
source of Phillip Kerger, Marco Molinaro, Hongyi Jiang, and Amitabh Basu, *A Universal Transfer
Theorem for Convex Optimization Algorithms Using Inexact First-order Oracles*
(`arXiv:2406.00576v1`: `main.tex`, `smooth_ext_app.tex`, and `supplementals_ext.tex`). Each item is
accompanied by a compiling counterexample on `EuclideanSpace ℝ (Fin 2)` satisfying the remaining
assumptions of the paper and by the amended theorem proved in `Papers/arxiv_2406_00576/`.

### 1. Bounded Closed Ground Set `X ⊆ B(R)` and Ball-Contained Queries in Theorems 2.2 and 2.3

- **Source location**: `main.tex:161-164`, `main.tex:236-245`,
  `main.tex:253-260`, and `main.tex:410-422` (proof of
  `\label{thm:main}`).
- **Note**: In Section 1 (`main.tex:164`) and Section 2 (`main.tex:236, 245, 260`), the
  ground set $X \subseteq \mathbb{R}^d$ in $\min\{f(x) : x \in X\}$ is allowed to be arbitrary,
  explicitly including $X = \mathbb{R}^d$, and Theorems 2.2 and 2.3 state black-box transfer for any exact first-order algorithm over
  $\mathcal{F}^0(M, R)$ or $\mathcal{F}^1(M, \alpha, R)$ without restricting $X$ to be a closed
  subset of $B(R)$ or restricting the algorithm's queries to $B(R)$ (whereas Procedure 1,
  `\label{proc:optimization}` at `main.tex:393`, and Appendix B at `supplementals_ext.tex:326`
  assume queries lie in $B(R)$). Three issues arise without these boundary conditions:
  1. **Unbounded or out-of-ball points in $X$ (`¬ (X ⊆ B(R))`, including $X = \mathbb{R}^d$)**:
     The online extensions $F$ and $S$ only
     control $|F(x) - f(x)|$ on $B(R)$, and small valid $\eta$-approximate slope perturbations inside
     $B(R)$ can push the global minimizer of $F$ or $S$ on $X$ outside $B(R)$ (so $F \notin
     \mathcal{F}^0(M', R)$ / $S \notin \mathcal{F}^1(M', \alpha', R)$) while also leaving
     $f(\bar{x}) - F(\bar{x})$ unbounded at points $\bar{x} \in X \setminus B(R)$.
  2. **Non-closed $X \subseteq B(R)$ (`¬ IsClosed X`)**: Even when $X \subseteq B(R)$ is bounded
     and convex and $f \in \mathcal{F}^0(M, R)$ attains its minimum on $X$, the perturbed convex
     extension $F$ can drive its infimum to a boundary point of $\overline{X} \setminus X$, so $F$
     attains no minimizer in $X$ and fails membership in $\mathcal{F}^0(M', R)$.
  3. **Queries outside $B(R)$ (`¬ QueriesInBall R alg`)**: A single query at $x_1 \notin B(R)$
     allows an $\frac{\eta}{2R}$-perturbed subgradient to incur affine error $\frac{\eta}{2R}\|x -
     x_1\| \gg \eta$ on $B(R)$, breaking Lemma 3.4.
- **Counterexamples**:
  - `Papers.arxiv_2406_00576.thm_main_counterexample_notSubsetBall`
    (`Papers/arxiv_2406_00576/Counterexamples.lean`): closed $X \not\subseteq B(1)$ in $\mathbb{R}^2$
    with `QueriesInBall 1 alg`, `err = 0` on $\mathcal{F}^0(M', 1)$, and $f \in \mathcal{F}^0(10, 1)$
    where `approxToExactAlg alg` outputs $\bar{x} \in X$ with $f(\bar{x}) = 990 > 0 + 0 + 4$.
  - `Papers.arxiv_2406_00576.thm_smooth_main_counterexample_univ`
    (`Papers/arxiv_2406_00576/SmoothTransfer.lean`): unconstrained $X = \mathbb{R}^2$ with
    `QueriesInBall 1 alg`, $f \in \mathcal{F}^1(10, 10, 1)$, and $\eta = \frac{1}{10} \le
    \frac{\alpha R^2}{5T}$ where `approxToExactSmoothAlg` violates the Theorem 2.3 error bound.
  - `Papers.arxiv_2406_00576.thm_main_counterexample_notClosed`
    (`Papers/arxiv_2406_00576/Counterexamples.lean`): bounded convex non-closed $X \subseteq B(1)$
    in $\mathbb{R}^2$ with `QueriesInBall 1 alg` where `approxToExactAlg alg` violates Theorem 2.2.
  - `Papers.arxiv_2406_00576.thm_main_counterexample_queriesOutOfBall`
    (`Papers/arxiv_2406_00576/Counterexamples.lean`): closed $X \subseteq B(1)$ in $\mathbb{R}^2$
    where one out-of-ball query causes `approxToExactAlg alg` to violate Theorem 2.2.
- **Formalization**: `thm_main` (`Papers/arxiv_2406_00576/LipschitzTransfer.lean`) and
  `thm_smooth_main` (`Papers/arxiv_2406_00576/SmoothTransfer.lean`) include `IsClosed X`,
  `X ⊆ Metric.closedBall 0 R`, and `QueriesInBall R alg`; in addition, `thm_main_sInf` and
  `thm_smooth_main_sInf` prove the transfer bounds on arbitrary nonempty `X ⊆ Metric.closedBall 0 R`
  (without `IsClosed X`) whenever the black-box algorithm's exact guarantee is stated relative to
  the infimum `optVal X F`.

### 2. Nonemptiness of $C_{-\eta}$ in Online Convex Separation Extensibility (Theorem B.2 / Lemma B.3)

- **Source location**: `supplementals_ext.tex:329` (definition of convex extension),
  `supplementals_ext.tex:337-340`, and `supplementals_ext.tex:483-485`.
- **Note**: `supplementals_ext.tex:329` defines a convex extension of separation responses to
  be a **nonempty** convex set $K \neq \emptyset$ admitting an exact separation oracle consistent
  with those responses. Theorem B.2 and Lemma B.3
  claim that for any convex $C \subseteq B(R)$ and any $\eta$-approximate separation oracle,
  Procedure 5 produces responses with a convex extension $K$ (specifically
  $K_t \cap C$) satisfying $C_{-\eta} \subseteq K \subseteq C$, without assuming $C_{-\eta} \neq
  \emptyset$. When $\eta$ exceeds the inradius so that $C_{-\eta} = \emptyset$, a valid
  $\eta$-approximate separating hyperplane at $x_1 \notin C$ can place all of $C$ on the infeasible
  side, yielding $K_1 \cap C = \emptyset$ and leaving no nonempty convex extension $K \subseteq C$.
- **Counterexample**: `Papers.arxiv_2406_00576.thm_cvxExt_counterexample_emptyDeepInterior`
  (`Papers/arxiv_2406_00576/Counterexamples.lean`) constructs a compact convex ball $C =
  \overline{B}(c_0, \frac{1}{10}) \subseteq \overline{B}(0, 1)$ in $\mathbb{R}^2$ with $\eta = 3$
  ($C_{-3} = \emptyset$) and a valid $3$-approximate separation response at $x_1 = 0 \notin C$ for
  which $K_1 \cap C = \emptyset$ and no nonempty convex subset $K \subseteq C$ extends the output
  response.
- **Formalization**: `lemma_KConvExt` and `thm_cvxExt`
  (`Papers/arxiv_2406_00576/SeparationTransfer.lean`) include `(deepInterior C η).Nonempty`. In
  Theorems 2.6 and 2.7 (`thm_approxSep`, `thm_approxSep_general_deepFeas`, `thm_approxSep_general`),
  $(f, C) \in \mathcal{I}(M, R, \rho)$ and $0 \le \eta_C \le \rho$ imply `closedBall c₀ (ρ - η_C) ⊆
  deepInterior C η_C`, discharging `(deepInterior C η_C).Nonempty` automatically.

### 3. Auxiliary Minimizer Deepness in General-$Z$ Constrained Transfer (Theorem 2.7)

- **Source location**: `main.tex:312-319` and
  `supplementals_ext.tex:374-377` (proof sketch of `\label{thm:approxSep-general}`).
- **Note**: `main.tex:312` defines $\mathcal{I}^\star(M, R, \rho)$ as the subclass of
  $\mathcal{I}(M, R, \rho)$ in which a minimizer $x^\star$ of $f$ over $C \cap Z$ is $\rho$-deep in
  $C$ ($B(x^\star, \rho) \subseteq C$), and Theorem 2.7 assumes
  the exact algorithm $\mathcal{A}$ only has its guarantee over $\mathcal{I}^\star$. In the proof
  sketch (`supplementals_ext.tex:376`), the original minimizer $x^\star$ of $f$ over $C \cap Z$
  indeed lies in $K_{-(\rho - \eta_C)} \cap Z$, so $K \cap Z$ contains a $(\rho - \eta_C)$-deep
  feasible point; however, the minimizer $y^\star$ of the **perturbed** extension $F$ over $K \cap
  Z$ can move to a boundary point of $K \cap Z$ that is not $(\rho - \eta_C)$-deep in $K$, so $(F,
  K)$ need not belong to $\mathcal{I}^\star(M', R, \rho - \eta_C)$.
- **Counterexample**: `Papers.arxiv_2406_00576.thm_approxSep_general_counterexample_iStarOnly`
  (`Papers/arxiv_2406_00576/Counterexamples.lean`) constructs closed finite $Z \subseteq
  \overline{B}(0, 1) = C$ in $\mathbb{R}^2$, $(f, C) \in \mathcal{I}^\star(20, 1, \frac{1}{2})$, and
  a $2$-step algorithm with `err = 0` on $\mathcal{I}^\star(M', 1, \frac{1}{2})$ ($\eta_f = 1$,
  $\eta_C = 0$) where `approxToExactConstrAlg` outputs $\bar{x} \in C \cap Z$ with $f(\bar{x}) = 20
  > \mathrm{OPT}(f, C) + 0 + 4 \eta_f T = 8$.
- **Formalization**: `SeparationTransfer.lean` proves both natural formulations:
  `thm_approxSep_general_deepFeas` (when $\mathcal{A}$ has its exact guarantee on the deeply
  feasible class `InClassIDeepFeas Z M' R (ρ - η_C)`, matching the proof sketch's invariant
  $K_{-(\rho - \eta_C)} \cap Z \neq \emptyset$) and `thm_approxSep_general` (when $\mathcal{A}$ has
  its guarantee only on `InClassIStar Z M' R (ρ - η_C)`, under `IsClosed Z` and `C ∩ Z ⊆
  deepInterior C ρ`).

### 4. Constants and Boundary Slack in the $(\delta, L)$-Oracle Comparison (Appendix C)

- **Source location**: `supplementals_ext.tex:501-509` and `supplementals_ext.tex:517-524` (comparison with
  Devolder, Glineur, and Nesterov, *Mathematical Programming* 146 (2014), 37–75).
- **Note**:
  1. At `supplementals_ext.tex:520-521`, converting an $\eta$-approximate first-order pair $(\hat{f},
     \hat{g})$ of an $M$-Lipschitz convex function on $B(R)$ into a $(\delta, L)$-pair is stated
     with shift $\tilde{f} = \hat{f} - \frac{3}{2}\eta$ and noise $\delta = 3\eta + \frac{M^2}{L}$.
     Because $|\hat{f} - f(y)| \le \eta$ and $|\langle \hat{g} - g, x - y\rangle| \le
     \frac{\eta}{2R}\cdot 2R = \eta$ can reinforce each other on $B(R)$, the lower inequality
     $\tilde{f} + \langle \tilde{g}, x - y\rangle \le f(x)$ requires shifting by $2\eta$ rather than
     $\frac{3}{2}\eta$; moreover, bounding $2M\|x - y\|$ via $2Mr \le \frac{L}{2}r^2 +
     \frac{2M^2}{L}$ yields $\frac{2M^2}{L}$ rather than $\frac{M^2}{L}$ (so $\delta = 4\eta +
     \frac{2M^2}{L}$).
  2. At `supplementals_ext.tex:523`, converting a $(\delta, L)$-oracle into an $\eta$-approximate
     oracle with $\eta = \max(\delta, 2R\sqrt{2\delta L})$ cites eq. (8) of Devolder, Glineur, and
     Nesterov (2014). Equation (8) of Devolder, Glineur, and Nesterov (2014) uses the $(\delta, L)$
     upper bound at step length $\sqrt{2\delta / L}$ in arbitrary directions on $\mathbb{R}^d$; when
     Definition C.1 restricts $x \in B(R)$, outward
     directions at boundary query points $y \in \partial B(R)$ are not tested inside $B(R)$, so
     $\|\tilde{g} - g\|$ can exceed $\sqrt{2\delta L}$.
- **Counterexamples**:
  - `Papers.arxiv_2406_00576.devolder_lipschitz_counterexample_shift_three_halves`
    (`Papers/arxiv_2406_00576/Counterexamples.lean`): disproves the $\frac{3}{2}\eta$ shift on
    $B(1) \subseteq \mathbb{R}^2$.
  - `Papers.arxiv_2406_00576.devolder_lipschitz_counterexample_delta_M_sq_div_L`
    (`Papers/arxiv_2406_00576/Counterexamples.lean`): disproves $\delta = 3\eta + \frac{M^2}{L}$
    at $\eta = 0$ on $f(x) = \|x\|$ over $B(2) \subseteq \mathbb{R}^2$.
  - `Papers.arxiv_2406_00576.approxFOO_of_devolder_counterexample_boundary`
    (`Papers/arxiv_2406_00576/Counterexamples.lean`): disproves the unguarded boundary conversion at
    $y = e_0 \in \partial B(1) \subseteq \mathbb{R}^2$.
- **Formalization**: `devolder_of_approxFOO_lipschitz`
  (`Papers/arxiv_2406_00576/SeparationTransfer.lean`) proves the reduction with $\tilde{f} = \hat{f}
  - 2\eta$ and $\delta = 4\eta + \frac{2M^2}{L}$ (alongside `devolder_of_approxFOO_smooth` with
  $\delta = 4\eta$), while `approxFOO_of_devolder_univ` and `approxFOO_of_devolder_ball` prove the
  converse reduction for global $(\delta, L)$-pairs on $\mathbb{R}^d$ and for ball-restricted
  $(\delta, L)$-pairs satisfying the interior slack $\delta \le \frac{L}{2}(R - \|y\|)^2$.

## Source & Attribution

- **Title**: *A Universal Transfer Theorem for Convex Optimization Algorithms Using Inexact First-order Oracles*
- **Author(s)**: Phillip Kerger, Marco Molinaro, Hongyi Jiang, Amitabh Basu
- **Copyright**: Copyright © 2024 Phillip Kerger, Marco Molinaro, Hongyi Jiang, Amitabh Basu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.00576 (`arXiv:2406.00576v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint (`arXiv:2406.00576v1`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: Covers all compiled definitions, procedures, lemmas, theorems,
  illustrative subgradient transfer bounds, and appendix comparisons of `arXiv:2406.00576v1`
  (`main.tex`, `smooth_ext_app.tex`, and `supplementals_ext.tex`) on the Euclidean space carrier
  `EuclideanSpace ℝ (Fin d)`, reusing upstream Hilbert subdifferentials
  (`Optimization.hilbertSubdiff`, `Optimization.subdiffOn`), metric projections and projected
  subgradient trajectories (`Optimization.metricProj`, `Optimization.projSubgradStep`), Moreau
  envelopes (`Optimization.moreauEnvelope`), uniform ball measures and randomized ball smoothing
  (`TauCeti.Probability.uniformBallMeasure`, `NonsmoothOptimization.ballSmoothedFun`), and
  Dobrushin maximal couplings (`ProbabilityTheory.dobrushinCoupling`).
- **Statement notes**: Several theorems in `arXiv:2406.00576v1` require explicit domain,
  query-containment, or deep-feasibility hypotheses (such as `X ⊆ Metric.closedBall 0 R`,
  `IsClosed X`, `QueriesInBall R alg`, nonemptiness of `C_{-η}`, and deep feasibility vs. deep
  minimizer attainment on `K ∩ Z`), as well as adjusted constants and interior slack in the
  Devolder–Glineur–Nesterov `(δ, L)`-oracle comparison; each adjustment is documented with a
  two-dimensional counterexample in `## Formalization Notes`.

## Module Map

| Module | Contents & Source Correspondence (`arXiv:2406.00576v1`) |
|:--- |:--- |
| `Papers/arxiv_2406_00576/Defs.lean` | Euclidean `M`-Lipschitz and `α`-smooth predicates (`IsMLipschitz`, `IsAlphaSmooth`), exact and `η`-approximate first-order oracles (`def:approxFOO`: `IsApproxFirstOrderPair`, `IsApproxFirstOrderOracle`), `η`-approximate separation oracles and `δ`-deep interiors (`def:approxSep`, `def:delta-deep-feasible`: `IsApproxSepResponse`, `IsApproxSepOracle`, `deepInterior`), Devolder–Glineur–Nesterov `(δ, L)`-oracles (`def: devolder inexact oracle`: `IsDevolderPairOn`, `IsDevolderOracleOn`), instance classes (`InClassF0`, `InClassF1`, `InClassI`, `InClassIStar`, `InClassIDeepFeas`), online extension predicates, adaptive `T`-step black-box algorithms (`FirstOrderAlg`, `ConstrainedFirstOrderAlg`), and Figure 1 non-extensibility (`fig:approx-info-nonconvex`: `figure1_approx_info_not_convex_extensible`). |
| `Papers/arxiv_2406_00576/LipschitzTransfer.lean` | Section 3 nonsmooth online extension and universal black-box transfer: pointwise maximum upgrade (`lemma:finalFunc`: `lemma_finalFunc`), causal downward-shifted max-affine filter (`proc:lipExt`: `lipExtFilter`, `lipExtShift`, `lipExtFt`, `lipExtPairs`), extension and approximation invariants (`lemma:FtExt`, `lemma:FtApprox`: `lemma_FtExt`, `lemma_FtApprox`), online Lipschitz-convex extensibility (`thm:LipExt`: `thm_LipExt`), black-box wrapper (`proc:optimization`: `approxToExactAlg`), universal nonsmooth transfer (`thm:main`: `thm_main`, `thm_main_sInf`), and Remark 2.4 variable-accuracy transfer (`thm_main_variable_eta`, `thm_main_variable_eta_stepOracles`). |
| `Papers/arxiv_2406_00576/RandomizedSmoothing.lean` | Section 4 and Appendix A.1 localized ball smoothing of almost-smooth convex functions: local ball invariance of values and gradients (`ballSmoothedFun_eq_of_eqOn_closedBall`, `gradient_ballSmoothedFun_eq_of_eqOn_closedBall`), subgradient and smoothed-gradient closeness (`lemma:gradFG`: `lemma_gradFG_subgrad`, `lemma_gradFG_hilbertSubdiff`, `lemma_gradFG_smoothed`), Dobrushin maximal coupling and Euclidean ball-overlap bound (`lemma:totalVarBall`: `lemma_totalVarBall`, `exists_coupling_uniformBallMeasure`), and `O(√(α ε d) / r + α √d)` smoothness (`lemma:smoothing`: `lemma_smoothing`, `lemma_smoothing_onBall`, `lemma_smoothing_general`). |
| `Papers/arxiv_2406_00576/SmoothTransfer.lean` | Section 4 and Appendix A.2 smooth online extension and universal black-box smooth transfer: Moreau–Baillon–Haddad global smooth Lipschitz convex extension (`exists_global_isAlphaSmooth_isMLipschitz_extension`), protected-ball piecewise-affine invariants (`proc:smoothExt`, `lemma:smoothFt`: `smoothExtFilter`, `lemma_smoothFt`), online smooth extensibility (`thm:smoothExt`: `thm_smoothExt_onBall`, `thm_smoothExt`), universal smooth transfer (`thm:smooth-main`: `thm_smooth_main`, `thm_smooth_main_sInf`), unconstrained counterexample (`thm_smooth_main_counterexample_univ`), and `d = 2` mixed-integer witness (`thm_smooth_main_intended_domain_witness_d2`). |
| `Papers/arxiv_2406_00576/SeparationTransfer.lean` | Section 2.1, Appendix B, and Appendix C constrained optimization and `(δ, L)`-oracle comparisons: online hyperplane-rotation separation filter (`proc:convExt`, `lemma:KConvExt`, `thm:cvxExt`: `convExtFilter`, `lemma_KConvExt`, `thm_cvxExt`), Basu (2023) deep-interior objective bound (`exists_deepInterior_apply_le_optVal_add`), constrained black-box transfer (`proc:constrained optimization`, `thm:approxSep`, `thm:approxSep-general`: `approxToExactConstrAlg`, `thm_approxSep`, `thm_approxSep_general_deepFeas`, `thm_approxSep_general`), and two-way `(δ, L)`-oracle reductions (`devolder_of_approxFOO_smooth`, `devolder_of_approxFOO_lipschitz`, `approxFOO_of_devolder_univ`, `approxFOO_of_devolder_ball`). |
| `Papers/arxiv_2406_00576/Counterexamples.lean` | Two-dimensional counterexamples on `EuclideanSpace ℝ (Fin 2)` establishing the necessity of amended hypotheses in `## Formalization Notes`, black-box projected subgradient rate transfer (`thm_main_projected_subgradient`), and non-degenerate `d = 2` intended-domain witnesses (`thm_main_intended_domain_witness_d2`, `thm_approxSep_intended_domain_witness_d2`, `thm_approxSep_general_intended_domain_witness_d2`). |
