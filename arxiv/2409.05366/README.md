# Asymptotic Symmetry of Solutions for Reaction-Diffusion Equations via Elliptic Geometry

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, `module` system) of Baiyu Liu and Wenlong Yang,
*"Asymptotic symmetry of solutions for reaction-diffusion equations via elliptic geometry"*
(`arXiv:2409.05366v1`).

## Formalization Notes

The notes below record statement discrepancies and minor exposition clarifications encountered when
formalizing Baiyu Liu and Wenlong Yang, *"Asymptotic symmetry of solutions for reaction-diffusion
equations via elliptic geometry"*, `arXiv:2409.05366v1` (`main.tex`). Numbering below follows the
section-based counters of `main.tex` (Theorem 1.1 in Section 1; Lemmas 2.1–2.2 in Section 2;
Lemmas 3.1–3.3 in Section 3; and Lemmas 5.1–5.3 in the Appendix, Section 5).

### 1. Note

#### Item 1: Appendix, Lemma 5.3 and Equation (5.11) (`main.tex` lines 763–849, `arXiv:2409.05366v1`)

- **Compiled source statement (`arXiv:2409.05366v1`)**: For a sequence $t_k \to \infty$, setting
  $M := \sup \{\lVert u(\cdot, t)\rVert_{L^\infty} : t > 0\}$, $u_k(x, t) = u(x, t + t_k - 1)$,
  and $f_k(\lvert x \rvert, u, t) = f(\lvert x \rvert, u, t + t_k - 1)$, Lemma 5.3 states that
  there exist $u_\infty \in C^{2,1}(B_1(0) \times [1 - \varepsilon_0, 1 + \varepsilon_0])$ and
  $f_\infty \in C((0, 1) \times [-M, M] \times [1 - \varepsilon_0, 1 + \varepsilon_0])$ such that
  $u_k \to u_\infty$ in $C^{2,1}(B_1(0) \times [1 - \varepsilon_0, 1 + \varepsilon_0])$ and
  $f_k \to f_\infty$ in $C((0, 1) \times [-M, M] \times [1 - \varepsilon_0, 1 + \varepsilon_0])$
  as $k \to \infty$, with $u_\infty$ solving the limiting Dirichlet problem (5.11) on
  $B_1(0) \times [1 - \varepsilon_0, 1 + \varepsilon_0]$.
- **Note**:
  1. **Subsequence extraction**: Arzelà–Ascoli compactness yields convergence along a strictly
     increasing subsequence $k_j = \sigma(j)$ rather than along the full sequence $k \to \infty$
     (consistent with the subsequent application in Section 4, `main.tex` line 504, which refers
     to convergent subsequences). Even when $u(\cdot, t_k)$ converges uniformly on
     $\overline{B_1(0)}$ along the full sequence $t_k$, $f_k(r, s, t)$ at values $s \neq u(x, t_k)$
     need not converge without passing to a subsequence.
  2. **Positive $u$-domain $(0, M']$ vs. $[-M, M]$**: Condition `(F2)` (`main.tex` lines 121–126)
     imposes parabolic Hölder continuity in $(r, t)$ only for $u \in (0, \infty)$, whereas `(F1)`
     controls only Lipschitz variation in $u$ at a fixed $(r, t)$. On $[-M, 0]$, $f(r, u, t)$ may
     oscillate arbitrarily rapidly in $t$ while satisfying `(F1)`, `(F2)`, and `(F3)`, preventing
     even subsequential uniform convergence on $(0, 1) \times [-M, M] \times [1 - \varepsilon_0,
     1 + \varepsilon_0]$. Since $u > 0$ on $B_1(0) \times (0, \infty)$, only positive values of the
     second argument enter the PDE and comparison arguments.
  3. **Interior $C^{2,1}$ convergence on compact subsets of $B_1(0)$**: Interior parabolic
     Schauder estimates on $B_1(0) \times [1 - \varepsilon_0, 1 + \varepsilon_0]$ yield uniform
     $C^{2,1}$ convergence on $\overline{B_R(0)} \times [1 - \varepsilon_1, 1 + \varepsilon_1]$
     for every $R \in (0, 1)$ and $\varepsilon_1 = \min(\varepsilon_0 / 4, 1 / 4) \in (0,
     \varepsilon_0)$, together with global $C^0$ uniform convergence on $\overline{B_1(0)} \times
     [1 - \varepsilon_1, 1 + \varepsilon_1]$.
- **Counterexamples in Lean (`Papers/arxiv_2409_05366/Witnesses.lean`)**:
  - `Papers.arxiv_2409_05366.counterexample_no_full_seq_convergence` (`oscPosNonlinearity`):
    constructs, for every $N \ge 2$, a nonlinearity and positive bounded solution on
    $B_1(0) \times (0, \infty)$ with supremum $M = 1$ satisfying `(F1)`, `(F2)`, `(F3)`, bounded
    nonnegative $\partial_t u$, bounded $\nabla u$, and uniform convergence $u(\cdot, t_k) \to
    \varphi \in \omega(u)$ along $t_k = e^{k\pi/2} - 1$, such that $f_k(1/2, s_0, 1)$ with
    $s_0 \in (0, 1)$ has no limit along the full sequence $k \to \infty$.
  - `Papers.arxiv_2409_05366.counterexample_no_subseq_convergence_on_neg_u`
    (`oscNegNonlinearity`): constructs, for every $N \ge 2$, a nonlinearity and positive bounded
    solution with supremum $M = 1$ satisfying all standing hypotheses of Theorem 1.1 such that
    along $t_k = \sqrt{2\pi k} + 1$, no subsequence $f_{\sigma(j)}$ converges uniformly on
    $(0, 1) \times [-1, 1] \times [1 - \varepsilon_0, 1 + \varepsilon_0]$ for any
    $\varepsilon_0 > 0$.
- **Formalized statement (`Papers/arxiv_2409_05366/ShiftedLimits.lean`)**:
  `Papers.arxiv_2409_05366.exists_subseq_shifted_reactionDiffusion_limit` and
  `Papers.arxiv_2409_05366.exists_limit_cylinder_of_mem_omegaLimitSet` establish existence of a
  strictly increasing subsequence $\sigma : \mathbb{N} \to \mathbb{N}$, a limit solution
  $u_\infty \in C^{2,1}(B_1(0) \times [1 - \varepsilon_1, 1 + \varepsilon_1]) \cap
  C(\overline{B_1(0)} \times [1 - \varepsilon_1, 1 + \varepsilon_1])$, and a limit nonlinearity
  $f_\infty$ such that $u_{\sigma(j)} \to u_\infty$ uniformly on $\overline{B_1(0)} \times
  [1 - \varepsilon_1, 1 + \varepsilon_1]$ and in $C^{2,1}(\overline{B_R(0)} \times
  [1 - \varepsilon_1, 1 + \varepsilon_1])$ for every $R \in (0, 1)$, while $f_{\sigma(j)} \to
  f_\infty$ uniformly on $(0, 1) \times (0, M'] \times [1 - \varepsilon_1, 1 + \varepsilon_1]$ for
  every $M' > 0$. This suffices without modification for every step of Theorem 1.1.

### 2. Formalization Notes

- **Narrow-region domain and $\lambda$-independent width (Lemma 3.1, `main.tex` lines 295–350 & 597, `arXiv:2409.05366v1`)**:
  Lemma 3.1 states the asymptotic narrow region principle for a narrow region $\Omega$ contained in
  the spherical annulus around $e_\lambda$ of width $\delta$, and Step 2 (`main.tex` line 597)
  applies Lemma 3.1 to the proper open narrow subset $\Sigma_\lambda \setminus
  \overline{V_{\lambda_0 + l}}$. In `MaximumPrinciples.lean`,
  `Papers.arxiv_2409_05366.liminf_nonneg_of_narrow_annulus` states the principle for any open
  subset $\Omega$ of a spherical shell $\{x \mid R_0 < \lvert x - e_0 \rvert < R_0 + \delta\}$
  with barrier $\sin((\lvert x - e_0 \rvert - R_0) / \delta + \pi / 2)$ and explicit
  $\lambda$-independent width threshold $\delta^* = (2 \max(0, C) + 2)^{-1/2}$
  (`narrowWidthThreshold`), covering both Step 1 ($\Omega = \Sigma_\lambda$ for $\lambda$ near $1$)
  and Step 2 ($\Omega = \Sigma_\lambda \setminus \overline{V_{\lambda_0 + l}}$).
- **Ruling out $z_{\lambda_0, \infty} \equiv 0$ under weak monotonicity `(F3)` (Equation (4.18), `main.tex` lines 554–558, `arXiv:2409.05366v1`)**:
  Equation (4.18) is formalized verbatim in
  `Papers.arxiv_2409_05366.conformal_nonlinearity_eq_of_comparedSol_eq_zero`. Because `(F3)` is
  formalized in standard non-increasing form ($\le$), which permits conformally invariant
  nonlinearities where both sides of (4.18) are equal, Step 2 rules out the case
  $z_{\lambda_0, \infty} \equiv 0$ unconditionally via the Dirichlet boundary limit $x \to e_1 \in
  \partial B_1(0)$ (`Papers.arxiv_2409_05366.not_psiLambda_eq_zero_on_ellipticCap`), where
  $\varphi(e_1) = 0$ and $\varphi(e_1^{\lambda_0}) > 0$ (as in Step 1, `main.tex` line 453).
- **Dimension range $N \ge 2$ (`main.tex` lines 73, 90, 646, `arXiv:2409.05366v1`)**:
  Line 646 writes $N \ge 3$ when motivating the stereographic projection in the Appendix, whereas
  Section 1 (`main.tex` lines 73, 90) and Theorem 1.1 hold for all $N \ge 2$. All formalized
  definitions, lemmas, and theorems cover every $N \ge 2$.
- **Conformal time-factor exponents in Lemma 2.1 (`main.tex` line 231, `arXiv:2409.05366v1`)**:
  In the intermediate display on `main.tex` line 231, the prefactor multiplying
  $\partial_t v(y, t)$ prints $\bigl((1 + \lvert x \rvert^2)/2 - (1 + \lvert x^\lambda \rvert^2)/2\bigr)$
  without squaring the two conformal factors. With the exact squared factors
  $\bigl((1 + \lvert x \rvert^2)/2\bigr)^2 - \bigl((1 + \lvert x^\lambda \rvert^2)/2\bigr)^2 \ge 0$
  on $\Sigma_\lambda$ and $\partial_t u \ge 0$, Equation (2.14) follows intact
  (`EllipticComparison.lean`: `parabolic_ineq_comparedSol_on`).
- **Time-derivative difference term in Step 2 (Equation (4.18), `main.tex` lines 549–557, `arXiv:2409.05366v1`)**:
  When $z_{\lambda_0, \infty} \equiv 0$, subtracting Equations (4.16) and (4.17) leaves the
  time-derivative term
  $\bigl(((1 + \lvert x \rvert^2)/2)^2 - ((1 + \lvert x^{\lambda_0} \rvert^2)/2)^2\bigr)
  \partial_t v_\infty(x, t)$ beside the nonlinearity difference (written on `main.tex` line 551
  as $((1 + \lvert x^\lambda \rvert^2)/2)^2 \partial_t w_{\lambda_0, \infty}(x^\lambda, t)
  \equiv 0$). Since $\lvert x \rvert > \lvert x^{\lambda_0} \rvert$ (Equation (2.6)),
  $\partial_t u_\infty \ge 0$, and `(F3)` hold simultaneously, both nonnegative terms vanish and
  Equation (4.18) holds verbatim (`MovingPlanes.lean`:
  `conformal_nonlinearity_eq_of_comparedSol_eq_zero`).
- **Uniform boundedness of $\{f_k\}$ (Lemma 5.3, `main.tex` lines 780–781, `arXiv:2409.05366v1`)**:
  `main.tex` line 780 deduces uniform boundedness of $\{f_k\}$ from continuity on $Q_u$, whereas
  `(F1)` and `(F2)` alone permit growth as $t \to \infty$. Under `IsReactionDiffusionSolution f u`
  and uniform bounds on $u$ and $\partial_t u$, `ParabolicCompactness.lean`
  (`exists_ReactionDiffusion_rhs_bound`) derives a uniform global bound on $\partial_t u - \Delta u$
  by pairing the PDE with a fixed smooth spatial bump function and integrating $\Delta u$ by
  parts, extending to $f(r, s, t)$ via `(F1)`.

## Source & Attribution

- **Title**: *Asymptotic symmetry of solutions for reaction-diffusion equations via elliptic geometry*
- **Author(s)**: Baiyu Liu, Wenlong Yang
- **Copyright**: Copyright © 2024 Baiyu Liu, Wenlong Yang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.05366 (`arXiv:2409.05366v1`); arXiv math.AP (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All declarations reside inside `namespace Papers.arxiv_2409_05366` and are proved unconditionally
  under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`
  placeholders and no external axiomatized theorems or conjectures.
- Every definition, lemma, and theorem is formalized for all dimensions `N ≥ 2` on canonical
  `EuclideanSpace ℝ (Fin N)` carriers using Mathlib and TauCeti calculus, Laplacian, heat-kernel,
  and parabolic Schauder infrastructure.
- For the appendix sequence-convergence lemma (Lemma 5.3), the formalization proves the corrected
  subsequential limit on positive reaction values together with explicit counterexamples to
  full-sequence convergence and convergence on negative values; see `## Formalization Notes` for
  details.

## Module Map

- [Papers/arxiv_2409_05366.lean](Papers/arxiv_2409_05366/): top-level umbrella module
  re-exporting all nine formalization modules.
- [Papers/arxiv_2409_05366/EllipticGeometry.lean](Papers/arxiv_2409_05366/EllipticGeometry.lean):
  `IsParabolicC21On`, `IsReactionDiffusionSolution`, `omegaLimitSet`, nonlinearity conditions
  `(F1)`–`(F3)`, elliptic metric geometry (`geodesicPlane`, `ellipticCap`, `ellipticReflect`),
  conformal weight and comparison functions (`weightedSol`, `reflectedDiff`, `comparedSol`,
  `psiLambda`, `secantCoeff`), and Lemma 5.1.
- [Papers/arxiv_2409_05366/EllipticComparison.lean](Papers/arxiv_2409_05366/EllipticComparison.lean):
  conformal Laplace–Beltrami equation for `v`, Kelvin-transform invariance under `ellipticReflect`
  (Lemma 5.2), parabolic comparison inequality for `z_λ` (Lemma 2.1), and boundary outer normal
  derivative identity on `T_λ` (Lemma 2.2).
- [Papers/arxiv_2409_05366/MaximumPrinciples.lean](Papers/arxiv_2409_05366/MaximumPrinciples.lean):
  asymptotic narrow region principle on narrow annular regions (Lemma 3.1), strong parabolic
  maximum principle for bounded zeroth-order coefficients (Lemma 3.2), and parabolic Hopf
  boundary-point lemma (Lemma 3.3).
- [Papers/arxiv_2409_05366/CaloricSmoothing.lean](Papers/arxiv_2409_05366/CaloricSmoothing.lean):
  interior caloric `C^{2,1}` space-time Lipschitz smoothing estimates
  (`caloric_interior_c21_lipschitz_bounds`).
- [Papers/arxiv_2409_05366/ParabolicCompactness.lean](Papers/arxiv_2409_05366/ParabolicCompactness.lean):
  parabolic `(α, α/2)`-Hölder bound, orbit relative compactness and sequential compactness of
  `omegaLimitSet u`, automatic uniform right-hand side bounds
  (`exists_ReactionDiffusion_rhs_bound`), and interior inhomogeneous heat `C^{2+α, 1+α/2}` bounds
  (`inhomogeneous_heat_interior_c2alpha_bounds`) via `TauCeti.radialRetraction` and
  `TauCeti.heatDuhamelPotentialL`.
- [Papers/arxiv_2409_05366/ShiftedLimits.lean](Papers/arxiv_2409_05366/ShiftedLimits.lean):
  repaired Appendix Lemma 5.3 (`exists_subseq_shifted_reactionDiffusion_limit`) and `ω`-limit
  cylinder extraction (`exists_limit_cylinder_of_mem_omegaLimitSet`).
- [Papers/arxiv_2409_05366/MovingPlanes.lean](Papers/arxiv_2409_05366/MovingPlanes.lean):
  elliptic-cap specializations of Lemmas 3.2–3.3, Step 1 initialization near `λ = 1`
  (`psiLambda_nonneg_near_one`), `stoppingPosition`, Step 2 conformal nonlinearity identity and
  left-shift continuation, `λ → 0⁺` reflection inequality, and `O(N)` radial symmetry
  (`radial_of_reflection_le`).
- [Papers/arxiv_2409_05366/AsymptoticSymmetry.lean](Papers/arxiv_2409_05366/AsymptoticSymmetry.lean):
  `radialProfile`, `stoppingPosition_eq_zero`, interior `C^2` regularity
  (`contDiffAt_two_of_mem_omegaLimitSet`), Hopf normal derivative bounds on `T_λ`
  (`normalDeriv_conformal_pos_on_geodesicPlane`), `asymptotic_symmetry_and_monotonicity`,
  Theorem 1.1 (`main_theorem`), and positive non-stationary witness check
  (`main_theorem_witnessSol`).
- [Papers/arxiv_2409_05366/Witnesses.lean](Papers/arxiv_2409_05366/Witnesses.lean): non-stationary
  positive radial solution `witnessSol N` inhabiting all Theorem 1.1 hypotheses for every `N ≥ 2`,
  plus the genuine-carrier counterexamples for Lemma 5.3
  (`counterexample_no_full_seq_convergence` and `counterexample_no_subseq_convergence_on_neg_u`).
