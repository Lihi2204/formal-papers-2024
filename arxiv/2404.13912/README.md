# Linear Convergence Results for Inertial Type Projection Algorithm for Quasi-Variational Inequalities

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **arXiv:2404.13912v1** under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record two localized mathematical discrepancies encountered while formalizing
Yonghong Yao, Lateef O. Jolaoso, and Yekini Shehu, *Linear Convergence Results for Inertial Type
Projection Algorithm for Quasi-Variational Inequalities* (`arXiv:2404.13912v1`, compiled source
`Inertial_type_QVI.tex`), together with concrete counterexamples on
`EuclideanSpace ℝ (Fin 2)` in `Papers/arxiv_2404_13912/Errata.lean` and sharp amended formulations
in `Papers/arxiv_2404_13912/MovingSetQVI.lean` and `Papers/arxiv_2404_13912/InertialProjection.lean`.

---

### 1. Moving-Set Contraction Bound in Corollary 3.4

- **Compiled source location (`arXiv:2404.13912v1`)**: Section 3 (Main Results), unlabelled
  Corollary 3.4, `Inertial_type_QVI.tex` lines 378–381 (and preceding paragraph, lines 375–376).
- **Description of discrepancy**:
  For a moving constraint set $K(x) := c(x) + K$ where $K \subseteq H$ is nonempty, closed, and
  convex and $c : H \to H$ is $\lambda$-Lipschitz ($\lambda \ge 0$), Nesterov and Scrimali (2011)
  show via firm nonexpansiveness of $\mathrm{Id} - P_K$ that the parametric projection satisfies the
  first inequality of Lemma 2.2 (`Inertial_type_QVI.tex` line 205) with the same modulus $\lambda$:

  $$\|P_{K(x)}(z) - P_{K(y)}(z)\| \le \|c(x) - c(y)\| \le \lambda \|x - y\|.$$

  However, Corollary 3.4 assumes only that $c$ is $\lambda$-Lipschitz and that $\gamma \ge 0$
  satisfies Assumption 3.1 (`Inertial_type_QVI.tex` line 242),

  $$\left|\gamma - \frac{\mu}{L^2}\right| < \frac{\sqrt{\mu^2 - L^2 \lambda (2 - \lambda)}}{L^2},$$

  without restating the second requirement $\lambda + \sqrt{1 - \mu^2 / L^2} < 1$ of Lemma 2.2
  (or $\lambda < 1$). Because the step-size condition of Assumption 3.1 arises by squaring
  $\sqrt{1 - 2\mu\gamma + \gamma^2 L^2} < 1 - \lambda$ and $\lambda(2 - \lambda) =
  1 - (\lambda - 1)^2$ is symmetric around $\lambda = 1$, the radicand
  $\mu^2 - L^2 \lambda(2 - \lambda)$ is again strictly positive for $\lambda > 1 + \sqrt{1 - \mu^2 / L^2}$
  (in particular, for every $\lambda \ge 2$), where $1 - \lambda < 0$ and the forward-backward map
  fails to contract.
- **Concrete counterexample (`Papers/arxiv_2404_13912/Errata.lean`)**:
  On $H = \mathrm{EuclideanSpace}\;\mathbb{R}\;(\mathrm{Fin}\;2)$ with base set
  $K = \overline{B}(0, 1) = \mathrm{Metric.closedBall}\;0\;1$, center map $c(x) = 2x$ ($\lambda = 2$),
  operator $\mathcal{A} = \mathrm{id}$ ($\mu = L = 1$), step size $\gamma = 1$, constant relaxation
  $\theta_k \equiv 1/2$ ($a = b = 1/2$), and initial point $z_{-1} = z_0 = 2 e_0$ where
  $e_0 = (1, 0)$:
  1. Every hypothesis stated in Corollary 3.4 holds: $\mu^2 - L^2 \lambda(2 - \lambda) = 1 > 0$ and
     $|\gamma - \mu / L^2| = |1 - 1| = 0 < 1 = \sqrt{1} / 1^2$
     (`Papers.arxiv_2404_13912.satisfiesQVIStepCondition_movingBall_two_smul`).
  2. Both $0$ and $e_0 \neq 0$ solve $\mathrm{QVI}(K(\cdot), \mathrm{id})$
     (`Optimization.isQuasiVariationalInequalitySol_planarMovingBall_two_smul_zero` and
     `Optimization.isQuasiVariationalInequalitySol_planarMovingBall_two_smul_single`, combined in
     `Papers.arxiv_2404_13912.movingSet_unbounded_and_nonunique_at_lam_two`), so solution
     uniqueness fails.
  3. Algorithm 1 produces the closed-form iterates $z_k = (1 + (3/2)^k) e_0$ and
     $x_k = (1 + 2(3/2)^k) e_0$ (`Papers.arxiv_2404_13912.inertialQVIZ_movingBall_two_smul`,
     `Papers.arxiv_2404_13912.inertialQVIX_movingBall_two_smul`), whose norms diverge geometrically to $+\infty$
     (`Papers.arxiv_2404_13912.movingSet_unbounded_and_nonunique_at_lam_two`).
- **Sharp amended statement (`Papers/arxiv_2404_13912/MovingSetQVI.lean`)**:
  Adding $\lambda + \sqrt{1 - \mu^2 / L^2} < 1$ gives unique solvability and linear convergence on
  every real Hilbert space (`Papers.arxiv_2404_13912.inertialQVI_movingSet_linear_convergence`). Equivalently,
  on any nontrivial real Hilbert space, simply adding $\lambda < 1$ alongside Assumption 3.1 implies
  $\lambda + \sqrt{1 - \mu^2 / L^2} < 1$ and yields unique solvability and linear convergence
  (`Papers.arxiv_2404_13912.inertialQVI_movingSet_linear_convergence_of_lt_one`).

---

### 2. Intermediate Lyapunov Constant and Initial Error Factor in the Proof of Theorem 3.3

- **Compiled source location (`arXiv:2404.13912v1`)**: Section 3 (Main Results), proof of
  Theorem 3.3, intermediate Lyapunov display (`Inertial_type_QVI.tex` lines 347–358) and subsequent
  error-decay displays (`Inertial_type_QVI.tex` lines 360–370).
- **Status of Theorem 3.3's statement**:
  The statement of Theorem 3.3 (`Inertial_type_QVI.tex` lines 282–285) holds unconditionally as
  written in `arXiv:2404.13912v1` and is proved without any added hypotheses in
  `Papers.arxiv_2404_13912.inertialQVI_linear_convergence` (`Papers/arxiv_2404_13912/InertialProjection.lean`).
- **Description of intermediate proof discrepancies**:
  1. In the intermediate Lyapunov display (lines 345–358), starting from the valid inequality on
     lines 345–346,

     $$\|x_{k+1} - x_*\|^2 + \|z_{k+1} - x_*\|^2 \le \big(\beta^2 + \theta_k(1 - \beta^2)\big)\|x_k - x_*\|^2 + \big(\beta^2 + (1 - \theta_k)(1 - \beta^2)\big)\|z_k - x_*\|^2,$$

     lines 347–354 majorize each of the three summands $\beta^2(\|x_k - x_*\|^2 + \|z_k - x_*\|^2)$,
     $b(1 - \beta^2)(\|x_k - x_*\|^2 + \|z_k - x_*\|^2)$, and
     $(1 - \beta^2)(1 - a)(\|x_k - x_*\|^2 + \|z_k - x_*\|^2)$ separately and then replace their
     sum on line 353 by $\varrho(\|x_k - x_*\|^2 + \|z_k - x_*\|^2)$ with the three-term maximum
     $\varrho := \max\{\beta^2, b(1 - \beta^2), (1 - \beta^2)(1 - a)\}$ (line 357) instead of
     bounding the two convex-combination coefficients on lines 345–346 directly by
     $\tilde{\varrho} := \max\{\beta^2 + b(1 - \beta^2), \beta^2 + (1 - a)(1 - \beta^2)\} \in (0, 1)$.
  2. In the final error-decay displays (lines 363–370), line 364 writes
     $\|x_0 - x_*\|^2 + \|z_0 - x_*\|^2 = 2\|x_0 - x_*\|^2$ (which does not hold when
     $x_0 = P_{K(z_0)}(z_0 - \gamma \mathcal{A}(z_0))$ lands at $x_*$ from $z_0 \neq x_*$), rather
     than applying the one-step projection contraction bound (`Inertial_type_QVI.tex` lines 313–316)
     at $k = 0$ (`y_{-1} = z_0`) to bound
     $\|x_0 - x_*\|^2 + \|z_0 - x_*\|^2 \le (1 + \beta^2)\|z_0 - x_*\|^2 \le 2\|z_0 - x_*\|^2$.
- **Concrete counterexamples (`Papers/arxiv_2404_13912/Errata.lean`)**:
  On $H = \mathrm{EuclideanSpace}\;\mathbb{R}\;(\mathrm{Fin}\;2)$ with constant constraint set
  $K(x) \equiv \overline{B}(0, 1)$ ($\lambda = 0$), $\mathcal{A} = \mathrm{id}$ ($\mu = L = 1$,
  unique QVI solution $x_* = 0$), $\theta_k \equiv 1/2$ ($a = b = 1/2$), and $z_{-1} = z_0 = \frac{1}{2} e_0$:
  1. For $\gamma = 1/5$, every hypothesis of Theorem 3.3 holds with $\beta = 4/5$ and displayed
     constant $\varrho = \max\{16/25, 9/50, 9/50\} = 16/25$, yet
     $\|x_0 - x_*\|^2 + \|z_0 - x_*\|^2 = 41/100$ and
     $\|x_1 - x_*\|^2 + \|z_1 - x_*\|^2 = 3321/10000 > 2624/10000 = \varrho(\|x_0 - x_*\|^2 + \|z_0 - x_*\|^2)$
     (`Papers.arxiv_2404_13912.not_lyapunov_contraction_paperLyapunovMaxFormula`).
  2. For $\gamma = 1$, every hypothesis of Theorem 3.3 holds with $x_0 = P_{\overline{B}(0, 1)}(0) = 0 = x_*$,
     giving $\|x_0 - x_*\|^2 = 0$, $\|x_0 - x_*\|^2 + \|z_0 - x_*\|^2 = 1/4 \neq 2\|x_0 - x_*\|^2$,
     and $\|z_1 - x_*\|^2 = 1/16 > 0 = 2 r^1 \|x_0 - x_*\|^2$ for every $r \in \mathbb{R}$
     (`Papers.arxiv_2404_13912.not_initial_norm_sq_bound_of_proj_eq_sol`).
- **Sharp repaired intermediate bounds (`Papers/arxiv_2404_13912/InertialProjection.lean`)**:
  Using `Papers.arxiv_2404_13912.inertialQVILyapunovRate β a b = max (β ^ 2 + b * (1 - β ^ 2)) (β ^ 2 + (1 - a) * (1 - β ^ 2))`
  (`∈ (0, 1)` for `0 ≤ β < 1` and `0 < a ≤ b < 1`) and `‖x_0 - x_*‖ ^ 2 ≤ β ^ 2 * ‖z_0 - x_*‖ ^ 2`
  yields the one-step Lyapunov contraction `Papers.arxiv_2404_13912.inertialQVI_lyapunov_succ_le` and the
  initial-distance geometric bound `Papers.arxiv_2404_13912.inertialQVI_explicit_rate_bound`, completing the
  unconditional proof of Theorem 3.3 (`Papers.arxiv_2404_13912.inertialQVI_linear_convergence`).

---

### Minor Typographical Notes (Handled Transparently)

The following minor typographical conventions in `Inertial_type_QVI.tex` do not affect mathematical
validity and are handled directly in the corresponding definitions:

- Lines 299–301 (first norm-difference display in the proof of Theorem 3.3): writes
  $w_k - \gamma \mathcal{A}(y_k)$ for $y_k - \gamma \mathcal{A}(y_k)$, and line 307 (the
  strong-monotonicity expansion immediately following) writes a minus sign before
  $\gamma(\mathcal{A}(x_*) - \mathcal{A}(y_k))$ while expanding
  $\|y_k - x_* - \gamma(\mathcal{A}(y_k) - \mathcal{A}(x_*))\|^2 = \|y_k - x_* + \gamma(\mathcal{A}(x_*) - \mathcal{A}(y_k))\|^2$.
- Line 375: cross-references the step-size condition of Assumption 3.1 where context points to the
  parametric projection Lipschitz inequality of Lemma 2.2.
- Lines 461–462: quantifies $\forall \tau \in [1, \infty)$ while writing $T$ in $\rho_s(T)$, and line
  469 writes $\theta_k = \frac{k}{5(k+1)}$ using 1-indexed MATLAB loop indices $k \ge 1$
  (represented 0-indexed on `ℕ` as `qviExptTheta k = (k + 1) / (5 * (k + 2))`).

## Source & Attribution

- **Title**: *Linear Convergence Results for Inertial Type Projection Algorithm for Quasi-Variational Inequalities*
- **Authors**: Yonghong Yao, Lateef O. Jolaoso, and Yekini Shehu
- **Copyright**: Copyright © 2024 Yonghong Yao, Lateef O. Jolaoso, and Yekini Shehu (retained under Creative Commons Attribution 4.0 International).
- **Source**: https://arxiv.org/abs/2404.13912 (`arXiv:2404.13912v1`, dated 2024-04-22)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is licensed without warranties of any kind pursuant to Section 5 (*Disclaimer of Warranties and Limitation of Liability*) of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2404_13912.lean` and `Papers/arxiv_2404_13912/*.lean`) and companion documentation (`README.md`) constitute an AI-generated formalization adapted from `arXiv:2404.13912v1`, translating and formalizing its mathematical definitions, iterative algorithms, statements, and proofs in Lean 4 (including statement repairs and planar counterexamples documented in `## Formalization Notes`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Boundary

Every mathematical definition, algorithm, preliminary lemma, main linear convergence theorem,
moving-set specialization, and analytical diagnostic formula in `arXiv:2404.13912v1` is formalized
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms,
zero `megatheorem` assumptions, and zero unproved conjecture hypotheses:

- **Hilbert-space generality**: Sections 1–3 are formalized over arbitrary real Hilbert spaces `H`
  (`[NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]`), without finite-dimensionality
  restrictions, and instantiated on both finite-dimensional `EuclideanSpace ℝ (Fin 2)` and
  infinite-dimensional $\ell^2(\mathbb{N})$ (`lp (fun _ : ℕ ↦ ℝ) 2`).
- **Numerical section scope (Section 4)**: All mathematical objects introduced in Section 4 —
  parametric functional-inequality feasible sets, QVILIB fixed-plus-moving affine/convex constraint
  decompositions, variational optimality and $\ell^\infty$ feasibility residual measures (with exact
  zero-residual solution equivalence and quantitative approximate-solution certificates), Dolan–Moré
  performance ratios and cumulative performance profiles, the experimental relaxation schedule
  $\theta_k$, and the experimental order of convergence (EOC) with asymptotic limit $1$ under
  geometric step decay — are formalized in `Papers/arxiv_2404_13912/NumericalMetrics.lean`. The
  empirical MATLAB R2023a (`fmincon` / `sqp`) solver runs, iteration counts, and execution-time
  tables and figures on external QVILIB test problems (Tables 1–2 and Figures 1–4) are numerical
  experiments rather than formal theorems.
- **Statement notes (`## Formalization Notes`)**: Theorem 3.3 holds unconditionally as stated in
  `arXiv:2404.13912v1`. Two localized Section 3 items — an omitted $\lambda + \sqrt{1 - \mu^2 / L^2} < 1$
  (or $\lambda < 1$) hypothesis in the moving-set specialization Corollary 3.4, and two intermediate
  Lyapunov constants inside the proof of Theorem 3.3 — are documented in `## Formalization Notes` together with
  planar counterexamples in `Papers/arxiv_2404_13912/Errata.lean` and sharp amended statements in
  `Papers/arxiv_2404_13912/MovingSetQVI.lean` and `Papers/arxiv_2404_13912/InertialProjection.lean`.

## Mathematical Overview

Given a real Hilbert space $H$, a $\mu$-strongly monotone and $L$-Lipschitz operator
$\mathcal{A} : H \to H$, and a set-valued constraint map $K : H \rightrightarrows H$ with nonempty
closed convex values, the quasi-variational inequality $\mathrm{QVI}(K, \mathcal{A})$ seeks
$x_* \in K(x_*)$ such that

$$\langle \mathcal{A}(x_*), x - x_* \rangle \ge 0 \quad \text{for all } x \in K(x_*).$$

Yao, Jolaoso, and Shehu (`arXiv:2404.13912v1`) study an inertial-type gradient projection scheme
initialized at $z_{-1} = z_0 \in H$ with relaxation parameters $0 < a \le \theta_k \le b < 1$ and
step size $\gamma \ge 0$:

$$y_{k-1} = z_k + \frac{1 - 2\theta_{k-1}}{\theta_{k-1}}(z_k - z_{k-1}), \qquad x_k = P_{K(y_{k-1})}\!\big(y_{k-1} - \gamma \mathcal{A}(y_{k-1})\big), \qquad z_{k+1} = (1 - \theta_k) z_k + \theta_k x_k.$$

Unlike classical inertial projection algorithms whose extrapolation weights lie in $[0, 1]$, the
inertial factor $(1 - 2\theta_{k-1}) / \theta_{k-1}$ spans $(-1, +\infty)$, taking negative values on
$\theta_{k-1} \in (1/2, 1)$ and arbitrarily large positive values on $\theta_{k-1} \in (0, 1/2)$.
Because the affine combination identity collapses $y_k$ to $(1 - \theta_k) x_k + \theta_k z_k$ for
all $k \ge 0$, the coupled error functional $V_k = \|x_k - x_*\|^2 + \|z_k - x_*\|^2$ contracts
geometrically whenever the parametric projection $x \mapsto P_{K(x)}(z)$ is $\lambda$-Lipschitz with
$\lambda + \sqrt{1 - \mu^2 / L^2} < 1$ and $\gamma$ lies in the open step-size window

$$\left|\gamma - \frac{\mu}{L^2}\right| < \frac{\sqrt{\mu^2 - L^2 \lambda (2 - \lambda)}}{L^2}.$$

## Section-to-Module Mapping

| Paper Section (`arXiv:2404.13912v1`) | Lean Module | Key Formalized Results |
|:--- |:--- |:--- |
| Reused QVI & Moving-Set Theory | `PaperLib/Optimization/QuasiVariationalInequality.lean` and `PaperLib/Optimization/VariationalAnalysis/{ProjectionComplement,MovingSetQVI}.lean` | Hilbert `Metric.nearestPointProj` and $\mathrm{Id} - P_C$ firm nonexpansiveness, `IsQuasiVariationalInequalitySol`, `qviForwardBackward`, Noor's fixed-point characterization, Noor–Oettli unique solvability (`existsUnique_isQuasiVariationalInequalitySol`), `movingSet`, Nesterov–Scrimali $1$-Lipschitz projection stability (`norm_nearestPointProj_movingSet_sub_le`), closed-ball radial projections, and planar threshold/multiplicity witnesses. |
| Sections 1 & 2 (Preliminaries, Eqs. (1)–(13), Def. 2.1, Lemmas 2.2–2.4) | `Papers/arxiv_2404_13912/Preliminaries.lean` | Stampacchia VI reduction (`isQuasiVariationalInequalitySol_const_iff`), Antipin/Mijajlović/Shehu iteration operators (`antipinGradProjStep`, `antipinExtragradStep`, `mijajlovicRelaxedStep`, `mijajlovicTwoStep`, `shehuInertialStep`), `IsLipschitzOperator`, metric projection characterizations, `qvi_existsUnique_of_proj_lipschitz`, `qvi_sol_iff_fixedPoint_forall_pos`, and Hilbert polarization/convex-combination identities. |
| Section 3 (Main Results, Assumption 3.1, Algorithm 1, Remarks 3.2 & 3.5(b), Theorem 3.3) | `Papers/arxiv_2404_13912/InertialProjection.lean` | `SatisfiesQVIStepCondition`, `inertialExtrapFactor` (bijection onto $(-1, +\infty)$, negative/positive regimes, $\theta = 1/3$ and $\theta = 1/2$ reductions), `inertialQVIPair` / `inertialQVIX` / `inertialQVIZ` / `inertialQVIY`, `inertialQVIY_eq_convex_comb`, `inertialQVILyapunovRate`, `inertialQVI_explicit_rate_bound`, unconditional `inertialQVI_linear_convergence`, and $\ell^2(\mathbb{N})$ witness `l2_inertialQVI_linear_convergence_witness`. |
| Section 3 Moving-Set Case (lines 375–381, Corollary 3.4) | `Papers/arxiv_2404_13912/MovingSetQVI.lean` | Moving-set recursion (`inertialQVIX_movingSet_zero`, `inertialQVIX_movingSet_succ`), repaired linear convergence theorems (`inertialQVI_movingSet_linear_convergence`, `inertialQVI_movingSet_linear_convergence_of_lt_one`), Stampacchia VI corollary (`inertialQVI_const_linear_convergence`), and planar / $\ell^2(\mathbb{N})$ moving-ball witnesses. |
| Section 4 (Numerical Examples, lines 396–533) | `Papers/arxiv_2404_13912/NumericalMetrics.lean` | `ineqFeasibleSet`, `qvilibFixedSet`, `qvilibMovingSet`, `qvilibFeasibleSet`, `qviOptMeasure`, `qviFeasMeasure`, `isQuasiVariationalInequalitySol_iff_opt_and_feas`, `approx_qvi_of_opt_and_feas_le`, Dolan–Moré `qviPerfRatio` and `qviPerfProfile`, `qviExptTheta` ($\in [1/10, 1/5]$, inertial factor $\in (3, 8]$), and `experimentalOrderOfConvergence` ($\to 1$ under geometric step decay). |
| Section 3 Counterexamples (`## Formalization Notes`) | `Papers/arxiv_2404_13912/Errata.lean` | Planar moving-ball $\lambda = 2$ non-uniqueness and divergence counterexample (`movingSet_unbounded_and_nonunique_at_lam_two`) and constant-ball counterexamples for intermediate Lyapunov displays (`not_lyapunov_contraction_paperLyapunovMaxFormula`, `not_initial_norm_sq_bound_of_proj_eq_sol`). |

## Verification

From the repository root, build, lint, and audit the axioms of the formalization with:

```bash
lake build --no-ansi -q \
  PaperLib.Optimization.VariationalAnalysis.ProjectionComplement \
  PaperLib.Optimization.VariationalAnalysis.MovingSetQVI \
  Papers.arxiv_2404_13912
lake exe runLinter --no-build \
  PaperLib.Optimization.VariationalAnalysis.ProjectionComplement \
  PaperLib.Optimization.VariationalAnalysis.MovingSetQVI \
  Papers.arxiv_2404_13912
lake exe axioms --module Papers.arxiv_2404_13912
```
