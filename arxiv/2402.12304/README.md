# Analysis of the Picard–Newton Iteration for the Navier–Stokes Equations (`arXiv:2402.12304`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical analysis, iteration operators, global stability bounds,
local quadratic convergence theorems, depth-$1$ Anderson acceleration residual bounds, and exact
analytical benchmark of `arXiv:2402.12304` (`arXiv:2402.12304v1`,
`PicardNewton_2_19_24.tex`), proved **under standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record two statement-level discrepancies encountered while formalizing
`PicardNewton_2_19_24.tex` (`arXiv:2402.12304v1`), together with a
minor sign note inside two intermediate error equations. All counterexamples are verified in
`Papers/arxiv_2402_12304/ErrataCounterexamples.lean` on the concrete two-dimensional divergence-free
Sobolev space $V = H^1_{0,\sigma}(B(0, 1))$ (`solenoidalH10Submodule ballTwo`) under standard Lean
axioms.

---

### 1. Lemma 3.1 (Section 3.1, lines 346 and 378–387 of `arXiv:2402.12304v1`) — Omitted $\nu^{-1}$ Factor on the Forcing Term

- **Source statement (`PicardNewton_2_19_24.tex`, lines 341–348)**:
  Under the uniqueness condition $\alpha < 1$ (where $\alpha = M \nu^{-2} \|f\|_{-1}$), Lemma 3.1
  displays
  $$\|\nabla \hat u_{k+1}\| \le \nu^{-1} \|f\|_{-1}, \qquad
    \|\nabla u_k\| \le \frac{1 + \alpha \nu^{-1}}{1 - \alpha} \|f\|_{-1}.$$
- **Derivation in the proof (`PicardNewton_2_19_24.tex`, lines 378–387)**:
  Line 378 establishes
  $$\nu \|\nabla u_{k+1}\|^2
    \le M \|\nabla u_{k+1}\|^2 \|\nabla \hat u_{k+1}\|
      + M \|\nabla \hat u_{k+1}\|^2 \|\nabla u_{k+1}\|
      + \|f\|_{-1} \|\nabla u_{k+1}\|.$$
  When dividing every term by $\nu \|\nabla u_{k+1}\|$ on line 382 and substituting
  $\|\nabla \hat u_{k+1}\| \le \nu^{-1} \|f\|_{-1}$ with $\alpha = M \nu^{-2} \|f\|_{-1}$, the first
  two right-hand terms become $\alpha \|\nabla u_{k+1}\|$ and $\alpha \nu^{-1} \|f\|_{-1}$, while
  the third term becomes $\nu^{-1} \|f\|_{-1}$ rather than $\|f\|_{-1}$. Rearranging
  $(1 - \alpha) \|\nabla u_{k+1}\| \le (1 + \alpha) \nu^{-1} \|f\|_{-1}$ yields the dimensionally
  homogeneous bound
  $$\|\nabla u_{k+1}\| \le \frac{1 + \alpha}{1 - \alpha} \nu^{-1} \|f\|_{-1}$$
  for every full-step iterate $u_{k+1}$ ($k \ge 0$). (In addition, at $k = 0$ the user-supplied
  initial guess $u_0$ is arbitrary prior to the first Picard–Newton step.)
- **Formalized statements and PDE counterexample**:
  - **Amended global bound for all $\nu > 0$**: `formNorm_le_of_isPicardNewtonStep_temamConst`,
    `formNorm_picardNewtonMap_le_temamConst`, and `formNorm_picardNewtonSeq_succ_le_temamConst`
    (along with general-$M$ counterparts `formNorm_le_of_isPicardNewtonStep`,
    `formNorm_picardNewtonMap_le`, and `formNorm_picardNewtonSeq_succ_le`) in
    `Papers/arxiv_2402_12304/SmallData.lean` prove
    $\|\nabla u_{k+1}\| \le \frac{1 + \alpha}{1 - \alpha} \nu^{-1} \|f\|_{V_h'}$ for all $\nu > 0$
    and all $k \in \mathbb{N}$.
  - **Regime $\nu \ge 1$**: `formNorm_picardNewtonMap_le_paper_temamConst_of_one_le_nu`
    (`formNorm_picardNewtonMap_le_paper_of_one_le_nu`) in `SmallData.lean` shows that whenever
    $\nu \ge 1$ (so $\nu^{-1} \le 1$), the printed expression
    $\frac{1 + \alpha \nu^{-1}}{1 - \alpha} \|f\|_{V_h'}$ also holds.
  - **Counterexample for $0 < \nu < 1$**: `lemma1_paper_bound_counterexample` in
    `Papers/arxiv_2402_12304/ErrataCounterexamples.lean` constructs on $V = H^1_{0,\sigma}(B(0, 1))$
    with $\nu = 1/4 > 0$ a forcing $f \in V'$ satisfying $\alpha < 1$ and an exact Algorithm 3.1
    trajectory $(u_k, \hat u_{k+1})_{k \in \mathbb{N}}$ for which
    $$\frac{1 + \alpha \nu^{-1}}{1 - \alpha} \|f\|_{V'} < \|\nabla u_k\|
      \qquad \text{for every } k \in \mathbb{N}$$
    (including all post-step iterates $u_{k+1}$).

---

### 2. Algorithm 4.3 Step 3 (Section 4.2, line 942 of `arXiv:2402.12304v1`) — Iterates Written in Place of Stage Residuals

- **Source text (`PicardNewton_2_19_24.tex`, Section 4.1 lines 834–845 vs. Section 4.2 line 942)**:
  Section 4.1 (Eqs. (4.1)–(4.2)) defines depth-$m$ Anderson acceleration
  $g_{AP}$ for $g_P$ via stage residuals $w_{k+1} = g_P(u_k) - u_k$, choosing affine weights to
  minimize the gradient norm of the combined residual. In Algorithm 4.3 (depth $m = 1$ with no
  relaxation, $\beta = 1$), Step 1 computes $\tilde u_{k+1} = g_P(u_k)$
  (stage residual $w_1 = \tilde u_{k+1} - u_k$) and Step 2 computes
  $\tilde{\tilde u}_{k+1} = g_P(\tilde u_{k+1})$ (stage residual
  $w_2 = \tilde{\tilde u}_{k+1} - \tilde u_{k+1}$). Minimizing
  $\|\nabla((1 - \alpha^{k+1}) w_2 + \alpha^{k+1} w_1)\|$ yields
  $$\alpha^{k+1}
    = \frac{(\nabla w_2, \nabla(w_2 - w_1))}{\|\nabla(w_2 - w_1)\|^2}.$$
  On line 942, Step 3 instead writes the stage iterates $\tilde{\tilde u}_{k+1}, \tilde u_{k+1}$ in
  place of the stage residuals $w_2, w_1$:
  $$\alpha_{\mathrm{lit}}^{k+1}
    = \frac{(\nabla \tilde{\tilde u}_{k+1}, \nabla(\tilde{\tilde u}_{k+1} - \tilde u_{k+1}))}
           {\|\nabla(\tilde{\tilde u}_{k+1} - \tilde u_{k+1})\|^2},$$
  which minimizes $\|\nabla((1 - \alpha') \tilde{\tilde u}_{k+1} + \alpha' \tilde u_{k+1})\|$ rather
  than the combined Picard residual norm.
- **Formalized definitions and PDE counterexample**:
  - **Both formulations formalized**: `Papers/arxiv_2402_12304/AndersonPicardNewton.lean` formalizes
    both the residual-minimizing formulation (`aaPicardWeight`, `aaPicardHalfStep`,
    `IsAAPicardNewtonStep`, matching `AndersonAcceleration.andersonStep` via
    `aaPicardHalfStep_eq_andersonStep`) and the literal printed Step 3 formula
    (`algAAPNLiteralWeight`, `algAAPNLiteralHalfStep`, `IsAAPicardNewtonLiteralStep`, including its
    unconditional half-step iterate-norm bound `formNorm_algAAPNLiteralHalfStep_le_dualFormNorm`).
  - **Counterexample to residual minimization**: `alg_aapn_step3_literal_counterexample` and
    `alg_aapn_step3_literal_vs_residual_ballTwo` in
    `Papers/arxiv_2402_12304/ErrataCounterexamples.lean` construct on $V = H^1_{0,\sigma}(B(0, 1))$
    at $\nu = 1$ a forcing $f \in V'$, a nonzero steady Navier–Stokes solution $u^* \in V$ with
    $\alpha < 1$, and an initial velocity $u_0 \in V$ such that $\tilde{\tilde u} \neq \tilde u$
    (so the denominator $\|\nabla(\tilde{\tilde u} - \tilde u)\|^2$ is strictly positive) and
    $$\|\nabla((1 - \alpha^{k+1}) w_2 + \alpha^{k+1} w_1)\|
      \le \|\nabla w_2\|
      < \|\nabla((1 - \alpha_{\mathrm{lit}}^{k+1}) w_2 + \alpha_{\mathrm{lit}}^{k+1} w_1)\|,$$
    confirming that $\alpha_{\mathrm{lit}}^{k+1}$ fails `IsAndersonMinimizer` on $(w_2, w_1)$.

---

### 3. Non-Statement Proof Note: Sign of the Quadratic Newton Remainder

- **Location**: Proof of Theorem 3.1 (Eq. (3.5), line 455 of
  `arXiv:2402.12304v1`) and proof of Theorem 3.4 (lines 589 and 600 of `arXiv:2402.12304v1`).
- **Note**: Subtracting Step 2 (Eq. (3.2)) from Eq. (2.6) gives
  $$b^*(u, u, v) - b^*(\hat u_{k+1}, u_{k+1}, v)
    - b^*(u_{k+1}, \hat u_{k+1}, v) + b^*(\hat u_{k+1}, \hat u_{k+1}, v)
    = b^*(\hat u_{k+1}, e_{k+1}, v) + b^*(e_{k+1}, \hat u_{k+1}, v)
      + b^*(\hat e_{k+1}, \hat e_{k+1}, v),$$
  so moving the quadratic term to the right-hand side produces $-b^*(\hat e_{k+1}, \hat e_{k+1}, v)$
  (`newton_step_error_eq_neg_sq` and `newton_step_linearized_error_eq` in `Defs.lean`) rather than
  $+b^*(\hat e_{k+1}, \hat e_{k+1}, v)$. Because the very next lines bound the right-hand side in
  absolute value via Eq. (2.5), all subsequent estimates and both theorem statements are
  unaffected.

## Source & Attribution

- **Title**: *Analysis of the Picard-Newton Iteration for the Navier-Stokes Equations: Global Stability and Quadratic Convergence*
- **Author(s)**: Sara Pollock, Leo G. Rebholz, Xuemin Tu, Mengying Xiao
- **Copyright**: Copyright © 2025 Sara Pollock, Leo G. Rebholz, Xuemin Tu, Mengying Xiao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.12304 (`arXiv:2402.12304`, staged TeX `PicardNewton_2_19_24.tex` corresponding to `arXiv:2402.12304v1`); DOI: https://doi.org/10.1007/s10915-025-02946-6; *Journal of Scientific Computing*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical scope**:
  - **Section 2 & Section 2.1**: Sobolev velocity/pressure spaces $X = H^1_0(\Omega)^d$,
    $Q = L^2_0(\Omega)$, and $V = \{v \in X : (\nabla \cdot v, q) = 0\ \forall q \in Q\}$ (as well
    as general complete conforming subspaces $V_h \le X$, covering discretely divergence-free
    finite element spaces such as Scott–Vogelius elements), Dirichlet Poincaré inequality,
    skew-symmetric Temam trilinear form $b^*$ and sharper $L^2$–$H^1_0$ coupled bounds
    (Eqs. (3.6)–(3.7)), general-data weak steady Navier–Stokes existence via
    Schaefer's fixed-point theorem and Rellich–Kondrachov compactness, energy stability
    $\|\nabla u\| \le \nu^{-1} \|f\|_{-1}$ (Eq. (2.7)), and small-data uniqueness for
    $\alpha = M \nu^{-2} \|f\|_{-1} < 1$.
  - **Section 3.1**: Algorithm 3.1, global well-posedness of the composite
    Picard–Newton operator $g_{PN} = g_N \circ g_P$ on all of $V_h$ when $\alpha < 1$, Lemma 3.1
    (both the dimensionally homogeneous bound for all $\nu > 0$ and the printed
    expression for $\nu \ge 1$), Remark 3.2 (uniform range boundedness of $g_{PN}$ vs. loss of
    coercivity for pure Newton), Theorem 3.1 (local quadratic convergence), and
    Remark 3.3 (zero-initial-guess convergence for $\alpha^3 < 1 - \alpha$, in particular
    $\alpha \le 0.682$).
  - **Section 3.2**: Gårding inequality for the Newton linearization at arbitrary $\nu > 0$,
    inf–sup characterization and local isolatedness of nonsingular steady solutions
    (Eq. (3.8)), Fredholm unique solvability of the local Newton step, Theorem 3.4
    (Eqs. (3.9)–(3.11) — local quadratic convergence to nonsingular solutions for
    arbitrary problem data $\alpha \ge 0$), and Remark 3.5 (eventual quadratic convergence once an
    iterate $u_J$ enters the local basin, with global boundedness of all half-steps $\hat u_{k+1}$).
  - **Section 3.3.1**: Verification that the planar analytical velocity/pressure pair solves the
    classical incompressible Navier–Stokes system for every kinematic viscosity $\nu \in \mathbb{R}$
    (including $\mathrm{Re} = 1000$, $\nu = 1/1000$).
  - **Section 4.1 & Section 4.2**: Depth-$1$ damped Anderson acceleration residual bound (Pollock &
    Rebholz, *IMA J. Numer. Anal.* 41(4):2841–2872, 2021, Lemma 3.1 & Theorem 4.1) and its
    steady-NSE Oseen–Picard instantiation (Eqs. (4.4)–(4.5)), Remark 4.1
    (bounded-weight local quadratic error bounds), Remark 4.2 (subspace/mesh-independent Lipschitz
    constant of $g_P$), and Algorithm 4.3 (both the residual-minimizing Step 3
    consistent with Section 4.1 and the literal iterate-based formula printed in Step 3).
  - **Empirical benchmarks outside theorem scope**: Sections 3.3.2–3.3.3 and 4.2.1–4.2.3 report
    finite-element convergence plots and iteration counts on 2D/3D lid-driven cavity and 2D channel
    flow meshes; these are empirical numerical experiments without theorem statements.

> **LaTeX numbering note**: In `PicardNewton_2_19_24.tex` (lines 24–34),
> `\newtheorem{theorem}{Theorem}[section]`, `\newtheorem{lemma}{Lemma}[section]`, and
> `\newtheorem{thm}{Theorem}[section]` use independent section counters, while `algorithm`, `alg`,
> and `remark` share `[thm]`. Consequently, in Section 3 the environments compile as
> **Algorithm 3.1**, **Lemma 3.1**, **Remark 3.2** (line 351),
> **Theorem 3.1** (line 395), **Remark 3.3** (line 398), **Theorem 3.4**
> (line 565), and **Remark 3.5** (line 652); in Section 4 they compile as **Remark 4.1** (line 853),
> **Remark 4.2** (line 911), and **Algorithm 4.3** (line 925).

## Module Structure

### Shared Mathematical Infrastructure (`PaperLib/`)

- `PaperLib/Analysis/PDE/SteadyNavierStokes/WeakExistence.lean` (`namespace SteadyNavierStokes`):
  Continuous subspace bilinear/trilinear forms `subspaceGradBilinL` and `subspaceTemamTrilinL`,
  nonzero-test-function supremum characterization `dualFormNorm_eq_sSup_div_nonzero`, middle-slot
  $L^3$ and $L^2$–$H^1_0$ interpolation bounds for `temamTrilinearForm`, and general-data weak
  steady Navier–Stokes existence `exists_isWeakSteadyNSSolution_subspace` /
  `exists_isWeakSteadyNSSolution_solenoidal` for arbitrary bounded open $\Omega \subset \mathbb{R}^d$
  ($1 \le d \le 3$) and $\nu > 0$.
- `PaperLib/Analysis/FixedPoint/DepthOneGain.lean` (`namespace AndersonAcceleration`):
  Collinear-secant two-point affine interpolation defect bound
  `norm_affine_defect_le_of_norm_fderiv_sub_le`, exact orthogonal gain identity
  `abs_mul_formNorm_sub_eq_sqrt_one_sub_andersonGain_sq` (reusing canonical closed-form weight
  `andersonOneWeight` from `PaperLib.Analysis.FixedPoint.SimplexMixing`), and Pollock–Rebholz
  (2021) Theorem 4.1 depth-$1$ damped Anderson residual bounds
  `formNorm_andersonResidual_andersonStep_le` and
  `norm_andersonResidual_andersonStep_le_of_lipschitz_fderiv`.

### Paper Formalization (`Papers/arxiv_2402_12304/`, `namespace Papers.arxiv_2402_12304`)

| Module | Contents |
|:--- |:--- |
| `Defs.lean` | Section 2 constants (`poincareConst`, `temamConst`, Eqs. (3.6)–(3.7)), `steadyNSAlpha`, small-data uniqueness (`eq_of_isWeakSteadyNSSolution_temamConst`), `subspaceOseenPicardMap` (Eqs. (3.1), (3.3), (3.4)), `IsNewtonSteadyNSStep` (Eqs. (3.2), (3.5)), `newtonLinearizedForm`, `IsNonsingularSteadyNSSolution` (Eq. (3.8)), `IsPicardNewtonStep`, `IsPicardNewtonTrajectory`. |
| `SmallData.lean` | Section 3.1 Newton coercivity, `subspaceNewtonMap`, global `picardNewtonMap` under $\alpha < 1$, Lemma 3.1 (`formNorm_picardNewtonMap_le_temamConst` & `formNorm_picardNewtonMap_le_paper_temamConst_of_one_le_nu`), Remark 3.2, Theorem 3.1 (`picardNewton_quadratic_convergence_of_alpha_lt_one`, `picardNewton_quadratic_convergence_solenoidal_of_alpha_lt_one`), and Remark 3.3 (`picardNewton_zero_init_convergence_temamConst_of_alpha_le_682`). |
| `LargeData.lean` | Section 3.2 Gårding inequality (`garding_newtonLinearizedForm`), local isolatedness (`eq_of_isWeakSteadyNSSolution_of_nonsingular_ball_temamConst`, `exists_isolated_ball_of_isNonsingularSteadyNSSolution`), `nonsingularNewtonMap`, Theorem 3.4 (`nonsingularLambda_mul_formNorm_le_temamConst`, `existsUnique_picardNewtonTrajectory_quadratic_of_nonsingular`, `existsUnique_picardNewtonTrajectory_solenoidal_of_nonsingular`), and Remark 3.5 (`picardNewton_tail_quadratic_convergence_temamConst_of_nonsingular`). |
| `AndersonPicardNewton.lean` | Section 4.1 two-point Oseen–Picard affine defect (`formNorm_affine_defect_subspaceOseenPicardMap_le_temamConst`), steady-NSE depth-$1$ AA residual bounds (Eq. (4.4)), Remark 4.2 mesh-independent Lipschitz bound (`steadyNSAlpha_le_ambient`), Section 4.2 Algorithm 4.3 residual-minimizing Step 3 (`aaPicardWeight`, `aaPicardHalfStep`, `IsAAPicardNewtonStep`), Remark 4.1 bounded-weight local quadratic bounds (`formNorm_sub_aapn_le_temamConst_of_small_uHat`, `formNorm_sub_aapn_le_temamConst_of_nonsingular`), and literal Step 3 (`algAAPNLiteralWeight`, `IsAAPicardNewtonLiteralStep`). |
| `AnalyticalBenchmark.lean` | Section 3.3.1 exact planar Navier–Stokes solution (`isClassicalNavierStokesOn_analyticalVelocity`, `isClassicalNavierStokesOn_analyticalVelocity_re1000`), unit disk `ballTwo`, solenoidal stream-function curl fields `curlTestVec`, non-vanishing Temam witness `exists_solenoidal_ballTwo_temam_pos`, and 2D concentration dilation `exists_curlTestVec_dilate_ballTwo`. |
| `ErrataCounterexamples.lean` | Manufactured forcing `manufacturedForcing`, intended-domain joint non-vacuity and convergence witnesses on `solenoidalH10Submodule ballTwo` (`exists_smallData_picardNewton_convergence_ballTwo` for $0 < \alpha \le 0.682$ and `exists_largeData_picardNewton_convergence_ballTwo` for $\alpha > 1$, $\delta = 1/2$), and PDE counterexamples (`lemma1_paper_bound_counterexample`, `alg_aapn_step3_literal_vs_residual_ballTwo`). |
