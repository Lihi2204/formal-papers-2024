# GeoAdaLer: Geometric Insights into Adaptive Stochastic Gradient Descent Algorithms

Lean 4 formalization of the mathematical definitions, geometric formulations, adaptive optimization
algorithms, deterministic convergence analysis, and online convex optimization regret bounds from
Chinedu Eleh, Masuzyo Mwanza, Ekene Aguegboh, and Hans-Werner van Wyk,
*"GeoAdaLer: Geometric Insights into Adaptive Stochastic Gradient Descent Algorithms"*
(`arXiv:2405.16255v1`). All sound definitions, geometric constructions, upstream lemmas, and sharp
repaired deterministic and online-regret theorems are proved under standard Lean axioms, while three
literal statements that do not hold under their stated hypotheses as written (Appendix A Lemma 3,
Section 5.1 Theorem 3 / Appendix A Theorem 5, and unconditioned Section 5.2 Theorem 4 & Corollary 1)
are formally disproved and the dependent global Banach fixed-point convergence claim
(`main.tex:436`) is superseded by its sharp local closed-ball convergence repair (see
[Formalization Notes](#formalization-notes) and [Refuted Key Results](#refuted-key-results)).

## Source & Attribution

- **Title**: *GeoAdaLer: Geometric Insights into Adaptive Stochastic Gradient Descent Algorithms*
- **Author(s)**: Chinedu Eleh, Masuzyo Mwanza, Ekene Aguegboh, Hans-Werner van Wyk
- **Copyright**: Copyright © 2025 Chinedu Eleh, Masuzyo Mwanza, Ekene Aguegboh, Hans-Werner van Wyk (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.16255 (`arXiv:2405.16255v1`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All definitions, lemmas, theorems, disproofs, and corollaries in this formalization live in
`namespace Papers.arxiv_2405_16255` and are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) over general real inner product and Hilbert spaces `E` (with
concrete specializations and multi-dimensional witnesses on `EuclideanSpace ℝ (Fin 2)` and `ℝ`),
reusing shared optimization and operator-theory infrastructure from
`PaperLib.Optimization.FirstOrder.{SmoothUnitNormalization,Adam,Smoothness}` and
`PaperLib.Optimization.GameTheory.VariationalInequality`.

- **Mathematical sections formalized**: Sections 3.1, 3.2, 3.3 (including Algorithms 1 and 2 and
  Section 3.3.1), Section 4 (including Section 4.1), Section 5.1, Section 5.2, Section 6.4 (the
  $\epsilon$-parameterized normal-plane update rule), Appendix A, Appendix B, and Appendix C. All
  sound definitions, geometric constructions, upstream lemmas, and sharp repaired deterministic and
  online-regret guarantees (local closed-ball contraction/convergence and online regret under
  step-progress monotonicity or `GeoAdaMax`) are formalized in full, while three literal statements
  that do not hold under their stated hypotheses as written—in Appendix A (Lemma 3), Section 5.1 /
  Appendix A (Theorem 3 and Theorem 5), and unconditioned Section 5.2 (Theorem 4 and Corollary 1)—
  are formally disproved (see [Formalization Notes](#formalization-notes) and
  [Refuted Key Results](#refuted-key-results) below).
- **Empirical sections**: Sections 6.1–6.3 and Appendix D describe empirical neural-network training
  experiments on MNIST, CIFAR-10, and Fashion-MNIST and contain no mathematical theorems.

## Formalization Notes

Three literal statements in `arXiv:2405.16255v1` do not hold under their stated hypotheses as
written. For each of these statements, we provide concrete counterexamples and formal disproofs
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), standing-hypothesis
non-vacuity witnesses, and sharp repaired theorems capturing the paper's intended arguments:

1. **Appendix A, Lemma 3 (`main.tex:693–736`, `arXiv:2405.16255v1`) — Conservative Potential Hypothesis for Co-coercivity of the Normalized Gradient Field**:
   - *Mathematical analysis*: The proof on `main.tex:710` defines a scalar potential
     $F(z) := \int_a^z \frac{\nabla f(u)}{\sqrt{\|\nabla f(u)\|^2 + 1}} \, du$ and notes that $F$
     is a well-defined convex potential because the integrand is a conservative monotone vector
     field. In dimension $n = 1$ (and for isotropic / radially symmetric objectives in any
     dimension), dividing $\nabla f$ by $\sqrt{\|\nabla f\|^2 + 1}$ preserves curl-freeness and
     monotonicity, so $F$ exists and the Baillon–Haddad argument in lines 704–735 goes through. In
     dimension $n \ge 2$, however, multiplying a conservative gradient field $\nabla f$ by the
     non-constant scalar $(1 + \|\nabla f(x)\|^2)^{-1/2}$ need not preserve symmetry of the Jacobian
     or monotonicity when the curvature of $f$ differs across coordinates.
   - *Disproof and witness (`Papers.arxiv_2405_16255.Deterministic`)*: On `EuclideanSpace ℝ (Fin 2)`,
     the smooth convex quadratic objective $f(x_0, x_1) = \frac{1}{2} x_0^2 + 50 x_1^2$
     (`Papers.arxiv_2405_16255.anisotropicQuadFin2`) attains its unique global minimum at $(0, 0)$
     (`Papers.arxiv_2405_16255.isMinOn_anisotropicQuadFin2_zero`) and has $100$-Lipschitz gradient
     and $100$-Lipschitz normalized gradient `geoGrad`, yet at $x = (2, 1/10)$ and $y = (1, 0)$,
     $\langle G(x) - G(y), x - y \rangle = \frac{3}{\sqrt{105}} - \frac{1}{\sqrt{2}} < 0$
     (`Papers.arxiv_2405_16255.inner_geoGrad_anisotropicQuadFin2_neg`), disproving
     $(1/L_G)$-co-coercivity for every $L_G > 0$
     (`Papers.arxiv_2405_16255.not_isCocoercive_geoGrad_anisotropic_fin2`, bundled with all
     standing hypotheses in `Papers.arxiv_2405_16255.refute_lemma3_anisotropicQuadFin2`).
     Standing-hypothesis non-vacuity in dimension $2$ is witnessed on
     `Papers.arxiv_2405_16255.isotropicQuadFin2` by
     `Papers.arxiv_2405_16255.nonvacuity_lemma3_fin2`.
   - *Repaired theorems*: `Papers.arxiv_2405_16255.isCocoercive_geoGrad_real` establishes Lemma 3
     unconditionally in dimension $1$, and
     `Papers.arxiv_2405_16255.isCocoercive_of_convex_potential` /
     `Papers.arxiv_2405_16255.isCocoercive_geoGrad_of_convex_potential` establish $(1/L_G)$-co-coercivity
     on any real Hilbert space `E` whenever `geoGrad f` is $L_G$-Lipschitz and admits a convex
     scalar potential $F : E \to \mathbb{R}$.

2. **Section 5.1, Theorem 3 (`main.tex:426–432`, `arXiv:2405.16255v1`) and Appendix A, Theorem 5 (`main.tex:738–762`, `arXiv:2405.16255v1`) — Sign of the Co-coercive Residual Coefficient and Local Closed-Ball Contraction**:
   - *Mathematical analysis*:
     (a) In Appendix A, Equation (22) (`main.tex:757`) applies co-coercivity to obtain
     $\|T x - T y\|^2 \le \|x - y\|^2 + (\gamma^2 - \frac{2\gamma}{L_G}) \|G(x) - G(y)\|^2$.
     Because $0 < L_G \le L$ and $0 < \gamma \le \frac{1}{L} \le \frac{1}{L_G} < \frac{2}{L_G}$, the
     coefficient $\gamma^2 - \frac{2\gamma}{L_G}$ is strictly negative, so substituting the upper
     Lipschitz bound $\|G(x) - G(y)\|^2 \le L_G^2 \|x - y\|^2$ in Equation (23) (`main.tex:758`)
     reverses the inequality direction.
     (b) Since $\|G(x)\| < 1$ for all $x \in E$, one has $\|Tx - Ty\| \ge \|x - y\| - 2|\gamma|$
     for every function $f$, so $T$ cannot satisfy $\|Tx - Ty\| \le \alpha \|x - y\|$ globally on a
     nontrivial space for any $\alpha < 1$
     (`Papers.arxiv_2405_16255.not_global_contraction_geoFixedPointOp`), and the same obstruction
     applies to the lower-semicontinuous / subgradient remark on `main.tex:437`. Obtaining a
     contraction factor $< 1$ requires restricting to a bounded region (such as
     `Metric.closedBall x_star R`) where a local lower growth bound
     $\mu_G \|x - y\| \le \|G(x) - G(y)\|$ holds.
   - *Disproofs and repairs (`Papers.arxiv_2405_16255.Deterministic`)*: Disproved on
     `EuclideanSpace ℝ (Fin 2)` by `Papers.arxiv_2405_16255.refute_theorem3_deterministic_fin2`
     and on `ℝ` by `Papers.arxiv_2405_16255.refute_theorem3_deterministic_real` (with quantitative
     counterexample `Papers.arxiv_2405_16255.not_contraction_geoFixedPointOp_quad_real`). The
     repaired global non-expansiveness (`Papers.arxiv_2405_16255.norm_geoFixedPointOp_sub_le_of_cocoercive`),
     closed-ball invariance (`Papers.arxiv_2405_16255.mapsTo_closedBall_geoFixedPointOp`), local
     closed-ball strict contraction (`Papers.arxiv_2405_16255.contractingWith_geoFixedPointOp_closedBall`),
     local geometric Banach convergence (`Papers.arxiv_2405_16255.tendsto_iterate_geoFixedPointOp_closedBall`
     and `Papers.arxiv_2405_16255.tendsto_geoAdaLerTrajectory_zero_beta_closedBall`), strong-convexity
     lower growth (`Papers.arxiv_2405_16255.mul_norm_sub_le_norm_geoGrad_sub_of_strongConvexOn`),
     and 2D standing-hypothesis witness (`Papers.arxiv_2405_16255.nonvacuity_theorem3_deterministic_closedBall_fin2`)
     are proved in `Deterministic.lean`.

3. **Section 5.2, Theorem 4 (Equation (11), `main.tex:449–454`), Corollary 1 (`main.tex:464–470`), and Appendix C (`main.tex:865–994`) — Step-Progress Monotonicity, Stepsize Scale $\gamma$, and Telescoping Weight Monotonicity**:
   - *Mathematical analysis*:
     (a) In Appendix C, transitioning from `main.tex:897` to `main.tex:912` replaces the time-varying
     weight $\frac{\sqrt{\|m_t\|^2 + 1}}{2\gamma_t (1 - \beta_t)}$ multiplying
     $\|x_t - x^*\|^2 - \|x_{t+1} - x^*\|^2$ by $\frac{\sqrt{G^2 + 1}}{2\gamma_t (1 - \beta)}$. That
     step requires either non-expansive step progress $\|x_{t+1} - x^*\| \le \|x_t - x^*\|$ or a
     monotone non-decreasing denominator $u_t = \max(\|m_t\|^2 + 1, u_{t-1})$ as in `GeoAdaMax`
     (`main.tex:462`). Without it, even at $\gamma = 1, \beta = 0$, the nonlinear normalization
     compresses large positive gradients relative to small negative gradients, causing bounded
     oscillation with $\Omega(T)$ linear regret (`limsup R(T)/T ≥ 2/5 > 0` on `[0, 2]` and
     `R(T) ≥ (7/25) T` globally on `ℝ`).
     (b) Although Theorem 4 introduces $\gamma_t = \frac{\gamma}{\sqrt{t}}$ on `main.tex:450`,
     Appendix C (`main.tex:974`) specializes to $\gamma_t = \frac{1}{\sqrt{t}}$ ($\gamma = 1$),
     omitting the $1/\gamma$ factor on the telescoping term and $\gamma$ factor on the
     gradient-variance sum from Equation (11).
     (c) In Appendix C (`main.tex:938–957`), the telescoping rearrangement assumes
     $w_t = \frac{1}{\gamma_t (1 - \beta_t)}$ is non-decreasing, which fails when $\beta$ is large
     and $\lambda$ is small because $1/(1 - \beta_t)$ decreases (`Papers.arxiv_2405_16255.not_appendixC_telescoping_bound`);
     pulling out $1/(1 - \beta)$ first via Lemma 5(2) leaves the genuinely monotone weight
     $1/\gamma_t = \sqrt{t}/\gamma$ (`Papers.arxiv_2405_16255.sum_inv_gamma_mul_norm_sq_sub_le`).
     (d) Typographic notations in `main.tex`: line 450 prints $\|x_k - x^*\| \le G$ instead of
     $\le D$; Assumptions 1(3) (line 781) prints $\|\nabla f_t(x)\| \le D$ instead of $\le G$;
     line 882 prints $\sqrt{\|g_t\|^2 + 1}$ instead of $\sqrt{\|m_t\|^2 + 1}$; and lines 987–993
     print $G^2 (2T - 1)$ instead of $G^2 (2\sqrt{T} - 1)$ or $G (2\sqrt{T} - 1)$.
   - *Counterexamples and repairs (`Papers.arxiv_2405_16255.StochasticCounterexamples` and `Papers.arxiv_2405_16255.Stochastic`)*:
     Disproved unconditioned at $\gamma = 1, \beta = 0$ on `[0, 2]` by
     `Papers.arxiv_2405_16255.refute_theorem4_geoAdaLer_no_prog` and
     `Papers.arxiv_2405_16255.refute_corollary1_geoAdaLer_no_prog`, globally on `Set.univ` by
     `Papers.arxiv_2405_16255.refute_theorem4_unconstrained_no_prog`, and for $\gamma \ne 1$ by
     `Papers.arxiv_2405_16255.not_onlineRegret_le_geoRegretBound_small_gamma` and
     `Papers.arxiv_2405_16255.not_onlineRegret_le_geoRegretBound_pseudoHuber_small_gamma`. Sharp
     repaired bounds for `GeoAdaLer` (`betaSchedule` $\beta \lambda^{t-1}$ and `betaSchedulePow`
     $\beta \lambda^t$), `GeoAdaMax`, `EReal`/`BddBelow` Corollary 1, and moving 2D intended-domain
     witnesses (`Papers.arxiv_2405_16255.benchmarkIter2D_regret_le`,
     `Papers.arxiv_2405_16255.benchmarkBetaIter2D_regret_le`,
     `Papers.arxiv_2405_16255.benchmarkBetaIter2D_limsup_le_zero`) are proved in `Stochastic.lean`.

## Refuted Key Results

Three literal claims in `arXiv:2405.16255v1`—two deterministic global claims and the unconditioned
online-regret statement of Theorem 4 and Corollary 1 without step-progress monotonicity or
`GeoAdaMax`—do not hold under their stated hypotheses as written and are formally disproved under
standard Lean axioms in `Papers/arxiv_2405_16255/Deterministic.lean` and
`Papers/arxiv_2405_16255/StochasticCounterexamples.lean` (with sharp repaired theorems in
`Deterministic.lean` and `Stochastic.lean`):

1. **Appendix A, Lemma 3** (`main.tex:693–736`, `arXiv:2405.16255v1`): Claimed
   unconditional $L_G$-co-coercivity of `geoGrad f` on $\mathbb{R}^n$ ($n \ge 2$) without assuming a
   conservative scalar potential for `geoGrad f` is disproved by
   `Papers.arxiv_2405_16255.refute_lemma3_anisotropicQuadFin2` (and
   `Papers.arxiv_2405_16255.not_isCocoercive_geoGrad_anisotropic_fin2`) on `anisotropicQuadFin2`
   in `EuclideanSpace ℝ (Fin 2)`. Standing-hypothesis non-vacuity in dimension 2 is established by
   `Papers.arxiv_2405_16255.nonvacuity_lemma3_fin2`, alongside sharp repaired theorems in
   dimension 1 (`Papers.arxiv_2405_16255.isCocoercive_geoGrad_real`) and under a convex scalar
   potential in any real Hilbert space (`Papers.arxiv_2405_16255.isCocoercive_geoGrad_of_convex_potential`).
2. **Section 5.1, Theorem 3** (`main.tex:426–432`, `arXiv:2405.16255v1`)
   and **Appendix A, Theorem 5** (`main.tex:738–762`, `arXiv:2405.16255v1`): Claimed global strict
   contraction of $T(x) = x - \gamma \frac{\nabla f(x)}{\sqrt{\|\nabla f(x)\|^2 + 1}}$ with
   contraction constant $\alpha = \sqrt{1 + \gamma^2 L_G^2 - 2\gamma L_G^2 / L} < 1$ on all of
   $\mathbb{R}^n$ (along with the lower-semicontinuous / subgradient remark at `main.tex:437`) is
   disproved by `Papers.arxiv_2405_16255.refute_theorem3_deterministic_fin2`
   (2D), `Papers.arxiv_2405_16255.refute_theorem3_deterministic_real` (1D),
   `Papers.arxiv_2405_16255.not_global_contraction_geoFixedPointOp` (any nontrivial real Hilbert
   space), and `Papers.arxiv_2405_16255.not_contraction_geoFixedPointOp_quad_real`. Repaired
   global non-expansiveness (`Papers.arxiv_2405_16255.norm_geoFixedPointOp_sub_le_of_cocoercive`),
   local closed-ball strict contraction and Banach convergence
   (`Papers.arxiv_2405_16255.contractingWith_geoFixedPointOp_closedBall`,
   `Papers.arxiv_2405_16255.tendsto_iterate_geoFixedPointOp_closedBall`,
   `Papers.arxiv_2405_16255.tendsto_geoAdaLerTrajectory_zero_beta_closedBall`), and a 2D
   standing-hypothesis witness (`Papers.arxiv_2405_16255.nonvacuity_theorem3_deterministic_closedBall_fin2`)
   are proved in `Deterministic.lean`.
3. **Section 5.2, Theorem 4 & Corollary 1 (literal unconditioned `GeoAdaLer` without `h_prog`)**
   (Equation (11), `main.tex:449–470`, `arXiv:2405.16255v1`): Without non-expansive
   step progress `‖x_{t+1} - x^*‖ ≤ ‖x_t - x^*‖`, even at $\gamma = 1$ and $\beta = 0$, literal
   `GeoAdaLer` incurs $\Omega(T)$ cumulative regret exceeding `geoRegretBound` and `geoRegretBoundSq`
   with $\limsup_{T \to \infty} R(T)/T \ge 2/5 > 0$, disproved on `[0, 2]` by
   `Papers.arxiv_2405_16255.refute_theorem4_geoAdaLer_no_prog` and
   `Papers.arxiv_2405_16255.refute_corollary1_geoAdaLer_no_prog`, and globally on `Set.univ` by
   `Papers.arxiv_2405_16255.refute_theorem4_unconstrained_no_prog` (in addition to `γ ≠ 1` and
   Appendix C counterexamples in `StochasticCounterexamples.lean`). Sharp repaired theorems under
   `h_prog` and for `GeoAdaMax` are proved in `Stochastic.lean`.

- Downstream global convergence claim (depends on refuted Section 5.1 Theorem 3 / Appendix A Theorem 5; superseded rather than proved globally): global Banach fixed-point contraction convergence of $T^k(x_0)$ across all of $\mathbb{R}^n$ (`main.tex:436`, and its lower-semicontinuous / subgradient remark at `main.tex:437`; disproved by `Papers.arxiv_2405_16255.refute_theorem3_deterministic_fin2` and `Papers.arxiv_2405_16255.refute_theorem3_deterministic_real`, and replaced by the sharp local closed-ball convergence theorems `Papers.arxiv_2405_16255.tendsto_iterate_geoFixedPointOp_closedBall` and `Papers.arxiv_2405_16255.tendsto_geoAdaLerTrajectory_zero_beta_closedBall` under an explicit local lower growth bound on `Metric.closedBall x_star R`).

## Section-to-Module Mapping

| Paper Section (`arXiv:2405.16255v1`) | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Section 3.1: Deterministic Optimization, Equations (1)–(2), Theorem 1 (Geohess), & Equation (5) | `Papers/arxiv_2405_16255/Geometry.lean` | `unitDir`, `vanillaGdUpdate`, `vanillaGdStep`, `vanillaGdUpdate_eq_smul_unitDir`, `graphNormalVec`, `horizDescentVec`, `inner_graphNormalVec_tangent_eq_zero`, `inner_graphNormalVec_gradient_tangent_eq_zero`, `geoAngle`, `geoAnnealingFactor`, `normedVec`, `cos_geoAngle`, `cos_geoAngle_gradient`, `cos_geoAngle_hasGradientAt`, `geoUpdate`, `geoUpdate_eq_annealing_smul_unitDir`, `geoUpdate_eq_neg_div_sqrt_smul` |
| Section 3.2: Properties of GeoAdaLer Annealing Factor (Properties 1–2) | `Papers/arxiv_2405_16255/Geometry.lean` | `geoAnnealingFactor_nonneg`, `geoAnnealingFactor_lt_one`, `tendsto_div_sqrt_sq_add_one_atTop`, `tendsto_geoAnnealingFactor_of_tendsto_norm_atTop`, `tendsto_geoAnnealingFactor_comap_norm_atTop`, `tendsto_geoAnnealingFactor_nhds_zero`, `tendsto_geoAnnealingFactor_of_tendsto_zero` |
| Section 3.3 & 3.3.1: Equation (6), Algorithm 1 (`GeoAdaLer`), Theorem 2, & Algorithm 2 (`GeoAdaMax`) | `Papers/arxiv_2405_16255/Geometry.lean` | `emaStep`, `geoAdaLerMomentum`, `geoAdaLerParamStep`, `geoAdaLerTrajectory`, `geoAdaMaxU`, `geoAdaMaxU_eq_sup'_add_one`, `geoAdaMaxCos`, `geoAdaMaxAngle`, `geoAdaMaxCos_le_geoAnnealingFactor`, `geoAngle_le_geoAdaMaxAngle`, `geoAdaMaxUpdate`, `geoAdaMaxTrajectory`, `norm_geoAdaMaxUpdate_le_norm_geoUpdate`, `reddiCounterexampleLoss` |
| Section 4 & Section 6.4: Relationship to AdaGrad Family & Alternative Normal Plane Vectors | `Papers/arxiv_2405_16255/Geometry.lean` | `adaGradAccum`, `rmsPropStep`, `adaGradRmsPropStep`, `adamStep_firstMoment_eq_emaStep`, `adamStep_secondMoment_eq_rmsPropStep`, `adamStep_params_eq_hat`, `adamFirstMomentHat_sq_le_secondMomentHat_of_beta_eq`, `sq_ema_le_rmsPropStep`, `norm_sq_emaStep_le`, `norm_sq_geoAdaLerMomentum_le`, `graphNormalVecEps`, `geoAngleEps`, `cos_geoAngleEps`, `geoAngleEps_le_of_le`, `geoUpdateEps`, `geoUpdateEps_eq_cos_geoAngleEps`, `geoUpdateEps_one` |
| Section 5.1 & Appendix A: Deterministic Convergence Analysis (Equation (8), Theorem 3, Lemma 1, Lemma 2 & Equation (13), Lemma 3, Theorem 5 & Equations (22)–(23)) | `Papers/arxiv_2405_16255/Deterministic.lean` | `geoGrad`, `geoFixedPointOp`, `geoAdaLerTrajectory_zero_beta_fst_eq_iterate`, `isFixedPt_geoFixedPointOp_iff`, `IsCocoerciveFun`, `norm_normedVec_sub_le`, `lipschitzWith_one_normedVec`, `norm_geoGrad_sub_le_of_gradient_lipschitz`, `lipschitzWith_geoGrad`, `quadratic_upper_bound`, `norm_gradient_sq_div_two_mul_le_sub_min`, `isCocoercive_of_convex_potential`, `isCocoercive_geoGrad_of_convex_potential`, `isCocoercive_geoGrad_real`, `refute_lemma3_anisotropicQuadFin2`, `nonvacuity_lemma3_fin2`, `norm_geoFixedPointOp_sub_sq`, `norm_geoFixedPointOp_sub_sq_le_of_cocoercive`, `norm_geoFixedPointOp_sub_le_of_cocoercive`, `geoContractionParam`, `norm_geoFixedPointOp_sub_le_geoContractionParam_on`, `contractingWith_geoFixedPointOp_closedBall`, `tendsto_iterate_geoFixedPointOp_closedBall`, `tendsto_geoAdaLerTrajectory_zero_beta_closedBall`, `refute_theorem3_deterministic_fin2`, `refute_theorem3_deterministic_real`, `nonvacuity_theorem3_deterministic_closedBall_fin2` |
| Section 5.2 (setup), Appendix B & Appendix C (helpers): Online Optimization Preliminaries, Assumptions 1, Lemmas 4–7, Schedules & Telescoping | `Papers/arxiv_2405_16255/StochasticBasic.lean` | `onlineRegret`, `IsFirstOrderConvex`, `convexOn_univ_iff_isFirstOrderConvex`, `onlineRegret_le_sum_inner`, `dynamicEma`, `norm_emaStep_le`, `norm_dynamicEma_le`, `norm_geoAdaLerMomentum_le`, `betaSchedule`, `betaSchedulePow`, `betaSchedule_div_one_sub_le`, `one_div_one_sub_betaSchedule_le`, `sum_betaSchedule_div_one_sub_le`, `sum_betaSchedulePow_div_one_sub_le`, `sum_inv_sqrt_le_two_mul_sqrt_sub_one`, `integral_inv_sqrt_one_to_nat`, `sum_inv_sqrt_le_one_add_integral`, `gammaSchedule`, `inner_grad_sub_eq_one_step`, `inner_grad_sub_le_one_step_sq`, `inner_grad_sub_le_one_step_norm`, `sum_inv_gamma_mul_norm_sq_sub_le` |
| Section 5.2 (Theorem 4, Equation (11), & Corollary 1) & Appendix C: Repaired Regret Bounds, `EReal`/`BddBelow` Corollary 1, `GeoAdaMax` & 2D Witnesses | `Papers/arxiv_2405_16255/Stochastic.lean` | `geoRegretBound`, `geoRegretBoundGamma`, `geoRegretBoundSq`, `onlineRegret_le_geoRegretBoundGamma`, `onlineRegret_le_geoRegretBoundSq`, `onlineRegret_le_geoRegretBound`, `onlineRegret_le_geoRegretBoundGamma_pow`, `onlineRegret_le_geoRegretBound_pow`, `onlineRegret_geoAdaMax_le_geoRegretBoundGamma`, `onlineRegret_geoAdaMax_le_geoRegretBoundGamma_of_mono`, `onlineRegret_geoAdaMax_le_geoRegretBoundGamma_of_nonexpansive`, `tendsto_geoRegretBound_div_atTop`, `tendsto_geoRegretBoundGamma_div_atTop`, `limsup_regret_div_le_zero`, `corollary_limsup_onlineRegret_div_le_zero`, `corollary_limsup_onlineRegret_div_le_zero_pow`, `corollary_limsup_ereal_onlineRegret_div_le_zero`, `isBoundedUnder_ge_onlineRegret_div_of_grad_le`, `bddBelow_limsup_set_of_grad_le`, `corollary_limsup_onlineRegret_geoAdaMax_div_le_zero`, `benchmarkIter2D_regret_le`, `benchmarkBetaIter2D_regret_le`, `benchmarkBetaIter2D_limsup_le_zero` |
| Section 5.2 & Appendix C Counterexamples (`γ = 1, β = 0` no-`h_prog` `Ω(T)`, `γ ≠ 1`, & Appendix C) | `Papers/arxiv_2405_16255/StochasticCounterexamples.lean` | `counterexampleLoss`, `not_onlineRegret_le_geoRegretBound_small_gamma`, `pseudoHuberIter`, `not_onlineRegret_le_geoRegretBound_pseudoHuber_small_gamma`, `appendixCTelescopingWeight`, `not_appendixC_telescoping_bound`, `noProgIter`, `noProgLoss`, `refute_theorem4_geoAdaLer_no_prog`, `refute_corollary1_geoAdaLer_no_prog`, `smoothBarrierLoss`, `unconstrNoProgIter`, `unconstrNoProgLoss`, `refute_theorem4_unconstrained_no_prog` |
| Paper Umbrella | `Papers/arxiv_2405_16255.lean` | Re-exports `Geometry`, `Deterministic`, `StochasticBasic`, `Stochastic`, and `StochasticCounterexamples` |
