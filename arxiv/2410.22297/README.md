# Shuffling Gradient-Based Methods for Nonconvex-Concave Minimax Optimization

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Quoc Tran-Dinh, Trang H. Tran, and Lam M. Nguyen,
*"Shuffling Gradient-Based Methods for Nonconvex-Concave Minimax Optimization"*
(`arXiv:2410.22297v1`, NeurIPS 2024), inside `namespace Papers.arxiv_2410_22297`.

## Overview

The paper studies finite-sum composite minimax optimization problems on finite-dimensional real
Euclidean spaces $\mathbb{R}^p \times \mathbb{R}^q$,
$$\min_{w \in \mathbb{R}^p} \Bigl\{ \Psi_0(w) := f(w) + \max_{u \in \mathbb{R}^q}
  \Bigl\{ \frac{1}{n}\sum_{i=1}^n \mathcal{H}_i(w, u) - h(u) \Bigr\} \Bigr\},$$
across two structural regimes:

1. **Nonconvex-Linear (`(NL)`, Section 3 & Supp. Docs. A–B):** $\mathcal{H}_i(w, u) =
   \langle F_i(w), K u \rangle$ with smooth nonconvex component maps $F_i: \mathbb{R}^p \to
   \mathbb{R}^m$, bounded linear operator $K : \mathbb{R}^q \to \mathbb{R}^m$, and convex (not
   necessarily strongly convex) regularizers $f, h \in \Gamma_0$. Smoothing the dual maximization by
   $\gamma b(u)$ yields the smooth Moreau/Nesterov envelope $\Phi_\gamma(w) = \phi_\gamma(F(w))$ and
   **Algorithm 1**, a primal-dual shuffling gradient method supporting both dynamic inner updates
   (Option 1) and full-batch outer evaluations (Option 2) under arbitrary deterministic permutations
   and uniform random reshuffling, achieving $O(n\varepsilon^{-3})$ approximate-KKT oracle
   complexity when $\mu_h > 0$ and $O(n\varepsilon^{-4})$ when $\mu_h = 0$ deterministically (and
   $O(\sqrt{n}\varepsilon^{-3})$ / $O(\sqrt{n}\varepsilon^{-4})$ under independent uniform random
   permutations when $\Lambda_1 = O(1/n)$).
2. **Nonconvex-Strongly-Concave (`(NC)`, Section 4 & Supp. Docs. C.1–C.4):** $\mathcal{H}_i(w, u)$
   is smooth in $(w, u)$ and concave in $u$ with $\mu_\psi := \mu_H + \mu_h > 0$. **Algorithm 2**
   alternates lower-level proximal gradient ascent (semi-shuffling) or $S$-epoch shuffling gradient
   ascent (full-shuffling) with upper-level shuffling gradient descent, establishing
   $O(n\varepsilon^{-3})$ upper-level complexity for:
   - the **semi-shuffling variant** ($S = O(1)$ lower-level GD steps, Theorem 2 / Theorem 7),
   - the **multi-epoch full-shuffling variant** under $\mu_H > 0$ (Theorem 3 / Theorem 8, including
     the automatic unconstrained specialization $h = 0$) and under $\mu_h > 0, \mu_H \ge 0$ (Theorem 4,
     $S = O(\varepsilon^{-1})$ lower-level epochs), and
   - the **single-epoch ($S = 1$) full-shuffling variant** via a Cho–Lee potential function
     $\mathcal{V}_\lambda(w, u)$ achieving $O(n\varepsilon^{-3})$ complexity in both upper- and
     lower-level component gradients simultaneously (Theorem 5 / Theorem 9).

All numbered definitions, assumptions, preliminary facts, lemmas, theorems, corollaries, concrete
Assumption 5 / Assumption 6 examples, and the Section 5 regularized stochastic minimax
model-selection problem with its four nonconvex binary classification losses are formalized, together
with intended-domain Euclidean witnesses ($p = q = m = n = 2$) and counterexamples + repairs for the
statement discrepancies documented in `## Formalization Notes`.

Downstream results not formalized: None.

## Module Architecture

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2410_22297.lean` | Umbrella module re-exporting all submodules |
| `Papers/arxiv_2410_22297/Prelims.lean` | `MinimaxProblem`, KKT & stationarity definitions, `AssumptionA0`, `AssumptionA2`, `AssumptionA3`, `AssumptionA4`, `AssumptionA5`, Facts `[F1]`–`[F3]`, Assumption 5 Examples 1–2 |
| `Papers/arxiv_2410_22297/NLEnvelopes.lean` | `NLSetup`, `AssumptionA1`, smoothed conjugate $\phi_\gamma$, envelope $\Phi_\gamma$, Lemma 3, Lemma 4 |
| `Papers/arxiv_2410_22297/EnvelopesAndKKT.lean` | `AssumptionA3_NC`, Danskin envelope smoothness of $\Phi_0$ (Lemma 1 / Lemma 5), KKT-to-stationarity reductions (Lemma 2(a)–(c)), Option 1 (`approxStationaryMin`) and Option 2 (`expected_norm_gradMapping_uniform`) output selection |
| `Papers/arxiv_2410_22297/Alg1Convergence.lean` | Algorithm 1 Option 1 & Option 2 estimators, without-replacement permutation variance, Lemmas 6–9 |
| `Papers/arxiv_2410_22297/Alg1Main.lean` | Multi-epoch Lyapunov recursion (Lemma 10), Theorem 1 / Theorem 6 (`alg1_convergence_det`, `alg1_convergence_rand`), Corollary 1 (`alg1_kkt_complexity_*` for $\mu_h > 0$ and $\mu_h = 0$) |
| `Papers/arxiv_2410_22297/Alg2Schemes.lean` | Algorithm 2 lower-level GD (`alg2LowerGD`), lower-level $S$-epoch shuffling (`alg2LowerShuffling`), upper-level shuffling (`alg2UpperShufflingEpoch`), full trajectories (`alg2SemiTrajectory`, `alg2FullTrajectory`) |
| `Papers/arxiv_2410_22297/Alg2Common.lean` | Shared Algorithm 2 lemmas: lower-level GD contraction (Lemma 11), lower-level shuffling recursion & geometric sum $C_S$ (Lemmas 12–13), upper-level shuffling drift & descent (Lemmas 14–15) |
| `Papers/arxiv_2410_22297/Alg2SemiShuffling.lean` | Section 4(a) & Supp. Doc. C.2 semi-shuffling Lyapunov bound (Lemma 16), Theorem 2 / Theorem 7 (`alg2Semi_convergence_supp`, `alg2Semi_convergence`, `alg2Semi_convergence_one_step`, `alg2Semi_kkt_complexity`) |
| `Papers/arxiv_2410_22297/Alg2MultiEpoch.lean` | Section 4(b) & Supp. Doc. C.3 automatic `AssumptionA4` lemmas, full-shuffling Lyapunov bound (Lemma 17), Theorem 3 / Theorem 8 ($\mu_H > 0$ and $h = 0$), Theorem 4 ($\mu_h > 0, \mu_H \ge 0$), and KKT complexity reductions |
| `Papers/arxiv_2410_22297/Alg2OneEpoch.lean` | Section 4(c) & Supp. Doc. C.4 potential $\mathcal{V}_\lambda$, Lemmas 18–23, Theorem 5 / Theorem 9 (`alg2OneEpoch_convergence_supp`, `alg2OneEpoch_convergence`, `alg2OneEpoch_kkt_complexity`) |
| `Papers/arxiv_2410_22297/ModelExamples.lean` | Section 5 $\ell_1$-ball dual reformulation (`stochasticMinimaxNLSetup`), four nonconvex binary classification losses (`binaryLoss1`–`binaryLoss4`), and $p = q = m = n = 2$ witnesses `nlIntendedWitness` and `ncIntendedWitness` |
| `Papers/arxiv_2410_22297/Counterexamples.lean` | End-to-end instantiations of all Algorithm 2 convergence theorems on `ncIntendedWitness` and machine-checked counterexamples CE 1–CE 9 in `## Formalization Notes` |
| `Papers/arxiv_2410_22297/AdditionalCounterexamples.lean` | Machine-checked counterexamples CE 10–CE 12 (`b ≥ 0`, full-shuffling Algorithm 2 without `AssumptionA4`, and full-shuffling floor $S$ / $+8(C_w + C_u)\eta^2$) in `## Formalization Notes` |

## Paper-to-Lean Correspondence

| Paper Item | Source Reference / Section | Lean Declaration(s) in `Papers.arxiv_2410_22297` |
|:--- |:--- |:--- |
| Minimax & bilevel formulations | Eq. (1), Eq. (2), Eq. (3) | `MinimaxProblem`, `MinimaxProblem.HAvg`, `MinimaxProblem.Phi0`, `MinimaxProblem.Psi0`, `MinimaxProblem.IsLowerArgmax` |
| KKT, $\varepsilon$-KKT & stationary points | Eq. (15), Eq. (16), Eq. (17), Eq. (18) | `MinimaxProblem.IsKKTPoint`, `MinimaxProblem.IsEpsKKTPoint`, `MinimaxProblem.IsStationaryPoint`, `MinimaxProblem.gradMapping`, `MinimaxProblem.gradMapping_eq_zero_iff_isStationaryPoint` |
| Assumption 1 (Basic) | Section 2.1 | `MinimaxProblem.AssumptionA0` |
| Assumption 2 (Lower-level regularizer $h$) | Section 2.2 | `MinimaxProblem.AssumptionA2` |
| Assumption 3 (`(NL)` smoothness & variance) | Section 2.2, Eq. (7) | `NLSetup`, `NLSetup.AssumptionA1` |
| Assumption 4 (`(NC)` setting for $\mathcal{H}_i$) | Section 2.3 | `AssumptionA3_NC` |
| Assumption 5 ($\nabla\Phi_\gamma$ vs. $\mathcal{G}_\eta$) & Examples 1–2 | Section 2.5, Supp. Doc. A.2 | `MinimaxProblem.AssumptionA3`, `MinimaxProblem.assumptionA3_of_lipschitz`, `MinimaxProblem.assumptionA3_of_indicator_bounded` |
| Assumption 6 & $h = 0$ / Lipschitz examples | Section 4(b) | `MinimaxProblem.AssumptionA4`, `MinimaxProblem.assumptionA4_of_h_zero`, `MinimaxProblem.assumptionA4_of_lipschitz` |
| Assumption 7 (Upper regularizer $L_f$-smoothness) | Section 4(b), Eq. (30) | `MinimaxProblem.AssumptionA5` |
| Preliminary Facts `[F1]`–`[F3]` | Supp. Doc. A.1 | `prox_contraction_of_strongConvexOn`, `sub_proximalOp_mem_smul_subdifferential`, `grad_lower_mem_subdifferential_of_isMaxOn` |
| Lemma 3 (Smoothed conjugate $\phi_\gamma$) | Supp. Doc. A | `NLSetup.gradPhiGamma_norm_le`, `NLSetup.phiGammaReal_lipschitz`, `NLSetup.dom_h_bounded_of_phiGammaReal_lipschitz_of_id`, `NLSetup.phiGammaReal_lipschitz_iff_of_id`, `NLSetup.phiGammaReal_hasLipschitzGrad`, `NLSetup.phiGamma_le_phi0`, `NLSetup.phi0_le_phiGamma_add`, `NLSetup.phiGamma_antitone`, `NLSetup.phiGamma_le_add_diff_b` |
| Lemma 4 (Smoothness of $\Phi_\gamma$) | Supp. Doc. A | `NLSetup.gradPhiGamma_norm_le`, `NLSetup.phiGammaReal_lipschitz`, `NLSetup.PhiGamma_hasLipschitzGrad` |
| Lemma 1 / Lemma 5 (Smoothness of $\Phi_0$ in `(NC)`) | Section 2.3, Supp. Doc. A | `MinimaxProblem.existsUnique_isLowerArgmax`, `MinimaxProblem.u0Star`, `MinimaxProblem.u0Star_lipschitz`, `MinimaxProblem.Phi0Real_hasFDerivAt`, `MinimaxProblem.Phi0Real_hasLipschitzGrad` |
| Lemma 2(a)–(c) & Output Selection Options 1–2 | Section 2.4, Eq. (19) | `MinimaxProblem.isKKTPoint_iff_isStationaryPoint`, `MinimaxProblem.isEpsKKTPoint_of_norm_gradMapping_le_NC`, `NLSetup.isEpsKKTPoint_of_norm_gradMapping_le_NL`, `approxStationaryMin`, `expected_norm_gradMapping_uniform`, `expected_norm_gradMapping_uniform_sum_eq` |
| Algorithm 1 (`(NL)` shuffling method) | Section 3.2 | `NLSetup.alg1Option1FEst`, `NLSetup.alg1Option2FEst`, `NLSetup.alg1GradEst`, `NLSetup.Alg1EpochTrace`, `NLSetup.IsAlg1Epoch`, `NLSetup.alg1Trajectory` |
| Lemma 6 (Deterministic estimator error) | Supp. Doc. B | `NLSetup.alg1Option1FEst_sub_FAvg_sq_le`, `NLSetup.alg1GradEst_avg_det_full_le`, `NLSetup.alg1GradEst_avg_det_le` |
| Lemma 7 (Random reshuffling estimator error) | Supp. Doc. B | `NLSetup.integral_uniformMeasure_perm_adjointPrefix_sq_le`, `NLSetup.alg1GradEst_avg_rand_le` |
| Lemma 8 (Inner-loop drift bounds) | Supp. Doc. B | `NLSetup.alg1_drift_det_le`, `NLSetup.alg1_drift_rand_le` |
| Lemma 9 (One-epoch descent of $\Psi_\gamma$) | Supp. Doc. B | `NLSetup.alg1_descent_per_epoch` |
| Lemma 10 (Multi-epoch Lyapunov recursion) | Supp. Doc. B | `NLSetup.alg1_lyapunov_det`, `NLSetup.alg1_convergence_det_detail`, `NLSetup.alg1_lyapunov_rand_step`, `NLSetup.alg1_convergence_rand_detail` |
| Theorem 1 / Theorem 6 (Algorithm 1 convergence) | Section 3.3, Supp. Doc. B | `NLSetup.LPsi_le_four_mul_QGamma_sq`, `NLSetup.step_conditions_of_le_inv_eight_QGamma_sqrt_Lambda0`, `NLSetup.alg1_convergence_det`, `NLSetup.alg1_convergence_rand` |
| Corollary 1 (`(NL)` $\varepsilon$-KKT complexity, $\mu_h > 0$ & $\mu_h = 0$) | Section 3.3 | `NLSetup.alg1_kkt_complexity_stronglyConvex_det`, `NLSetup.alg1_kkt_complexity_stronglyConvex_rand`, `NLSetup.alg1_kkt_complexity_convex_det`, `NLSetup.alg1_kkt_complexity_convex_rand` |
| Algorithm 2 (`(NC)` semi- & full-shuffling methods) | Section 4.1, Eq. (26), Eq. (27), Eq. (28) | `MinimaxProblem.alg2LowerGD`, `MinimaxProblem.alg2LowerShuffling`, `MinimaxProblem.alg2UpperShufflingEpoch`, `MinimaxProblem.alg2SemiTrajectory`, `MinimaxProblem.alg2FullTrajectory` |
| Lemma 11 (Lower-level GD contraction) | Supp. Doc. C.1 | `MinimaxProblem.alg2LowerGD_dist_sq_le` |
| Lemma 12 (Lower-level reference sequence $u_i^{s*}$) | Supp. Doc. C.1 | `MinimaxProblem.alg2LowerStarSeq`, `MinimaxProblem.alg2LowerStarSeq_dist_sq_le` |
| Lemma 13 ($S$-epoch lower-level shuffling error) | Supp. Doc. C.1 | `alg2CS`, `MinimaxProblem.alg2LowerShufflingInner_sub_star_sq_le`, `MinimaxProblem.alg2LowerShufflingEpoch_dist_sq_le`, `MinimaxProblem.alg2LowerShuffling_dist_sq_le` |
| Lemma 14 (Upper-level shuffling drift & estimator error) | Supp. Doc. C.1 | `MinimaxProblem.alg2GradWEst`, `MinimaxProblem.alg2UpperDrift`, `MinimaxProblem.alg2UpperDrift_le`, `MinimaxProblem.alg2GradWEst_sub_gradPhi0_sq_le`, `MinimaxProblem.alg2GradWEst_sub_gradWAvg_sq_le` |
| Lemma 15 (Upper-level one-epoch descent of $\Psi_0$) | Supp. Doc. C.1 | `MinimaxProblem.alg2UpperShufflingEpoch_descent_le` |
| Lemma 16 (Semi-shuffling Lyapunov bound) | Supp. Doc. C.2 | `MinimaxProblem.alg2UpperShufflingEpoch_lyapunov_le`, `MinimaxProblem.alg2Semi_lyapunov_step` |
| Theorem 2 / Theorem 7 (Semi-shuffling convergence & $S = 1$) | Section 4.2(a), Supp. Doc. C.2 | `semi_contraction_of_epoch_count`, `MinimaxProblem.alg2Semi_convergence_supp`, `MinimaxProblem.alg2Semi_convergence`, `MinimaxProblem.alg2Semi_convergence_one_step`, `MinimaxProblem.alg2Semi_kkt_complexity` |
| Lemma 17 (Multi-epoch full-shuffling Lyapunov bound) | Supp. Doc. C.3 | `MinimaxProblem.norm_gradUAvg_u0Star_sq_le`, `MinimaxProblem.alg2Full_lyapunov_step` |
| Theorem 3 / Theorem 8 (Full-shuffling convergence, $\mu_H > 0$) | Section 4.2(b), Supp. Doc. C.3 | `alg2CS_le_of_muH_pos`, `full_contraction_of_muH_pos`, `MinimaxProblem.alg2Full_convergence_muH_supp`, `MinimaxProblem.alg2Full_convergence_muH`, `MinimaxProblem.alg2Full_convergence_muH_h_zero`, `MinimaxProblem.alg2Full_kkt_complexity_muH` |
| Theorem 4 (Full-shuffling convergence, $\mu_h > 0, \mu_H \ge 0$) | Section 4.2(b) | `alg2CS_le_of_muh_pos`, `full_contraction_of_muh_pos`, `MinimaxProblem.alg2Full_convergence_muh_supp`, `MinimaxProblem.alg2Full_convergence_muh`, `MinimaxProblem.alg2Full_kkt_complexity_muh` |
| Potential $\mathcal{V}_\lambda$ & Lemma 18 (Properties of $\psi$) | Supp. Doc. C.4 | `MinimaxProblem.psiLowerReal`, `MinimaxProblem.lagrangianReal`, `MinimaxProblem.potentialV`, `MinimaxProblem.potentialV_nonneg`, `MinimaxProblem.psiLowerReal_quadratic_growth`, `MinimaxProblem.psiLowerReal_prox_sub_le` |
| Lemma 19 (Lagrangian upper-step inequality) | Supp. Doc. C.4 | `MinimaxProblem.lagrangianReal_upperStep_le` |
| Lemma 20 (Lower-level shuffling drift $\hat{\Delta}_t$) | Supp. Doc. C.4 | `MinimaxProblem.alg2GradUEst`, `MinimaxProblem.alg2LowerDrift`, `MinimaxProblem.alg2LowerDrift_le`, `MinimaxProblem.alg2GradUEst_sub_gradUAvg_sq_le` |
| Lemma 21 (One-epoch shuffling descent of $\psi$) | Supp. Doc. C.4 | `MinimaxProblem.alg2LowerShufflingEpoch_psi_descent_le` |
| Lemmas 22 & 23 (One-epoch potential bounds) | Supp. Doc. C.4 | `MinimaxProblem.potentialV_step_bound`, `MinimaxProblem.potentialV_full_shuffling_bound` |
| Theorem 5 / Theorem 9 ($S = 1$ full-shuffling convergence) | Section 4.2(c), Supp. Doc. C.4 | `MinimaxProblem.alg2OneEpoch_convergence_supp`, `MinimaxProblem.alg2OneEpoch_convergence`, `MinimaxProblem.alg2OneEpoch_kkt_complexity` |
| Section 5 Model Selection & Binary Classification Losses | Eq. (31), Section 5 | `l1Norm`, `l1UnitBall`, `stochasticMinimaxNLSetup`, `stochasticMinimaxNLSetup_Psi0_eq`, `binaryLoss1`, `binaryLoss2`, `binaryLoss3`, `binaryLoss4`, `stochasticMinimaxNLSetup_binaryModelSelection_Psi0_eq` |
| Joint `(NL)` & `(NC)` Witnesses & Instantiations | Sections 3–5 | `nlIntendedWitness`, `nlIntendedWitness_joint_hypotheses`, `nlIntendedWitness_option1_ne_option2`, `ncIntendedWitness`, `ncIntendedWitness_joint_hypotheses`, `ncIntendedWitness_alg2Semi_instantiation`, `ncIntendedWitness_alg2Full_muH_instantiation`, `ncIntendedWitness_alg2Full_muh_instantiation`, `ncIntendedWitness_alg2OneEpoch_instantiation` |

## Statement Notes

Nine statement discrepancies in the manuscript (un-squared $M_f$ in Assumption 5 Example 1,
diameter-only $\Lambda_1$ in Assumption 5 Example 2, combined residual norm vs. componentwise max
in Lemma 2(c), quadratic $Q_\gamma^2$ scaling of $L_\Psi$ and $\sqrt{\Lambda_0}$ step-size factor
in Theorem 6, $\|\nabla_u \mathcal{H}(w, u_0^*(w))\|^2$ vs. $\|\nabla\Phi_0(w)\|^2$ plus
full-shuffling `AssumptionA4` / floor $S$ / $+8(C_w + C_u)\eta^2$ in Lemmas 12–13, 17 & Theorems
3–4 / 8, floor rounding / factor-of-4 and $\frac{2}{L_u + \mu_h}$ vs. $\frac{2}{L_u + \mu_H}$
in the semi-shuffling bounds of Lemma 11 / Lemma 16 / Theorem 2 / Theorem 7, $\frac{\mu_\psi}{2}$ vs.
$2\mu_\psi$ quadratic growth in Lemma 18(a), the general-$K$ converse in Lemma 3(a), and
nonnegativity of $b$ on $\mathrm{dom}(h)$ in Lemma 3(c) / Theorem 6) are documented with twelve
machine-checked counterexamples and amended theorems in `## Formalization Notes`,
`Papers/arxiv_2410_22297/Counterexamples.lean`, and
`Papers/arxiv_2410_22297/AdditionalCounterexamples.lean`.

## Formalization Notes

### Source Statement Notes and Refinements (`arXiv:2410.22297`)

This section records nine statement discrepancies in the manuscript *"Shuffling Gradient-Based
Methods for Nonconvex-Concave Minimax Optimization"* (`arXiv:2410.22297`, NeurIPS 2024) identified
during formalization, together with their twelve machine-checked counterexamples on the
`MinimaxProblem` and `NLSetup` carriers (`Papers/arxiv_2410_22297/Counterexamples.lean` and
`Papers/arxiv_2410_22297/AdditionalCounterexamples.lean`) and the corresponding amended statements
proved across `Papers.arxiv_2410_22297`.

---

### 1. Un-Squared Lipschitz Constant $M_f$ in Assumption 5 Example 1

- **Source location:** `sections/SGM_main_paper_prelim.tex` (Assumption 5, Example 1)
  and `suppdocs/SGM_supp_docs_part1.tex` (Section A.2, Proof of Example 1).
- **Printed statement:** When $f$ is $M_f$-Lipschitz continuous on $\mathrm{dom}(f) = \mathbb{R}^p$,
  Assumption 5 holds with $\Lambda_0 = 1 + \nu$ and $\Lambda_1 = \frac{1 + \nu}{\nu} M_f$ for any
  $\nu > 0$ (derived via Young's inequality on $(\|\mathcal{G}_\eta(w)\| + M_f)^2$ without squaring
  $M_f$).
- **Counterexample:** `Papers.arxiv_2410_22297.counterexample_assumptionA3_lipschitz_unsquared_Mf`
  exhibits a 1D `MinimaxProblem 1 1 1` with $\mathcal{H}_0(w, u) = 3\sin(w_0) - \frac{1}{2}\|u\|^2$,
  $h = \delta_{\overline{B}(0, 1)}$, and $f(w) = 2\|w\|$ ($M_f = 2$, satisfying `AssumptionA0`,
  `AssumptionA2`, and `AssumptionA3_NC` with $\mu_H = 1, L_w = 3, L_u = 1$, $u_0^*(w) = 0$, and
  $\nabla\Phi_0(0) = 3 e_0$) at $\eta = 1$ and $\nu = 1$ where $\|\mathcal{G}_1(0)\|^2 = 1$ and
  $\|\nabla\Phi_0(0)\|^2 = 9 > 2 \cdot 1 + 2 \cdot 2 = 6$.
- **Amended statement:** `Papers.arxiv_2410_22297.MinimaxProblem.assumptionA3_of_lipschitz`
  proves Assumption 5 with $\Lambda_0 = 1 + \nu$ and $\Lambda_1 = \frac{1 + \nu}{\nu} M_f^2$ (and
  `MinimaxProblem.assumptionA4_of_lipschitz` proves the lower-level counterpart for $L_h$-Lipschitz
  $h$ with $\hat{\Lambda}_1 = \frac{1 + \nu}{\nu} L_h^2$).

---

### 2. Diameter-Only Constant $\Lambda_1$ in Assumption 5 Example 2

- **Source location:** `sections/SGM_main_paper_prelim.tex` (Assumption 5, Example 2)
  and `suppdocs/SGM_supp_docs_part1.tex` (Section A.2, Proof of Example 2).
- **Printed statement:** When $f = \delta_{\mathcal{W}}$ is the indicator of a nonempty closed
  convex bounded set $\mathcal{W}$ of diameter $D_{\mathcal{W}} = \mathrm{diam}(\mathcal{W})$,
  Assumption 5 holds with $\Lambda_0 = 1 + \nu$ and $\Lambda_1$ depending only on $\nu$ and
  $D_{\mathcal{W}}$ (specifically $\frac{1 + \nu}{\nu}(2 D_{\mathcal{W}} / \eta)^2$).
- **Counterexample:** `Papers.arxiv_2410_22297.counterexample_assumptionA3_indicator_diam_only`
  exhibits the non-singleton ball $\mathcal{W} = \overline{B}(0, 1) \subset \mathbb{R}^1$
  ($D_{\mathcal{W}} = 2 > 0$) with $f = h = \delta_{\mathcal{W}}$ and $\mathcal{H}_0(w, u) =
  C\sin(w_0) - \frac{1}{2}\|u\|^2$ (satisfying `AssumptionA0`, `AssumptionA2`, and
  `AssumptionA3_NC`, with $\nabla\Phi_0(0) = C e_0$), where $\|\mathcal{G}_\eta(0)\| \le 1/\eta$
  so `AssumptionA3` with $\Lambda_1 = \frac{1+\nu}{\nu}(2 D_{\mathcal{W}}/\eta)^2$ fails at $w = 0$
  for every $\nu > 0$ and $\eta > 0$.
- **Amended statement:** `Papers.arxiv_2410_22297.MinimaxProblem.assumptionA3_of_indicator_bounded`
  proves Assumption 5 with $\Lambda_0 = 1 + \nu$ and
  $\Lambda_1 = \frac{1 + \nu}{\nu}(D_{\mathcal{W}} / \eta + M_\Phi)^2$ whenever
  $\|\nabla\Phi_\gamma(w)\| \le M_\Phi$ on $\mathcal{W}$.

---

### 3. Combined Residual Norm vs. Componentwise Maximum in Lemma 2(c)

- **Source location:** `sections/SGM_main_paper_prelim.tex` (Lemma 2(c),
  Eq. (16)) and `suppdocs/SGM_supp_docs_part1.tex` (Section A, subsection
  `(e)`, line 124, proof of Lemma 2(c)).
- **Printed statement:** From componentwise bounds $\|r_w\| \le (1 + L_{\Phi_\gamma}\eta)\varepsilon$
  and $\|r_u\| \le \gamma D_b$, the proof concludes that the joint Euclidean norm satisfies
  $\|[r_w, r_u]\| = \sqrt{\|r_w\|^2 + \|r_u\|^2} \le \max\{(1 + L_{\Phi_\gamma}\eta)\varepsilon,
  \gamma D_b\}$ (missing up to a factor of $\sqrt{2}$ when both components are nonzero).
- **Counterexample:** `Papers.arxiv_2410_22297.counterexample_kkt_NL_combined_norm_max` constructs
  an `NLSetup 1 1 1 1` instance with $\mu_h = 0$, $\gamma = 1$, $D_b = 1$, $L_{\Phi_1} = 0$,
  $\eta = 1$, and $\|\mathcal{G}_1(\widehat{w}_T)\| = \varepsilon = 1$ at which every pair of KKT
  subgradient residuals $(r_w, r_u)$ satisfies
  $\|r_w\|^2 + \|r_u\|^2 = \frac{41}{25} > 1 = \max\{(1 + L_{\Phi_1}\eta)\varepsilon, \gamma
  D_b\}^2$.
- **Amended statement:** `Papers.arxiv_2410_22297.MinimaxProblem.IsEpsKKTPoint` formulates the
  componentwise $\max$-norm KKT residual condition $\max\{\|r_w\|, \|r_u\|\} \le \varepsilon$, and
  `Papers.arxiv_2410_22297.NLSetup.isEpsKKTPoint_of_norm_gradMapping_le_NL` proves the exact
  componentwise bounds $\|r_w\| \le (1 + L_{\Phi_\gamma}\eta) r$ and $\|r_u\| \le \gamma D_b$ (used
  in `NLSetup.alg1_kkt_complexity_convex_det` and `NLSetup.alg1_kkt_complexity_convex_rand`, which
  proves both the expected gradient-mapping bound and expected squared KKT residual bounds
  $\mathbb{E}[\|r_w\|^2] \le (1 + L_{\Phi_\varepsilon}\eta)^2 \varepsilon^2$ and
  $\mathbb{E}[\|r_u\|^2] \le (\varepsilon D_b)^2$; similarly
  `NLSetup.alg1_kkt_complexity_stronglyConvex_det` and
  `NLSetup.alg1_kkt_complexity_stronglyConvex_rand` prove the exact $\gamma = 0$ KKT residual
  bounds with $r_u = 0$).

---

### 4. Quadratic $Q_\gamma^2$ Scaling of $L_\Psi$ and $\sqrt{\Lambda_0}$ Step-Size Factor in Theorem 6 / Theorem 1

- **Source location:** `sections/SGM_main_paper_alg1.tex` (Theorem 1)
  and `suppdocs/SGM_supp_docs_part2.tex` (Lemma 10, Theorem 6).
- **Printed statement:** Theorem 6 defines $Q_\gamma:= \frac{M_F^2 \|K\|^2}{\mu_h + \gamma} +
  M_h L_F \|K\|$, states in its proof that $L_\Psi:= \frac{2 M_F^4 \|K\|^4}{(\mu_h + \gamma)^2} +
  4 M_h^2 \|K\|^2 L_F^2 \le 2 Q_\gamma$, sets the step-size bound $\eta \le \frac{1}{8 Q_\gamma}$
  without a $\sqrt{\Lambda_0}$ factor when verifying $4 L_{\Phi_\gamma}\eta + 8 L_\Psi \Lambda_0
  \eta^2 \le 1$, and writes $\frac{1}{T+1}\sum_{t=0}^T$ after summing $T$ per-epoch transitions.
- **Counterexample:** `Papers.arxiv_2410_22297.counterexample_alg1_linear_QGamma_and_step`
  exhibits a linear `NLSetup 1 1 1 1` satisfying `AssumptionA1` ($M_F = 2, L_F = 0, \|K\| = 1$),
  `AssumptionA2` ($\mu_h = 0, M_h = 1$), and `AssumptionA3` ($\Lambda_0 = 100$) at $\gamma = 1$,
  where $Q_\gamma = 4$, $L_\Psi = 32 > 8 = 2 Q_\gamma$, and at $\eta = \frac{1}{8 Q_\gamma} =
  \frac{1}{32}$ one has $4 L_{\Phi_\gamma}\eta + 8 L_\Psi \Lambda_0 \eta^2 = \frac{51}{2} > 1$.
- **Amended statement:** `Papers.arxiv_2410_22297.NLSetup.LPsi_le_four_mul_QGamma_sq` proves the sharp
  bound $L_\Psi \le 4 Q_\gamma^2$,
  `Papers.arxiv_2410_22297.NLSetup.step_conditions_of_le_inv_eight_QGamma_sqrt_Lambda0` proves
  both step-size conditions under $0 \le \eta \le \frac{1}{8 Q_\gamma \sqrt{\Lambda_0}}$, and
  `NLSetup.alg1_convergence_det` / `NLSetup.alg1_convergence_rand` prove the exact $T$-epoch
  ergodic bounds under this step-size condition. With $L_\Psi \le 4 Q_\gamma^2$, the resulting
  approximate-KKT oracle complexity is $O(n\varepsilon^{-3})$ when $\mu_h > 0$ ($\gamma = 0$,
  $Q_0 = O(1)$) and $O(n\varepsilon^{-4})$ when $\mu_h = 0$ ($\gamma = \varepsilon$,
  $Q_\varepsilon = O(\varepsilon^{-1})$, giving $\eta = O(\varepsilon^2)$ rather than the
  manuscript's $O(\varepsilon^{3/2})$ and $O(n\varepsilon^{-7/2})$ from $L_\Psi \le 2 Q_\gamma$)
  deterministically, and $O(\sqrt{n}\varepsilon^{-3})$ / $O(\sqrt{n}\varepsilon^{-4})$ under
  independent uniform random permutations when $\Lambda_1 = O(1/n)$.

---

### 5. Full-Shuffling `AssumptionA4`, Floor $S$, and $+8(C_w + C_u)\eta^2$ in Lemmas 12–13, 17 & Theorems 3–4 / 8

- **Source location:** `sections/SGM_main_paper_alg2.tex` (Theorem 3, Theorem 4, lines 132–145) and
  `suppdocs/SGM_supp_docs_part3.tex` (Lemma 12, Lemma 13, Lemma 17, Theorem 8, and the proof of
  Theorem 4, lines 142, 150, 762–1000).
- **Printed statement:** Line 142 and line 150 of `SGM_supp_docs_part3.tex` invoke
  Eq. (5) ($\nabla\Phi_0(w) = \nabla_w \mathcal{H}(w, u_0^*(w))$) to rewrite
  $\|\nabla_u \mathcal{H}(w, u_0^*(w))\|^2$ into $\|\nabla\Phi_0(w)\|^2$, and drop the Bregman
  divergence term $-\frac{2\hat{\eta}}{n}(1 - \frac{L_u \hat{\eta}}{n}) D_{i-1}^{s,t}$ without
  stating $L_u \hat{\eta} \le n$; consequently Lemma 17 and Theorems 3, 4, and 8 omit
  `AssumptionA4` (Assumption 6), use floor $S := \lfloor \frac{\ln(7/2)}{\mu\hat{\eta}} \rfloor$
  (yielding $S = 0$ when $\mu\hat{\eta} > \ln(7/2)$), and write $+8(C_w + C_u)\eta^2$ instead of
  $+8 C_w \eta^2 + 8 C_u \hat{\eta}^2$ on line 873; in addition, line 979 omits a factor $n$ in
  bounding $C_S$ when $\mu_h > 0$ (which cancels the $\frac{1}{n}$ prefactor in Lemma 17 at lines
  778, 782, while line 985 retains `/ n` and also misprints $\mu_H$ for $\mu_h$), and
  the step-size parameter condition in Theorem 8 writes $\sqrt{2\Lambda_0(\Theta_w + 1)}$ rather
  than $\sqrt{2\Lambda_0(3\Theta_w + 1)}$.
- **Counterexamples:**
  - `Papers.arxiv_2410_22297.counterexample_alg2_lower_shuffling_phi0_grad_mismatch` constructs a
    2-sample `MinimaxProblem 1 2 2` satisfying `AssumptionA0`, `AssumptionA2` ($\mu_h = 0, M_h =
    1$), and `AssumptionA3_NC` ($\mu_H = 1, L_u = 9, \Theta_u = \sigma_u = 0$) with $\nabla\Phi_0(0)
    = 0$ and $\hat{\eta} = 2/9$ ($L_u \hat{\eta} = 2 \le n$), for which both the printed
    lower-level reference sequence bound of Lemma 12 and the single-epoch bound of Lemma 13
    evaluate to $0$ on the right-hand side while the left-hand sides are strictly positive.
  - `Papers.arxiv_2410_22297.counterexample_alg2Full_fails_without_A4` constructs concrete
    2-sample `MinimaxProblem 1 2 2` instances (`P1` with $\mu_H = 1, \mu_h = 0$, and `P2` with
    $\mu_h = 1, \mu_H = 0$) satisfying `AssumptionA0`, `AssumptionA2`, `AssumptionA3_NC`, and
    `AssumptionA3` ($\Lambda_0 = 1, \Lambda_1 = 0$) without `AssumptionA4`, on which literal
    Lemma 17 fails at $t = 1$ and literal Theorems 8, 3, and 4 fail at $T = 1$.
  - `Papers.arxiv_2410_22297.counterexample_alg2Full_floor_S_and_eta_sq` shows both that
    $S = \lfloor \frac{\ln(7/2)}{\mu\hat{\eta}} \rfloor$ gives $S = 0$ (no lower-level contraction)
    when $\mu = 2, \hat{\eta} = 1$, and that the printed $+8(C_w + C_u)\eta^2$ bound in Theorem 8
    (`line 873`) fails on a concrete `MinimaxProblem 1 1 2` satisfying `AssumptionA0`–`AssumptionA4`.
- **Amended statement:** `MinimaxProblem.alg2LowerStarSeq_dist_sq_le` and
  `MinimaxProblem.alg2LowerShuffling_dist_sq_le` (`Alg2Common.lean`) retain the exact quantity
  $\|\nabla_u \mathcal{H}(w, u_0^*(w))\|^2$ under $L_u \hat{\eta} \le n$. In `Alg2MultiEpoch.lean`,
  `MinimaxProblem.norm_gradUAvg_u0Star_sq_le` bounds $\|\nabla_u \mathcal{H}(w, u_0^*(w))\|^2 \le
  \hat{\Lambda}_1$ under `AssumptionA4` (since $\widehat{\mathcal{G}}_{\hat{\eta}}(w, u_0^*(w)) =
  0$), and `MinimaxProblem.assumptionA4_of_h_zero` / `MinimaxProblem.alg2Full_convergence_muH_h_zero`
  recover $\hat{\Lambda}_1 = 0$ automatically when $h = 0$. Moreover, `alg2CS_le_of_muh_pos` proves
  $C_S \le \frac{n}{2\mu_h \hat{\eta}}$, `full_contraction_of_muh_pos` proves contraction for all
  $\mu_h \hat{\eta} > 0$ under $S \cdot \mu_h \hat{\eta} \ge \ln(7/2)$, and
  `MinimaxProblem.alg2Full_convergence_*` establish the exact $O(n\varepsilon^{-3})$ /
  $O(n\varepsilon^{-4})$ convergence bounds with $+8 C_w \eta^2 + 8 C_u \hat{\eta}^2$.

---

### 6. Semi-Shuffling Epoch Count, Factor-of-4, and Lower Step-Size Bound (Lemma 11, Lemma 16 & Theorem 2 / Theorem 7)

- **Source location:** `sections/SGM_main_paper_alg2.tex` (Theorem 2, line 120) and
  `suppdocs/SGM_supp_docs_part3.tex` (Lemma 11, Lemma 16, and Theorem 7, lines 528, 631, 641,
  644, 679, 685, 701, 741).
- **Printed statement:** Line 528 omits a factor $2$ on $\eta_t^2$ relative to line 599 of its
  proof (`2\omega^2 L_u^2 \kappa^2 \eta_t^2 + 4 L_w^2 \eta_t^2`); dividing line 679 by
  $\frac{\hat{\eta}}{2}$ places $2$ in the denominator on line 685 (`\frac{M_\omega(\eta)}{2\hat{\eta}}`
  instead of $\frac{2 M_\omega(\eta)}{\hat{\eta}}$); the epoch-count formula in Theorem 7
  uses floor $\lfloor \cdot \rfloor$ rather than ceiling $\lceil \cdot \rceil$, which yields $S = 0$
  whenever the threshold lies in $(0, 1)$; and `sections/SGM_main_paper_alg2.tex` line 120 plus
  `suppdocs/SGM_supp_docs_part3.tex` lines 641, 644, 701, and 741 write $\hat{\eta} \in (0,
  \frac{2}{L_u + \mu_h}]$ instead of $\hat{\eta} \in (0, \frac{2}{L_u + \mu_H}]$ (`(Lu + μH) *
  ηHat ≤ 2`, which Lemma 11 requires at line 41).
- **Counterexamples:**
  - `Papers.arxiv_2410_22297.counterexample_alg2_semi_floor_and_one_epoch` exhibits a
    `MinimaxProblem 1 1 1` satisfying `AssumptionA0`, `AssumptionA2`, `AssumptionA3_NC`, and
    `AssumptionA3` on which (i) for $\omega = 1, \hat{\eta} = 1/10, \eta = 1/100$, the printed floor
    formula gives $S = 2$ and violates the contraction inequality of Lemma 16, and (ii) for
    $\omega = 2, \hat{\eta} = 1/2, \eta = 1/100$, the floor formula gives $S = 0$ and the one-epoch
    Lyapunov bound of Lemma 16 fails along the trajectory from $(0, e_0)$.
  - `Papers.arxiv_2410_22297.counterexample_alg2_lower_step_size_muh_vs_muH` constructs a
    `MinimaxProblem 1 1 1` satisfying `AssumptionA0`, `AssumptionA2`, `AssumptionA3_NC`, and
    `AssumptionA3` with $\mu_H = L_u = 1$, $L_w = \mu_h = 0$, $M_h = 2$, $u_0^*(0) = 0$, and
    $\hat{\eta} = 2$, satisfying the misprinted Theorem 2 / Theorem 7 bound $0 < \hat{\eta}
    \le \frac{2}{L_u + \mu_h} = 2$ while violating Lemma 11's true hypothesis
    $(L_u + \mu_H)\hat{\eta} \le 2$ ($4 > 2$), so from $\widetilde{u}_0 = e_0 \in \mathrm{dom}(h)$
    with $S = 1$ the invoked Lemma 11 contraction inequality fails ($\widetilde{u}_1 = -e_0$,
    giving $\mathrm{LHS} = 1 > -1 = \mathrm{RHS}$).
- **Amended statement:** `Papers.arxiv_2410_22297.semi_contraction_of_epoch_count`,
  `MinimaxProblem.alg2Semi_lyapunov_step`, `MinimaxProblem.alg2Semi_convergence_supp`,
  `MinimaxProblem.alg2Semi_convergence`, and `MinimaxProblem.alg2Semi_convergence_one_step`
  (`Alg2SemiShuffling.lean`) prove the contraction and $O(n\varepsilon^{-3})$ convergence bounds
  under the true lower step-size condition $(L_u + \mu_H)\hat{\eta} \le 2$ and the sharp epoch
  lower bound $S \cdot \hat{\eta}\bigl(2\mu_h + \frac{2 L_u \mu_H}{L_u + \mu_H}\bigr) \ge
  \frac{1}{\omega} + \bigl(2\omega L_u^2 \kappa^2 + \frac{4 L_w^2}{\omega}\bigr)\eta^2$ (via
  $(1 + \alpha + \beta)^S \le (1 + \alpha)^S (1 + \beta)^S$, $(1 - \beta)(1 + \beta) \le 1$, and
  Bernoulli's inequality $1 + S(\alpha + \beta) \le (1 + \alpha + \beta)^S$ with $\alpha =
  2\mu_h\hat{\eta}$ and $\beta = \frac{2 L_u \mu_H \hat{\eta}}{L_u + \mu_H}$ for all $\mu_h
  \hat{\eta} \ge 0$). Moreover, `MinimaxProblem.alg2Semi_convergence_supp` matches the exact TeX
  step bound $2\omega L_u \kappa \eta \le 1$ (`suppdocs/SGM_supp_docs_part3.tex:631`) and
  `MinimaxProblem.alg2Semi_convergence_one_step` proves the $S = 1$ bound ($\omega = 2 / B_0'$)
  without any extra step-size assumptions by combining `MinimaxProblem.u0Star_lipschitz_Lw` (when
  $\omega < 1$ or $B_0' > 1$) and `MinimaxProblem.u0Star_lipschitz`.

---

### 7. Factor-of-4 in Quadratic Growth of $\psi$ (Lemma 18(a), Lemma 23 & Theorem 9)

- **Source location:** `suppdocs/SGM_supp_docs_part5.tex`
  (Lemma 18(a), Lemma 23, and Theorem 9).
- **Printed statement:** Lemma 18(a) states that $\mu_\psi$-strong convexity of
  $\psi(w, u) := -\mathcal{H}(w, u) + h(u)$ around its minimizer $u_0^*(w)$ implies
  $2\mu_\psi\|\widehat{u}_t - u_0^*(w)\|^2 \le \psi(w, \widehat{u}_t) - \psi(w, u_0^*(w))$ (writing
  $2\mu_\psi$ instead of $\frac{\mu_\psi}{2}$), and Lemma 23 / Theorem 9 propagate that constant
  into $\frac{3 C_1 \eta_t}{4\mu_\psi}$ and $\hat{\eta} = 15\kappa^2\eta$ (also omitting $\eta_t$ in
  $1 - (L_u + 3 C_1)\hat{\eta}_t$ on line 802 relative to line 882).
- **Counterexample:** `Papers.arxiv_2410_22297.counterexample_psi_quadratic_growth_factor_four`
  constructs a `MinimaxProblem 1 1 1` with $\mathcal{H}_0(w, u) = -\frac{1}{2}\|u\|^2$,
  $h = \delta_{\overline{B}(0, 2)}$ ($\mu_H = 1, \mu_h = 0, \mu_\psi = 1$), $\widetilde{u}_{t-1} =
  2 e_0 \in \mathrm{dom}(h)$, and $\hat{\eta} = 1/2$ ($(L_u + \mu_H)\hat{\eta} = 1 \le 2$), where
  $\widehat{u}_t = e_0$, $u_0^*(0) = 0$, and
  $2\mu_\psi\|\widehat{u}_t - u_0^*(0)\|^2 = 2 > \frac{1}{2} = \psi(0, \widehat{u}_t) - \psi(0,
  u_0^*(0))$.
- **Amended statement:** `MinimaxProblem.psiLowerReal_quadratic_growth`,
  `MinimaxProblem.potentialV_full_shuffling_bound`, `MinimaxProblem.alg2OneEpoch_convergence_supp`,
  `MinimaxProblem.alg2OneEpoch_convergence`, and `MinimaxProblem.alg2OneEpoch_kkt_complexity`
  (`Alg2OneEpoch.lean`) establish the sharp $\frac{\mu_\psi}{2}$ quadratic growth bound, the
  corrected one-epoch potential inequality with $\frac{3 C_1 \eta}{\mu_\psi}$ and
  $1 - (L_u + 3 C_1 \eta)\hat{\eta}$, and the resulting $O(n\varepsilon^{-3})$ single-epoch ($S = 1$)
  convergence bound under $\hat{\eta} = 60\kappa^2\eta = \Theta(\kappa^2\eta)$.

---

### 8. General-$K$ Converse of Lipschitz Continuity in Lemma 3(a)

- **Source location:** `suppdocs/SGM_supp_docs_part1.tex` (Lemma 3(a), line 80).
- **Printed statement:** $\mathrm{dom}(h)$ is bounded by $M_h$ if and only if $\phi_\gamma$ is
  $(M_h \|K\|)$-Lipschitz continuous (claiming the converse implication for arbitrary linear operators
  $K$).
- **Counterexample:** `Papers.arxiv_2410_22297.counterexample_phiGamma_lipschitz_converse_general_K`
  constructs a non-degenerate `NLSetup 1 2 2 1` with $K(u_0, u_1) = (u_0, 0)$ ($\|K\| = 1$,
  $K \neq 0$), $F_0(w) = (w_0, 0)$, $f \equiv 0$, $h = \delta_{\{u : |u_0| \le 1\}}$, and
  $b(u) = \frac{1}{2}\|u\|^2$ satisfying `AssumptionA0`, `AssumptionA1` ($L_F = 0, M_F = 1,
  \sigma_J = 1$), and $\mu_h = 0$-strong convexity of $h$, for which $\phi_1$ is
  $(1 \cdot \|K\|)$-Lipschitz, yet $\mathrm{dom}(h)$ is unbounded along the $u_1$-axis.
- **Amended statement:** `Papers.arxiv_2410_22297.NLSetup.phiGammaReal_lipschitz` proves the
  forward $(M_h\|K\|)$-Lipschitz bound for general $K$, while
  `Papers.arxiv_2410_22297.NLSetup.dom_h_bounded_of_phiGammaReal_lipschitz_of_id` and
  `Papers.arxiv_2410_22297.NLSetup.phiGammaReal_lipschitz_iff_of_id` (`NLEnvelopes.lean`) prove
  the repaired converse and full equivalence when $m = q$ and $K = \mathrm{id}_{\mathbb{R}^q}$ (via
  Fenchel–Moreau biconjugation on $h_\gamma = h + \gamma b$).

---

### 9. Nonnegativity of Smoothing Function $b$ on $\mathrm{dom}(h)$ in Lemma 3(c) & Theorem 6

- **Source location:** `sections/SGM_main_paper_prelim.tex` (line 122),
  `suppdocs/SGM_supp_docs_part1.tex` (Lemma 3(c), line 82), and
  `suppdocs/SGM_supp_docs_part2.tex` (Theorem 6, lines 514–515).
- **Printed statement:** Requiring only that $b : \mathbb{R}^q \to \mathbb{R}$ is $1$-strongly
  convex (without assuming $b \ge 0$ on $\mathrm{dom}(h)$), Lemma 3(c) claims
  $\phi_\gamma(v) \le \phi_0(v)$ and Theorem 6 deduces
  $\Psi_\gamma(\widetilde{w}_0) - \Psi_\gamma^\star \le \Psi_0(\widetilde{w}_0) - \Psi_0^\star
  + \gamma B_{\phi_0}$ where $B_{\phi_0} := \sup_{u \in \mathrm{dom}(h)} b(u)$.
- **Counterexample:** `Papers.arxiv_2410_22297.counterexample_phiGamma_le_phi0_without_b_nonneg`
  (`AdditionalCounterexamples.lean`) constructs an `NLSetup 1 1 1 1` with $F_0(w) = w$,
  $K = \mathrm{id}$, $f(w) = 2\|w - 2 e_0\|$, $h = \delta_{\overline{B}(0, 1)}$, and
  $b(u) = \frac{1}{2}\|u\|^2 - 1$ (satisfying `AssumptionA0`, `AssumptionA1`, `AssumptionA2`, and
  $B_{\phi_0} = -1/2 < 0$), for which $\phi_1(0) = 1 > 0 = \phi_0(0)$ and
  $\Psi_1(0) - \Psi_1^\star > \Psi_0(0) - \Psi_0^\star + 1 \cdot B_{\phi_0}$.
- **Amended statement:** `NLSetup.phiGamma_le_phi0`, `NLSetup.PsiGamma_real_le_Psi0_toReal`,
  `NLSetup.alg1_convergence_det`, `NLSetup.alg1_convergence_rand`,
  `NLSetup.alg1_kkt_complexity_convex_det`, and `NLSetup.alg1_kkt_complexity_convex_rand` state
  the explicit nonnegativity hypothesis `∀ u : Euc q, S.h u ≠ ⊤ → 0 ≤ S.b u` (`hb_nonneg`).

## Source & Attribution

- **Title:** *Shuffling Gradient-Based Methods for Nonconvex-Concave Minimax Optimization*
- **Authors:** Quoc Tran-Dinh, Trang H. Tran, Lam M. Nguyen
- **Original Copyright:** Copyright (c) 2024 Quoc Tran-Dinh, Trang H. Tran, Lam M. Nguyen
- **Source:** https://arxiv.org/abs/2410.22297 (`arXiv:2410.22297`, 38th Conference on Neural
  Information Processing Systems / NeurIPS 2024)
- **License:** Creative Commons Attribution 4.0 International (CC BY 4.0) —
  https://creativecommons.org/licenses/by/4.0/ (legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties:** The source work is licensed under CC BY 4.0 on an "as-is" basis,
  provided without warranties or conditions of any kind, either express or implied (see Section 5 of
  https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications & Non-Endorsement:** Adapted (AI-generated Lean 4 formalization) from the source
  paper. Mathematical definitions, algorithms, lemmas, theorems, corollaries, and model examples
  were translated and formalized in Lean 4, with statement refinements documented in
  `## Formalization Notes`. No endorsement by the original authors is implied.
