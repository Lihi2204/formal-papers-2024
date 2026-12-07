# Single-Loop Stochastic Algorithms for Difference of Max-Structured Weakly Convex Functions

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`namespace Papers.arxiv_2405_18577`) of the theoretical results of Quanqi Hu, Qi Qi, Zhaosong Lu, and Tianbao Yang, *Single-Loop Stochastic Algorithms for Difference of Max-Structured Weakly Convex Functions* (`arXiv:2405.18577v4`, compiled source `SLDC_arxiv_v3.tex`).

## Source & Attribution

- **Title**: *Single-Loop Stochastic Algorithms for Difference of Max-Structured Weakly Convex Functions*
- **Author(s)**: Quanqi Hu, Qi Qi, Zhaosong Lu, Tianbao Yang
- **Copyright**: Copyright © 2024 Quanqi Hu, Qi Qi, Zhaosong Lu, Tianbao Yang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.18577 (`arXiv:2405.18577`, formalized version `arXiv:2405.18577v4`); arXiv math.OC
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, convergence theorems, application models, joint non-vacuity witnesses, and source-errata counterexamples are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.

- **Formalized mathematical scope**:
  - Problem formulations (Eqs. (1)–(3)), Fréchet subdifferential (Definition 3.1), nearly $\varepsilon$-criticality and nearly $\varepsilon$-stationarity (Definition 3.2), SMAG algorithms (Algorithms 1–3), and standing assumptions (Assumptions 4.1, 4.6, and 4.8).
  - Analytic foundations: continuity of weakly convex functions, Fréchet/Clarke subgradient bridges, Lipschitzness of `TauCeti.proximalMap`, Moreau envelope smoothness, repaired Proposition 3.3, Danskin/weak-convexity preservation under compact maximization (Eq. (1)), Lemma 3.4, Lemma 4.2, Lemma 4.3, Sion minimax saddle optimality, and optimal proximal subgradient bounds.
  - Conditional and full $L^2(P)$ proximal/dual recursions (Lemma 4.4 and Lemma A.1), product-measure measurability and $L^2$ integrability, Lyapunov telescoping, detailed non-asymptotic and asymptotic $\mathcal{O}(\varepsilon^{-4})$ convergence guarantees for DMax (Theorem A.2 and Theorem 4.5), DWC (Corollary A.3 and Corollary 4.7), and WCSC min-max (Corollary A.4 and Corollary 4.9), including exact step-size and complexity invariance between the repaired and paper $L_F$ formulas (`thm1_full_paperLF`, `cor1_full_paperLF`, `cor2_full_paperLF`).
  - Section 5 problem formulations (Eqs. (7)–(9), with Eq. (9) repaired) and joint non-vacuity witnesses (`dmax_joint_nonvacuous`, `dwc_joint_nonvacuous`, `wcsc_joint_nonvacuous`) on nontrivial `Measure.infinitePi` Bernoulli–Rademacher probability spaces.
  - Explicit formal refutations and repairs for two literal source discrepancies (Proposition 3.3 and Eq. (9)), detailed in [Formalization Notes](#formalization-notes).
- **Excluded non-mathematical empirical material**: Empirical training curves, ablation plots (Figure 1 and Appendix B ablation figures), dataset preparation details, hyperparameter grid searches, and experimental tables (CelebA fairness table) in Section 5 and Appendix B are not formalized.
- **Mathematical faithfulness notes**:
  - Lemma 4.4 and Lemma A.1 are proved across all parameter regimes $q = \eta_1 \mu > 0$ ($q \le 1/2$, $1/2 < q \le 1$, and $1 < q$) via the dual argmax diameter bound `norm_sub_argmax_le_div_of_strongConcaveOn`.
  - In Section 5.2 (Eq. (8)), both the squared loss $(c - t)^2$ (`opaucPairwiseSqLoss`) and the squared hinge loss $(\max(0, c - t))^2$ (`opaucPairwiseSqHingeLoss`) are formalized and proved convex for linear score functions (`convexOn_opauc_linear`).
  - Algorithm 3 (`WCSCConvergence.lean`) formalizes the single-branch estimator $G_{t+1} = \gamma^{-1}(x_t - x_\phi^{t+1})$ with noise constant `384` (matching Corollary A.4), rather than wrapping the two-branch `768`-constant DMax recursion.

## Canonical Shared Carriers

The formalization builds directly on canonical shared definitions and theorems from `Mathlib`, `TauCeti`, and `PaperLib`:

- **Moreau envelopes, proximal maps, and smoothness** (`TauCeti`): `TauCeti.moreauYosida`, `TauCeti.moreauEnvelope`, `TauCeti.proximalMap`, `TauCeti.HasLipschitzGrad`.
- **Weak convexity, strong concavity, projection, and minimax** (`PaperLib` & `Mathlib`): `NonsmoothOptimization.IsWeaklyConvex`, `StrongConcaveOn`, `Optimization.metricProj`, `VariationalAnalysis.innerFrechetSubdiff`, `Optimization.hingeLoss`, `Optimization.logisticLoss`, Sion minimax (`PaperLib.Optimization.Minimax.SionMinimax`), Danskin envelope (`DanskinEnvelope`), and inexact descent (`InexactDescent`).
- **Product Hilbert and probability spaces** (`Mathlib`): `WithLp 2 (W × EuclideanSpace ℝ (Fin nPos))`, `Measure.infinitePi`, `iIndepFun`, `HasLaw`.

## Module Map

Root export module: `Papers/arxiv_2405_18577.lean`.

| Module | Source correspondence (`SLDC_arxiv_v3.tex`) | Key declarations |
| :--- | :--- | :--- |
| `Defs.lean` | Eqs. (1)–(3), Definitions 3.1–3.2, Algorithms 1–3, Assumptions 4.1, 4.6, 4.8 | `dmaxPhi`, `dmaxObj`, `uniqueArgmax`, `moreauApprox`, `moreauApproxGrad`, `frechetSubgradSet`, `IsNearlyEpsCritical`, `IsNearlyEpsStationary`, `smagIter`, `smagDWCIter`, `smagWCSCIter`, `DMaxAssumptions`, `DWCAssumptions`, `WCSCAssumptions` |
| `MoreauBounds.lean` | Section 3 preliminaries, Proposition 3.3 (repaired), Lemma 3.4, Lemma 4.2, Lemma 4.3 | `continuous_of_isWeaklyConvex`, `subgradient_le_of_mem_frechetSubgradSet`, `hasLipschitzGrad_moreauEnvelope_of_isWeaklyConvex`, `hasLipschitzGrad_moreauApprox_repaired`, `hasLipschitzGrad_moreauApprox_max`, `isWeaklyConvex_dmaxPhi`, `isNearlyEpsCritical_of_moreau_bound`, `isNearlyEpsStationary_of_moreau_bound`, `norm_uniqueArgmax_sub_le`, `norm_sub_argmax_le_div_of_strongConcaveOn`, `norm_proximal_subgradient_le_of_isWeaklyConvex`, `inexact_descent_half_smooth_le` |
| `ErrataCounterexamples.lean` | Proposition 3.3 (disproved) | `errataCounterΦ`, `errataCounterΨ`, `moreauApprox_errataCounter_bddBelow`, `prop1_literal_false_of_nontrivial`, `prop1_literal_false_real`, `prop1_literal_false_euclidean1` |
| `SionSaddle.lean` | Proof of Lemma 4.4 (saddle optimality) | `isMinOn_dmaxPhi_slice_of_proximalMap`, `norm_gradY_le_M`, `norm_proximal_subgradient_le_M`, `metricProj_argmax_add_smul` |
| `OneStepError.lean` | Proof of Lemma 4.4 (one-step recursion) | `oneStep_branch_error_bound` |
| `SmagL2.lean` | Algorithm 1 measurability & $L^2$ integrability | `finSnocEquiv`, `smagEval`, `smagIter_eq_smagEval`, `smagIter_y_mem`, `smagIter_z_mem`, `measurable_smagEval`, `map_smagHistory_prod_eq`, `map_smagHistory_succ_eq`, `integrable_smagEval_sq`, `integrable_smagIter_sq`, `integrable_moreauApprox_smagIter` |
| `ProximalError.lean` | Lemma 4.4, Lemma A.1 | `lem2_proximal_error_phi_succ`, `lem2_proximal_error_phi`, `lem5_proximal_error_psi_succ`, `lem5_proximal_error_psi` |
| `DMaxCore.lean` | Eq. (6), Theorem A.2 proof core | `smagAlpha`, `smagTau`, `smagNu`, `smagLFRepaired`, `smagLFPaper`, `smagEta1`, `smagP0`, `smagT`, `smagEta1_eq_of_le_repaired`, `smagT_eq_of_le_repaired`, `ineq_grad_error`, `dmax_telescoping_core` |
| `DMaxConvergence.lean` | Theorem A.2, Theorem 4.5 | `thm1_full`, `thm1_full_paperLF`, `thm1` |
| `DWCConvergence.lean` | Algorithm 2, Corollary A.3, Corollary 4.7 | `dwcAlpha`, `dwcTau`, `dwcP0`, `dmaxPhi_const_singleton`, `smagIter_singleton_eq_smagDWCIter`, `dwcAssumptions_toDMaxAssumptions`, `cor1_full`, `cor1_full_paperLF`, `cor1` |
| `WCSCConvergence.lean` | Algorithm 3, Corollary A.4, Corollary 4.9 | `wcscEval`, `wcscAlpha`, `wcscTau`, `wcscLFRepaired`, `wcscLFPaperSing`, `wcscEta1`, `wcscP0`, `wcscT`, `lem2_wcsc_proximal_error_succ`, `wcsc_telescoping_core`, `cor2_full`, `cor2_full_paperLF`, `cor2` |
| `Applications.lean` | Section 5: Eq. (7) (PU learning), Eq. (8) (OPAUC), Eq. (9) (adversarial fairness OPAUC, disproved & repaired), joint non-vacuity | `puObj`, `puObj_eq_sub`, `isWeaklyConvex_pu_decomposition`, `convexOn_pu_hinge`, `opaucObj`, `isWeaklyConvex_opauc`, `convexOn_opauc_linear`, `opaucFairObjLiteral`, `opaucFairObjRepaired`, `not_strongConcaveOn_opaucFairObjLiteral`, `isStrongConcaveOn_opaucFairObjRepaired`, `isWeaklyConvex_opaucFairObjRepaired`, `dmax_joint_nonvacuous`, `dwc_joint_nonvacuous`, `wcsc_joint_nonvacuous` |

## Formalization Notes

### Formalization Errata and Statement Discrepancies (`arXiv:2405.18577v4`)

This section records statement discrepancies identified in the compiled LaTeX source `SLDC_arxiv_v3.tex` (`arXiv:2405.18577v4`) during formalization in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Each entry cites the exact compiled location, states a formal counterexample theorem verified under all standing assumptions, and documents the repaired formulation used downstream.

---

### 1. Proposition 3.3 Smoothness Constant (Section 3, `SLDC_arxiv_v3.tex` L410–412)

- **Compiled source statement** (Proposition 3.3, `SLDC_arxiv_v3.tex` L410–412, citing Proposition EC.1.2 in Sun and Sun 2022):
  > Assume $\Phi(\cdot)$ and $\Psi(\cdot)$ are $\delta_{\phi}, \delta_{\psi}$-weakly convex respectively. Then $F_{\gamma}(x) = \Phi_{\gamma}(x) - \Psi_{\gamma}(x)$ is $L_F$-smooth, where $L_F = \frac{2}{\gamma - \gamma^2 \min\{\delta_{\psi}, \delta_{\phi}\}}$.
- **Discrepancy**: When $\delta_{\phi} \neq \delta_{\psi}$, replacing the individual parameters by $\min\{\delta_{\psi}, \delta_{\phi}\}$ can strictly underestimate the gradient Lipschitz constant of $F_{\gamma} = \Phi_{\gamma} - \Psi_{\gamma}$. Since $\Phi_{\gamma}$ is $(\gamma - \gamma^2 \delta_{\phi})^{-1}$-smooth and $\Psi_{\gamma}$ is $(\gamma - \gamma^2 \delta_{\psi})^{-1}$-smooth, the sharp triangle-inequality smoothness constant is
  $$L_{F,\mathrm{repaired}} = \frac{1}{\gamma - \gamma^2 \delta_{\phi}} + \frac{1}{\gamma - \gamma^2 \delta_{\psi}} \le \frac{2}{\gamma - \gamma^2 \max\{\delta_{\phi}, \delta_{\psi}\}}.$$
- **Formal disproof (`Papers/arxiv_2405_18577/ErrataCounterexamples.lean`)**:
  - `Papers.arxiv_2405_18577.prop1_literal_false_of_nontrivial` (with concrete specializations `prop1_literal_false_real` on `ℝ` and `prop1_literal_false_euclidean1` on `EuclideanSpace ℝ (Fin 1)`):
    On any nontrivial real Hilbert space $E$, taking $\delta_{\phi} = 1$, $\delta_{\psi} = 0$, $\gamma = 9/10$, $\Phi(x) = \max(-\tfrac{1}{2}\Vert x \Vert^2, -2)$ (`errataCounterΦ`), and $\Psi(x) = 0$ (`errataCounterΨ`) satisfies every standing and local hypothesis ($0 \le \delta_{\phi}, \delta_{\psi}$, $0 < \gamma$, $0 < 1 - \delta_{\phi}\gamma$, $0 < 1 - \delta_{\psi}\gamma$, global continuity of $\Phi$ and $\Psi$, and global lower boundedness $-2 \le F_{\gamma}(x)$ via `moreauApprox_errataCounter_bddBelow`). For any unit vector $e \in E$, the literal bound evaluates to $\frac{2}{9/10 - (9/10)^2 \cdot 0} \cdot \frac{1}{10} = \frac{2}{9}$, whereas $\Vert \nabla F_{\gamma}(0) - \nabla F_{\gamma}(\tfrac{1}{10} e) \Vert = 1 > \frac{2}{9}$.
- **Repair and downstream invariance**:
  - **Repaired Proposition 3.3** (`Papers/arxiv_2405_18577/MoreauBounds.lean`): `hasLipschitzGrad_moreauApprox_repaired` establishes smoothness with constant `smagLFRepaired γ δ_ϕ δ_ψ = (γ - γ^2 * δ_ϕ)⁻¹ + (γ - γ^2 * δ_ψ)⁻¹`, and `hasLipschitzGrad_moreauApprox_max` establishes the symmetric `max`-corrected bound `2 / (γ - γ^2 * max δ_ϕ δ_ψ)`.
  - **Theorem 4.5, Corollaries 4.7 and 4.9, Theorem A.2, and Corollaries A.3–A.4** (`DMaxCore.lean`, `DMaxConvergence.lean`, `DWCConvergence.lean`, `WCSCConvergence.lean`): Because $L_F$ only enters $\eta_1$ and $T$ through $\min(\cdot, 1/(2 L_F \tau))$ and $2 L_F \tau \le \max(2 / (\gamma^2 (\gamma^{-1} - \delta_{\phi})), 2 / (\gamma^2 (\gamma^{-1} - \delta_{\psi})))$ holds for every $0 < L_F \le L_{F,\mathrm{repaired}}$ (and up to $2 \cdot \mathrm{wcscLFRepaired}$ in the single-branch WCSC schedule), `smagEta1_eq_of_le_repaired`, `smagT_eq_of_le_repaired`, `wcscEta1_eq_of_le_two_repaired`, and `wcscT_eq_of_le_two_repaired` prove that both the repaired constant and the literal paper formula `smagLFPaper` induce the exact same step sizes and iteration complexity thresholds (`thm1_full`, `thm1_full_paperLF`, `cor1_full`, `cor1_full_paperLF`, `cor2_full`, `cor2_full_paperLF`).

---

### 2. Adversarial Fairness Regularized OPAUC Sign (Section 5.2, Eq. (9), `SLDC_arxiv_v3.tex` L714–716)

- **Compiled source statement** (Section 5.2, Eq. (9), `SLDC_arxiv_v3.tex` L713–716):
  > $\min_{\mathbf{w}, \mathbf{s} \in \mathbb{R}^{n_+}} \max_{\mathbf{w}_a} F_{\mathrm{pauc}}(\mathbf{w}, \mathbf{s}) + \alpha F_{\mathrm{fair}}(\mathbf{w}, \mathbf{w}_a) + \frac{\lambda_0}{2} \Vert \mathbf{w}_a \Vert_2^2$
  >
  > It is clear that the problem is WCSC.
- **Discrepancy**: In a maximization over $\mathbf{w}_a$ (with $\lambda_0 > 0$ and $\alpha \ge 0$), the quadratic term $+\frac{\lambda_0}{2}\Vert \mathbf{w}_a \Vert_2^2$ is strictly convex in $\mathbf{w}_a$, whereas the logistic cross-entropy fairness objective $F_{\mathrm{fair}}(\mathbf{w}, \mathbf{w}_a)$ (`fairRegObj`) is concave in $\mathbf{w}_a$ and bounded above by $0$ on positive-label samples. Thus the literal $+\frac{\lambda_0}{2}\Vert \mathbf{w}_a \Vert_2^2$ term makes the objective diverge to $+\infty$ as $\Vert \mathbf{w}_a \Vert \to \infty$ and prevents concavity (and hence $\mu$-strong concavity) in $\mathbf{w}_a$. The WCSC formulation requires the opposite sign $-\frac{\lambda_0}{2}\Vert \mathbf{w}_a \Vert_2^2$.
- **Formal disproof (`Papers/arxiv_2405_18577/Applications.lean`)**:
  - `Papers.arxiv_2405_18577.not_strongConcaveOn_opaucFairObjLiteral`: On any nontrivial real Hilbert space $W_a$, for every $\lambda_0 > 0$, $\alpha \ge 0$, $\mu \ge 0$, point-mass measure `Measure.dirac (x₀, 1)`, and identity fairness head, the literal objective `opaucFairObjLiteral` is not `StrongConcaveOn Set.univ μ` in $\mathbf{w}_a$.
- **Repair (`Papers/arxiv_2405_18577/Applications.lean`)**:
  - `opaucFairObjRepaired` replaces `+ (lam0 / 2) * ‖w_a‖ ^ 2` with `- (lam0 / 2) * ‖w_a‖ ^ 2`.
  - `isStrongConcaveOn_opaucFairObjRepaired` proves global $\lambda_0$-strong concavity in $\mathbf{w}_a$ on any convex domain $Y$ (`StrongConcaveOn Y lam0`), and `isWeaklyConvex_opaucFairObjRepaired` proves weak convexity in $(\mathbf{w}, \mathbf{s})$ for bounded linear representation maps.
