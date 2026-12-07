# Exact Representation and Efficient Approximations of Linear MPC Laws via HardTanh Type Deep Neural Networks (`arXiv:2401.05076v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All line numbers and labels below refer to the compiled LaTeX source
`main_rev1.tex` (`arXiv:2401.05076v1`, Daniela Lupu and Ion
Necoara, *Exact representation and efficient approximations of linear model predictive control laws
via HardTanh type deep neural networks*, *Systems and Control Letters*, 2024).

1. **Multiplication closure of min-max affine functions (Section 2.2, line 364; Section 3, Lemma 2
   proof, line 439)**
   - **Note**: Both passages state that min-max affine functions are closed under
     "multiplication" alongside addition, minimization, maximization, and composition. While
     closure holds for scalar multiplication (`Papers.arxiv_2401_05076.IsMinMaxAffineOn.smul`), addition
     (`Papers.arxiv_2401_05076.IsMinMaxAffineOn.add`), `min` (`Papers.arxiv_2401_05076.IsMinMaxAffineOn.min`), `max`
     (`Papers.arxiv_2401_05076.IsMinMaxAffineOn.max`), and composition (`Papers.arxiv_2401_05076.IsMinMaxAffineOn.comp`),
     pointwise multiplication of two affine functions yields a quadratic function rather than a
     piecewise-affine function.
   - **Formal counterexample**: `Papers.arxiv_2401_05076.not_isMinMaxAffineOn_sq_Icc` and
     `Papers.arxiv_2401_05076.not_isMinMaxAffineOn_sq` in
     [`MinMaxLattice.lean`](Papers/arxiv_2401_05076/MinMaxLattice.lean) show that `x ↦ x 0 * x 0` is not min-max affine
     even on the compact convex interval `{x : Fin 1 → ℝ | x 0 ∈ Icc (0 : ℝ) 1}` (nor on
     `Set.univ`).
   - **Resolution**: Formalize scalar multiplication (`IsMinMaxAffineOn.smul`), addition, `min`,
     `max`, `hardTanh`, and vector composition (`IsMinMaxAffineOn.comp`), which suffice for all
     results in Sections 2–4.

2. **Inverse condition-ratio convention in convergence bounds (Section 2.2, Eq. (10), lines 369–375)**
   - **Note**: In Eq. (10), $\kappa$ denotes the inverse condition ratio
     $\mu / L = \lambda_{\min}(\mathbf{H}) / \lambda_{\max}(\mathbf{H}) \in (0, 1]$ so that
     $1 - \kappa \in [0, 1)$ and $1 - \sqrt{\kappa} \in [0, 1)$, rather than the reciprocal
     $L / \mu \ge 1$.
   - **Resolution**: `Papers.arxiv_2401_05076.pgdIter_dist_sq_le`,
     `Papers.arxiv_2401_05076.pgdIter_dist_sq_le_box_diam`,
     `Papers.arxiv_2401_05076.apgdIter_dist_sq_le`, and
     `Papers.arxiv_2401_05076.apgdIter_dist_sq_le_box_diam` in [`MPCQP.lean`](Papers/arxiv_2401_05076/MPCQP.lean) state the
     exact Rayleigh bounds $0 < \mu \le L$ explicitly with contraction factors $1 - \mu / L$ and
     $1 - \sqrt{\mu / L}$.

3. **Two-argument HardTanh maximum identity on disjoint intervals (Section 3, Lemma 3, line 473)**
   - **Note**: The proof writes
     $$\max(u_1, u_2) = \eta(u_2 - u_1, 0, \overline{u}_2 - \underline{u}_1) +
     \eta(u_1, \underline{u}_1, \overline{u}_1)$$
     for $u_1 \in [\underline{u}_1, \overline{u}_1]$ and
     $u_2 \in [\underline{u}_2, \overline{u}_2]$, where $\underline{u}_i, \overline{u}_i$ are the
     minimum and maximum of $c_i^\top x + d_i$ over $\mathbb{X}$. When the value ranges are
     disjoint with $\overline{u}_2 < \underline{u}_1$, the threshold $\overline{u}_2 -
     \underline{u}_1$ is negative, violating $\underline{\gamma} \le \overline{\gamma}$ in
     Eq. (12) (lines 420–426) and returning $\overline{u}_2 - \underline{u}_1 + u_1 < u_1 =
     \max(u_1, u_2)$.
   - **Formal counterexample**: `Papers.arxiv_2401_05076.max_eq_hardTanh_disjoint_intervals_counterexample`
     (for $u_1 = 2 \in [2, 3]$, $u_2 = 1 \in [0, 1]$) and
     `Papers.arxiv_2401_05076.max_eq_hardTanh_disjoint_intervals_affine_counterexample` (for the affine maps
     $A_1(x) = x_0 + 2$ and $A_2(x) = x_0$ on the compact convex set $[0, 1] \subseteq \mathbb{R}^1$
     with their exact attained minima and maxima) in [`MinMaxLattice.lean`](Papers/arxiv_2401_05076/MinMaxLattice.lean).
   - **Resolution**: Replacing the upper clamping threshold by $\max(0, \overline{u}_2 -
     \underline{u}_1)$ preserves $0 \le \max(0, \overline{u}_2 - \underline{u}_1)$ and makes the
     two-neuron maximum identity valid for all intervals (`Papers.arxiv_2401_05076.max_eq_hardTanh_add_hardTanh`,
     used in `Papers.arxiv_2401_05076.exists_htnn_max_real` and `Papers.arxiv_2401_05076.exists_htnn_maxAffine`).

4. **Parallel connection of HardTanh networks: width equality vs. inequality and bounded domain
   (Section 3, Lemma 5, lines 496–507; Theorem 2, lines 558–593)**
   - **Discrepancy (a) — width equality vs. inequality (Lemma 5 and Theorem 2)**: Lemma 5 states
     the parallel-connection maximum hidden width as an equality
     $w = \sum_{i=1}^l \max(w^{[i]}, 2 m_i)$ alongside
     $r = \sum_{i=1}^l (r^{[i]} + 2 m_i (\zeta - \zeta^{[i]}))$. Because every network satisfies
     $w \le r$ (`Papers.arxiv_2401_05076.HardTanhNetwork.maxWidth_le_numHiddenNeurons`), both
     equalities cannot hold simultaneously when all branches already have depth $\zeta$ and
     $w^{[i]} < 2 m_i$. Theorem 2 inherits this statement from Lemma 5, writing
     $w = \sum_{i=1}^{n_u} \max(w_i, 2)$ for the parallel connection of $n_u$ scalar `HTNN`s.
   - **Discrepancy (b) — unbounded global domain**: Lemma 5 omits a boundedness assumption on the
     input domain. Because every HardTanh hidden layer clamps its outputs into a compact interval,
     every `HardTanhNetwork` with $\zeta \ge 2$ is globally bounded on $\mathbb{R}^{n_x}$
     (`Papers.arxiv_2401_05076.HardTanhNetwork.exists_bound_of_two_le_numLayers`), so a depth-$1$ unbounded
     affine network and a depth-$2$ HardTanh network cannot be combined in parallel globally on
     $\mathbb{R}$ by any depth-$2$ `HardTanhNetwork`.
   - **Formal counterexamples**: `Papers.arxiv_2401_05076.HardTanhNetwork.not_exists_parallel_eq_width_and_neurons`
     and `Papers.arxiv_2401_05076.HardTanhNetwork.not_exists_global_parallel_unbounded` in
     [`HTNN.lean`](Papers/arxiv_2401_05076/HTNN.lean).
   - **Resolution**: `Papers.arxiv_2401_05076.HardTanhNetwork.exists_parallel` and
     `Papers.arxiv_2401_05076.HardTanhNetwork.exists_parallel_of_isCompact` establish the exact depth $\zeta$,
     the exact hidden neuron count $r$, and the repaired width inequality
     $w \le \sum_{i=1}^l \max(w^{[i]}, 2 m_i)$ on any set $X$ where branch outputs are uniformly
     bounded (in particular on any compact set $X$, matching Theorems 1 and 2). Correspondingly,
     Theorem 2 (`Papers.arxiv_2401_05076.exists_htnn_vector_minMax` in
     [`ExactRepresentation.lean`](Papers/arxiv_2401_05076/ExactRepresentation.lean)) repairs `w =` to the valid inequality
     $w \le \sum_{i=1}^{n_u} \max(w_i, 2)$ while preserving the exact depth $\zeta$, exact neuron
     count $r$, and all aggregate complexity bounds.

5. **Width bound in Theorem 1 at $l = 1$ (Section 3, Theorem 1, line 518)**
   - **Note**: Theorem 1 states $w \le \mathbb{I}[l > 1]\, l \max(m, 2)$, which evaluates to
     $0$ when $l = 1$ regardless of $m$. In contrast, Lemma 3 (line 455) yields
     $w(m) = m$ when $m > 1$, and the proof of Theorem 1 (line 540) derives the unconditional bound
     $w \le l \max(m, 2)$.
   - **Formal counterexample**: `Papers.arxiv_2401_05076.not_width_zero_scalar_minMax_l_eq_one` in
     [`ExactRepresentation.lean`](Papers/arxiv_2401_05076/ExactRepresentation.lean) constructs the convex max-affine
     function $M(x) = \max(0, x_0)$ ($l = 1$, $m = 2$) on the compact set
     $\{x : \mathrm{Fin}\,1 \to \mathbb{R} \mid x_0 \in [-1, 1]\}$ and proves that no
     `HardTanhNetwork` with `maxWidth ≤ 0` can represent $M$ there.
   - **Resolution**: `Papers.arxiv_2401_05076.exists_htnn_scalar_minMax` proves both the sharp piecewise bound
     $w \le \mathbb{I}[l > 1]\, l \max(m, 2) + \mathbb{I}[l = 1 \land m > 1]\, m$ and the
     unconditional bound $w \le l \max(m, 2)$, while `Papers.arxiv_2401_05076.exists_htnn_scalar_minMax_gt_one`
     retains the exact indicator formula whenever $l > 1$.

6. **Unfolded `U-HTNN` parameter matching in Theorem 3 (Section 4, Theorem 3, line 703)**
   - **Note**: Theorem 3 states $Q_1^{[k]} = \alpha_k \mathbf{H}$ and
     $Q_2^{[k]} \in \mathbb{R}^{\nu \times \nu}$. However, the `U-HTNN` weights (lines 659 and 672)
     already form $I_\nu - \alpha^{[k]} Q_1^{[k]}$, so setting $Q_1^{[k]} = \alpha_k \mathbf{H}$
     produces $I_\nu - \alpha_k^2 \mathbf{H}$ rather than $I_\nu - \alpha_k \mathbf{H}$ whenever
     $\alpha_k \notin \{0, 1\}$, and $Q_2^{[k]} = \mathbf{A}^\top \mathbf{Q} \mathbf{A}_N$ has
     shape $\nu \times n_x$ rather than $\nu \times \nu$.
   - **Formal counterexample**: `Papers.arxiv_2401_05076.uhtnn_source_alpha_double_count_counterexample` in
     [`UnfoldedHTNN.lean`](Papers/arxiv_2401_05076/UnfoldedHTNN.lean) exhibits $H = I_1 \succ 0$, $\alpha = 1/2$, $u_0 = 1$,
     $x_0 = 0$ on $[-10, 10]$ where setting $Q_1 = \alpha H$ gives $3/4 \ne 1/2$.
   - **Resolution**: `Papers.arxiv_2401_05076.uhtnn_eq_apgdIter`, `Papers.arxiv_2401_05076.uhtnn_eq_pgdIter`,
     `Papers.arxiv_2401_05076.uhtnn_mpc_eq_apgdIter`, and `Papers.arxiv_2401_05076.uhtnn_mpc_eq_pgdIter` prove exact
     (A)PGD recovery under $Q_1^{[k]} = \mathbf{H}$ and $Q_2^{[k]} \in \mathbb{R}^{\nu \times n_x}$.

7. **First-layer weight of `S-U-HTNN` under $\mathbf{R} = I_\nu$ (Section 4.1, line 718)**
   - **Note**: Under $\mathbf{R} = I_\nu$ and $\mathbf{H} = I_\nu + Q_{11} Q_{12}$, the
     first-layer block $I_\nu - \alpha^{[1]} \mathbf{H}$ equals
     $(1 - \alpha^{[1]}) I_\nu - \alpha^{[1]} Q_{11}^{[1]} Q_{12}^{[1]}$ (matching $W_1^{[k]}$ and
     $W_2^{[k]}$ at line 732), whereas line 718 omits the $-\alpha^{[1]} I_\nu$ contribution and
     writes $I_\nu - \alpha^{[1]} Q_{11}^{[1]} Q_{12}^{[1]}$.
   - **Formal counterexample**: `Papers.arxiv_2401_05076.suhtnn_firstWeight_missing_R_counterexample` in
     [`UnfoldedHTNN.lean`](Papers/arxiv_2401_05076/UnfoldedHTNN.lean) verifies that for $Q_{11} = I_1$, $Q_{12} = I_1$,
     $H = I_1 + Q_{11} Q_{12} = 2 I_1 \succ 0$, and $\alpha = 1/4$, $I_1 - \alpha Q_{11} Q_{12} =
     3/4 \ne 1/2 = I_1 - \alpha H$.
   - **Resolution**: `Papers.arxiv_2401_05076.SuhtnnParams.toUhtnnParams` defines $Q_1 = I_\nu + Q_{11} Q_{12}$,
     recovering both the exact first-layer weight and the step-layer weights at line 732
     (`Papers.arxiv_2401_05076.suhtnnStepWeight_eq_uhtnnStepWeight`, `Papers.arxiv_2401_05076.suhtnn_mpc_exact_recovery`).

8. **Lipschitz robustness constant of `U-HTNN` in $x_0$ (Section 4.2, lines 744–750)**
   - **Note**: Section 4.2 states that both `HTNN` and `U-HTNN` satisfy
     $\|\mathbf{u}^{\mathrm{NN}}(x_0 + \epsilon, \hat{\Theta}) - \mathbf{u}^{\mathrm{NN}}(x_0,
     \hat{\Theta})\| \le \mathbf{L} \|\epsilon\|$ with $\mathbf{L} = \prod_{k=1}^\zeta \|W^{[k]}\|$.
     While $\prod_{k=1}^\zeta \|W^{[k]}\|$ is a valid Lipschitz constant for `HTNN` in $x_0$
     (`Papers.arxiv_2401_05076.HardTanhNetwork.norm_eval_sub_le`) and for `U-HTNN` in the initial iterate
     $\mathbf{u}_0$ (`Papers.arxiv_2401_05076.uhtnn_norm_eval_sub_u0_le`), $x_0$ enters `U-HTNN` at every
     layer via the biases $b^{[k]}(x_0) = [0; -\alpha^{[k]} Q_2^{[k]} x_0]$, so
     $\prod_{k=1}^\zeta \|W^{[k]}\|$ alone need not bound $x_0$-perturbations.
   - **Formal counterexample**: `Papers.arxiv_2401_05076.uhtnn_weight_prod_not_x0_lip_counterexample` in
     [`UnfoldedHTNN.lean`](Papers/arxiv_2401_05076/UnfoldedHTNN.lean) shows for $H = I_1 \succ 0$, $Q_2 = 10 I_1$,
     $\alpha = 1$, box $[-100, 100]$, $u_0 = 0$, $x_0 = 0$, and $\epsilon = 1$ that
     `uhtnnWeightLipProd = 1 < 10 = eucNorm (uhtnnEval P u₀ (x₀ + ε) - uhtnnEval P u₀ x₀)`.
   - **Resolution**: `Papers.arxiv_2401_05076.uhtnnStateLipConst` and `Papers.arxiv_2401_05076.uhtnn_norm_eval_sub_x0_le`
     establish the exact bias-aware Lipschitz bound $L_{k+1} = \|W^{[k+2]}\|_2 L_k + |\alpha_{k+1}|
     \|Q_2(k+1)\|_2$ for initial-state perturbations in `U-HTNN`.

## Source & Attribution

- **Title**: Exact representation and efficient approximations of linear model predictive control laws via HardTanh type deep neural networks
- **Authors**: Daniela Lupu and Ion Necoara
- **Source**: [`arXiv:2401.05076v1`](https://arxiv.org/abs/2401.05076) (`main_rev1.tex`; published in *Systems and Control Letters*, 2024)
- **Copyright**: Copyright © 2024 the authors (retained under the source license)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work and this adapted formalization are provided as-is without warranties of any kind (see Section 5 of the CC BY 4.0 legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion documentation (`README.md`) are an AI-generated formalization adapted from the source preprint, translating and formally verifying its mathematical definitions, statements, and proofs in Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers version `arXiv:2401.05076v1` (`main_rev1.tex`), compiled cleanly in **Lean 4 (`v4.36.0`, `module` system)** with zero `sorry`s and using **standard Lean axioms** only (`propext`, `Classical.choice`, `Quot.sound`).

- **Formalized scope**: All mathematical definitions, constructions, and theorems of **Sections 2–4**:
  1. Discrete-time linear MPC quadratic cost, exact state elimination and QP condensation, strong convexity ($\mathbf{H} \succ 0$), unique box-constrained optimizer, first-order PGD and APGD iterations, min-max representation of finite-horizon (A)PGD iterates, and explicit linear convergence rates (Section 2).
  2. Parametric `HardTanh` activation, lattice closure of min-max affine functions, Ovchinnikov's piecewise-affine to min-max representation on convex sets, feed-forward `HardTanhNetwork` serial composition and compact-domain parallel connection, and exact scalar and vector min-max network complexity bounds (Sections 2.1 and 3).
  3. Explicit box-constrained multi-parametric active-set partition (`3^\nu` polyhedral critical regions), global Lipschitz continuity, and end-to-end exact `HardTanhNetwork` representation of the linear MPC optimal control law and receding-horizon feedback map (Sections 2.1 and 3).
  4. Unfolded architectures (`U-HTNN`, `S-U-HTNN`, `SS-U-HTNN`), exact recovery of PGD and APGD trajectories and linear convergence certificates, block-triangular sparsity invariants, and Euclidean Lipschitz robustness certificates for `HTNN` and `U-HTNN` (Section 4).
  5. A concrete discretized single oscillating mass-spring-damper witness ($n_x = 2$, $n_u = 1$, $N = 2$; `Papers.arxiv_2401_05076.exists_oscillating_mass_mpc_witness`) instantiating both exact non-affine `HTNN` representation and accelerated `U-HTNN` convergence on the same system (Section 5).
- **Outside formal scope**: Section 5's empirical neural-network training with ADAM, MATLAB R2020 / Multi-Parametric Toolbox (MPT 3.0) partition counts for the 2-mass and 3-mass simulations, and runtime benchmark experiments (Table 1 and Figures 1–2) are numerical evaluations rather than mathematical theorems and are not formalized.
- **Discrepancies**: Statement, convention, and proof-step discrepancies found during formalization are documented with Lean counterexamples and amended theorems in `## Formalization Notes`.

## Module Map

| Source section (`main_rev1.tex`) | Lean module | Main contents |
|:--- |:--- |:--- |
| Sec. 2.1 (Lemma 1), Sec. 2.2 (closure), Sec. 3 (Eq. (12), Lemma 3 step) | [`MinMaxLattice.lean`](Papers/arxiv_2401_05076/MinMaxLattice.lean) | `hardTanh`, `vecHardTanh`, `minMaxEval`, `IsMinMaxAffineOn`, Ovchinnikov PWA-to-min-max representation, lattice closure, multiplication and disjoint-interval counterexamples |
| Sec. 3 (Eq. (11), Lemma 2, Lemma 4, Lemma 5) | [`HTNN.lean`](Papers/arxiv_2401_05076/HTNN.lean) | `HardTanhLayer`, `HardTanhNetwork`, depth/width/neuron counts, min-max affine closure, serial composition, depth padding, compact parallel connection, Lemma 5 counterexamples |
| Sec. 2 (Eq. (1)–(4)), Sec. 2.2 (Eq. (7)–(10)) | [`MPCQP.lean`](Papers/arxiv_2401_05076/MPCQP.lean) | Linear MPC rollout, condensed QP matrices ($\mathbf{A}, \mathbf{A}_N, \mathbf{Q}, \mathbf{R}, \mathbf{H}, \mathbf{q}$), $\mathbf{H} \succ 0$, `boxProj`, `pgdIter`, `apgdIter`, PGD/APGD linear and box-diameter rates |
| Sec. 3 (Eq. (13)–(17), Lemma 3, Theorems 1–2) | [`ExactRepresentation.lean`](Papers/arxiv_2401_05076/ExactRepresentation.lean) | `htnnMaxNeurons` recurrence $r(p)$ and linear bound, max-affine/min-real constructions, scalar & vector exact representation bounds, $l=1$ width counterexample, 2D witness |
| Sec. 4 (Eq. (20)–(21), Theorem 3, Sec. 4.1, Sec. 4.2) | [`UnfoldedHTNN.lean`](Papers/arxiv_2401_05076/UnfoldedHTNN.lean) | `UhtnnParams`, `uhtnnForward`, `uhtnnEval`, exact PGD/APGD recovery and MPC rates, `SuhtnnParams`, `SsuhtnnParams`, block-triangular invariants, Lipschitz bounds & counterexamples |
| Sec. 2.1 (Eq. (5)–(6)), Sec. 3 (Eq. (19)), Sec. 5 (oscillating mass) | [`ExplicitMPC.lean`](Papers/arxiv_2401_05076/ExplicitMPC.lean) | `mpcOptControl`, box VI & KKT equivalence, Lipschitz regularity, `3^\nu` polyhedral critical regions, `linearMPCOptControl`, exact `HTNN` for MPC, oscillating-mass witness |
| Umbrella re-export | [`../arxiv-2401.05076.lean`](Papers/arxiv_2401_05076/) | Re-exports all six modules |

## Upstream Infrastructure Reused

Built on `Mathlib`, `TauCeti` (proximal gradient contraction and strongly convex APG Lyapunov infrastructure), and `PaperLib`:
- `PaperLib.Optimization.PiecewiseLinear.MaxMinLattice` (`Optimization.exists_min_max_affine_of_continuousOn_convex`)
- `PaperLib.Optimization.NonlinearProgramming.QuadraticProgram` (`Optimization.existsUnique_isQPPrimalOpt_of_posDef`, `Optimization.isClosed_qpFeasibleSet`, `Optimization.convex_qpFeasibleSet`)
- `PaperLib.Analysis.Optimization.StronglyConvexAPG` (`TauCeti.scApgMomentum`, `TauCeti.scApgLyapunov`, `TauCeti.IsScApgSurrogate`)

## Verification

Run from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system PaperLib Papers
lake exe axioms --module 'Papers.arxiv_2401_05076'
```
