# Scalable Distributed Optimization of Multi-Dimensional Functions Despite Byzantine Adversaries (`arXiv:2403.06502v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

While formalizing Kananart Kuwaranancharoen, Lei Xin, and Shreyas Sundaram, *Scalable Distributed Optimization of Multi-Dimensional Functions Despite Byzantine Adversaries* (`arXiv:2403.06502v2`), three compiled mathematical statements were found to require minor side conditions or scoping clarifications under the paper's standing assumptions. Each discrepancy is accompanied below by a compiling genuine-carrier counterexample and a sharp verified repair.

### 1. Strict Inequality in Auxiliary Point Convergence (`prop: aux convergence`, `contents/sec-result.tex:59-67`)

- **Compiled statement**: Proposition 4.6 (`prop: aux convergence`) states that under `(2F + 1)`-robustness and Assumptions 4.4–4.5 (written `"Assumption 4"` in the source), there exists $\boldsymbol{y}[\infty] \in \mathbb{R}^d$ in the hyper-rectangle $[m^{(\ell)}[k], M^{(\ell)}[k]]$ such that for all regular agents $v_i \in \mathcal{R}$ and $k \in \mathbb{N}$,
  $$\| \boldsymbol{y}_i[k] - \boldsymbol{y}[\infty] \| < \beta e^{-\alpha k},$$
  where $\beta := \frac{1}{\gamma} \| \boldsymbol{D}[0] \|$.
- **Note**: When all regular agents have identical initial auxiliary points (so $M^{(\ell)}[0] = m^{(\ell)}[0]$ for every coordinate $\ell$, giving $\boldsymbol{D}[0] = \boldsymbol{0}$ and $\beta = 0$), every regular iterate satisfies $\boldsymbol{y}_i[k] = \boldsymbol{y}[\infty]$, reducing the claimed inequality to $0 < 0$. (In `contents/sec-supp_proof_aux.tex:85`, the strict inequality $D^{(\ell)}[k] < \gamma^{k/(|\mathcal{R}| - 1) - 1} D^{(\ell)}[0]$ likewise requires $D^{(\ell)}[0] > 0$.)
- **Counterexample (`Papers/arxiv_2403_06502/AuxAndConsensus.lean`)**: `aux_convergence_strict_ineq_counterexample` constructs a 5-agent loopless complete digraph ($F = 1$, $A = \emptyset$, $\omega = 1/5$, $d = 1$) with constant initial auxiliary values $\boldsymbol{y}_i[k] = \boldsymbol{0}$ satisfying all standing hypotheses of Proposition 4.6, and proves that strict inequality fails at $k = 0$.
- **Amended statement (`Papers/arxiv_2403_06502/AuxAndConsensus.lean`)**: `aux_convergence` and `auxLimit_spec` prove the unconditional non-strict bound $\le$ for all auxiliary trajectories and prove the strict bound $<$ under the exact hypothesis `auxDiamVec A y 0 ≠ 0` ($\boldsymbol{D}[0] \neq \boldsymbol{0}$).

### 2. Dimension Hypothesis in Ball Cone Angle Extremum (`lem: max_angle`, `contents/sec-supp_lemma.tex:5-22`)

- **Compiled statement**: Lemma A.1 (`lem: max_angle`) states for arbitrary dimension $d$, $\hat{\boldsymbol{x}} \in \mathbb{R}^d$, $R \ge 0$, and $\boldsymbol{x} \notin \mathcal{B}(\hat{\boldsymbol{x}}, R)$ that
  $$\max_{\boldsymbol{y} \in \mathcal{B}(\hat{\boldsymbol{x}}, R)} \angle(\boldsymbol{x} - \boldsymbol{y}, \boldsymbol{x} - \hat{\boldsymbol{x}}) = \arcsin\!\left(\frac{R}{\| \boldsymbol{x} - \hat{\boldsymbol{x}} \|}\right).$$
- **Note**: In dimension $d = 1$ with $R > 0$, every $\boldsymbol{y} \in \mathcal{B}(\hat{\boldsymbol{x}}, R)$ yields a positive scalar multiple $\boldsymbol{x} - \boldsymbol{y} = c(\boldsymbol{x} - \hat{\boldsymbol{x}})$ ($c > 0$), so $\angle(\boldsymbol{x} - \boldsymbol{y}, \boldsymbol{x} - \hat{\boldsymbol{x}}) = 0$ identically, whereas $\arcsin(R / \| \boldsymbol{x} - \hat{\boldsymbol{x}} \|) > 0$. The proof in `contents/sec-supp_lemma.tex:15` constructs a 2-D plane through $\hat{\boldsymbol{x}}$ and $\boldsymbol{x}$, which implicitly requires $d \ge 2$ when $R > 0$.
- **Counterexample (`Papers/arxiv_2403_06502/ConvexGeometry.lean`)**: `max_angle_dim_one_counterexample` takes $d = 1$, $\hat{\boldsymbol{x}} = 0$, $R = 1$, and $\boldsymbol{x} = 2$, proving $\boldsymbol{x} \notin \mathcal{B}(0, 1)$, $\sup_{\boldsymbol{y} \in \mathcal{B}(0, 1)} \angle(\boldsymbol{x} - \boldsymbol{y}, \boldsymbol{x}) = 0$, and $0 \neq \arcsin(1/2) = \pi/6$.
- **Amended statements (`Papers/arxiv_2403_06502/ConvexGeometry.lean`)**: `angle_sub_le_arcsin_of_notMem_closedBall` establishes the upper bound $\le$ in every dimension $d \in \mathbb{N}$ (which is all that downstream proofs in the paper use), while `isGreatest_angle_sub_closedBall` and `sSup_angle_sub_closedBall_eq_arcsin` prove attainment and equality under `2 ≤ d`.

### 3. Center Point in Shifted Quadratic Angle Bound (Section 5.4, `contents/sec-discussion.tex:27`)

- **Compiled statement**: In Section 5.4 (`subsec: convergence ball`), after establishing $\sec(\sup_{\boldsymbol{x} \neq \boldsymbol{0}} \angle(\boldsymbol{g}(\boldsymbol{x}), \boldsymbol{x})) \le (\|\boldsymbol{A}\| \cdot \|\boldsymbol{A}^{-1}\|)^2$ for $f(\boldsymbol{x}) = \frac{1}{2} \|\boldsymbol{A}\boldsymbol{x}\|^2$, the text writes that *"this inequality, with the replacement of $\sup_{\boldsymbol{x} \neq \boldsymbol{0}} \angle(\boldsymbol{g}(\boldsymbol{x}), \boldsymbol{x})$ by $\sup_{\boldsymbol{x} \neq \boldsymbol{x}_*} \angle(\boldsymbol{g}(\boldsymbol{x}), \boldsymbol{x} - \boldsymbol{x}_*)$, holds for the more general case of $f(\boldsymbol{x}) = \frac{1}{2}\|\boldsymbol{A}(\boldsymbol{x} - \boldsymbol{x}_*) + \boldsymbol{b}\|^2$ with $\boldsymbol{x}_* \in \mathbb{R}^d$ and $\boldsymbol{b} \in \mathbb{R}^d$."* (Note also that while the preceding sentence calls $\boldsymbol{A}$ positive definite, its gradient formula $\boldsymbol{A}^T \boldsymbol{A} \boldsymbol{x}$ and condition-number proof only use invertibility of $\boldsymbol{A}$.)
- **Note**: For $\boldsymbol{b} \neq \boldsymbol{0}$ and invertible $\boldsymbol{A}$, the true minimizer of $f(\boldsymbol{x}) = \frac{1}{2}\|\boldsymbol{A}(\boldsymbol{x} - \boldsymbol{x}_*) + \boldsymbol{b}\|^2$ is $\boldsymbol{x}_{\min} = \boldsymbol{x}_* - \boldsymbol{A}^{-1}\boldsymbol{b} \neq \boldsymbol{x}_*$. Measuring the angle relative to $\boldsymbol{x}_*$ instead of $\boldsymbol{x}_{\min}$ allows $\boldsymbol{g}(\boldsymbol{x}) = \boldsymbol{A}^T \boldsymbol{A}(\boldsymbol{x} - \boldsymbol{x}_{\min})$ and $\boldsymbol{x} - \boldsymbol{x}_*$ to point in opposite directions along the open segment between $\boldsymbol{x}_{\min}$ and $\boldsymbol{x}_*$, giving angle $\pi > \pi/2$ and negative cosine/secant.
- **Counterexample (`Papers/arxiv_2403_06502/TrueSolution.lean`)**: `shifted_quadratic_angle_counterexample` exhibits $d = 2$, $\boldsymbol{A} = I$, $\boldsymbol{x}_* = \boldsymbol{0}$, $\boldsymbol{b} = \boldsymbol{e}_0$, and $\boldsymbol{x} = -\frac{1}{2}\boldsymbol{e}_0 \neq \boldsymbol{x}_*$, showing $\nabla f(\boldsymbol{x}) = \frac{1}{2}\boldsymbol{e}_0$ and $\angle(\nabla f(\boldsymbol{x}), \boldsymbol{x} - \boldsymbol{x}_*) = \pi > \pi/2$.
- **Amended statements (`Papers/arxiv_2403_06502/TrueSolution.lean`)**: `quadratic_sec_sup_angle_le_condSq` proves the unshifted bound for any invertible linear map $\boldsymbol{A}$ (`ContinuousLinearEquiv`), and `shifted_quadratic_sec_sup_angle_le_condSq` proves both $\sup_{\boldsymbol{x} \neq \boldsymbol{x}_{\min}} \angle(\nabla f(\boldsymbol{x}), \boldsymbol{x} - \boldsymbol{x}_{\min}) < \pi/2$ and $\sec(\sup_{\boldsymbol{x} \neq \boldsymbol{x}_{\min}} \angle(\nabla f(\boldsymbol{x}), \boldsymbol{x} - \boldsymbol{x}_{\min})) \le (\|\boldsymbol{A}\| \cdot \|\boldsymbol{A}^{-1}\|)^2$ when centered at the true minimizer $\boldsymbol{x}_{\min} = \boldsymbol{x}_* - \boldsymbol{A}^{-1}\boldsymbol{b}$.

## Source & Attribution

- **Title**: *Scalable Distributed Optimization of Multi-Dimensional Functions Despite Byzantine Adversaries*
- **Author(s)**: Kananart Kuwaranancharoen, Lei Xin, Shreyas Sundaram
- **Copyright**: Copyright © 2024 Kananart Kuwaranancharoen, Lei Xin, Shreyas Sundaram (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.06502 (`arXiv:2403.06502v2`); DOI: https://doi.org/10.1109/TSIPN.2024.3379844; IEEE Transactions on Signal and Information Processing over Networks, vol. 10, pp. 360-375, 2024
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This directory formalizes Kananart Kuwaranancharoen, Lei Xin, and Shreyas Sundaram, *Scalable Distributed Optimization of Multi-Dimensional Functions Despite Byzantine Adversaries* (`arXiv:2403.06502v2`), inside `namespace Papers.arxiv_2403_06502` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero `sorry`s, and zero external megatheorems.

All mathematical definitions, algorithms, assumptions, lemmas, propositions, theorems, the worked eight-agent planar example (Section 3.2), the analytic convergence-ball condition-number and univariate calculations (Section 5.4), and genuine-carrier counterexamples and repairs for three source statement discrepancies (`## Formalization Notes`) are verified in Lean 4. (Section 6 reports empirical numerical simulations on synthetic quadratics and the UCI banknote authentication dataset rather than mathematical theorems.)

## Canonical Shared Carriers

The formalization reuses standard shared types across `Mathlib`, `TauCeti`, and `PaperLib`:
- Ambient space $\mathbb{R}^d$: `EuclideanSpace ℝ (Fin d)` (`Mathlib.Analysis.InnerProductSpace.PiL2`)
- Closed Euclidean balls: `Metric.closedBall x₀ r`
- Unoriented vector angles: `InnerProductGeometry.angle` (`Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic` & `.TriangleInequality`)
- Convex subdifferential: `TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d))) (fun z ↦ (f z : EReal)) x` (`TauCeti.Analysis.Convex.Subdifferential`, `TauCeti.Analysis.Convex.SubgradientImage`, `PaperLib.Analysis.Convex.FenchelRockafellar`)
- Directed communication networks: `Digraph V`, `Digraph.completeDigraph`, `Digraph.loopless`, `Digraph.inNeighborSet`, and `Digraph.inDegree` (`PaperLib.Combinatorics.Digraph.Basic`)

## Module Map

| Module | Mathematical Contents |
|:--- |:--- |
| `Papers/arxiv_2403_06502.lean` | Top-level umbrella re-exporting all nine modules |
| `Papers/arxiv_2403_06502/Defs.lean` | Graph rootedness/reachability/robustness (`IsRooted`, `IsRReachable`, `IsRRobust`), `F`-local adversaries (`IsFLocal`), distributed objectives, trimming predicates (`IsUpperTrim`, `IsLowerTrim`), standing assumptions (`HasConvexBoundedArgmin`, `HasBoundedSubgradients`, `IsHarmonicStepSize`), and auxiliary quantities (`auxMax`, `auxMin`, `auxDiamVec`, `auxContraction`, `auxRate`, `auxPrefactor`) |
| `Papers/arxiv_2403_06502/Algorithms.lean` | Broadcast/Byzantine message reception (`receivedVec`), distance and coordinate-wise min-max filters (`IsDistFilteredSet`, `IsVecMinMaxFilteredSet`, `IsScalarMinMaxFilteredSet`), supported convex weights (`IsSupportedWeight`), approximate initialization (`IsApproxMinInit`), auxiliary dynamics (`IsAuxTrajectory`), Simultaneous Distance-MinMax Filtering Dynamics (`IsDMMTrajectory`, Algorithm 1), and Simultaneous Distance Filtering Dynamics (`IsDFTrajectory`, Algorithm 2) |
| `Papers/arxiv_2403_06502/GraphRobustness.lean` | Loopless robustness invariance, regular-agent count lower bounds (`ncard_compl_ge_of_isRRobust_isFLocal`), rootedness after `((2d + 1)F)` incoming-edge removals (`isRooted_of_remove_inEdges`, Lemma 4.7), complete-graph adversary tolerance thresholds (Section 5.5), and intermediate-state distance bounds (`norm_z_sub_y_le_of_isDMMStep`, Lemma 4.9; `norm_z_sub_yInf_le_of_isDMMStep`, Proposition 4.17) |
| `Papers/arxiv_2403_06502/AuxAndConsensus.lean` | Exponential convergence of auxiliary states (`auxLimit`, `auxLimit_spec`, `aux_convergence`, Proposition 4.6), `𝐃[0] = 0` strict-inequality counterexample (`aux_convergence_strict_ineq_counterexample`), and state consensus under Algorithm 1 (`dmm_consensus`, Theorem 4.8) |
| `Papers/arxiv_2403_06502/ConvexGeometry.lean` | Euclidean ball cone angle bound and `d ≥ 2` attainment (`angle_sub_le_arcsin_of_notMem_closedBall`, `isGreatest_angle_sub_closedBall`, Lemma A.1), `d = 1` counterexample (`max_angle_dim_one_counterexample`), convex coercivity and sublevel boundedness (`isBounded_sublevelSet`), and subgradient angle bounds (`subgrad_angle_le_arccos`, `exists_subgrad_angle_bound`, Proposition 4.10) |
| `Papers/arxiv_2403_06502/TrueSolution.lean` | Convergence radius `convRadius` / `canonicalConvRadius`, finite-sum Moreau–Rockafellar subdifferential rule (`exists_subgrad_sum_zero_of_isMinOn_regularObjective`), true-solution containment (`true_solution_mem_closedBall`, `true_solution_mem_canonical_closedBall`, Theorem 4.12), quadratic condition-number sensitivity (`quadratic_sec_sup_angle_le_condSq`, `shifted_quadratic_sec_sup_angle_le_condSq`), nonzero-shift counterexample (`shifted_quadratic_angle_counterexample`), and univariate (`d = 1`) region identities (`sInf_canonicalConvRadius_eq_dim_one`, `dim_one_region_midpoint`, `dim_one_region_endpoints`) |
| `Papers/arxiv_2403_06502/Examples.lean` | Constructive filter/weight/trajectory existence (`exists_isDMMTrajectory`, `exists_isDFTrajectory`), Section 3.2 eight-agent planar worked step (`demo_v1_complete_step`), and a joint eleven-agent planar witness (`joint_2d_resilient_witness`, `exists_joint_2d_resilient_instance`) simultaneously satisfying all standing and dynamic hypotheses |
| `Papers/arxiv_2403_06502/GradientStep.lean` | One-step gradient bounds (`grad_update_case_one`, Lemma 4.13; `grad_update_decrease_sq`, Lemma 4.14; `grad_update_case_two`, Lemma 4.15), algebraic concavity of `p ↦ √(p^2 - R^2)` (`sqrtConcave`), and outside-ball descent lower bounds (`deltaAux_lower_bound`, Lemma 4.16) |
| `Papers/arxiv_2403_06502/Convergence.lean` | Envelope sequence `phiBound`, sequence impossibility (`not_exists_sq_update_seq`, Lemma 4.19), trajectory envelope bounds (`two_bounds_of_isDMMTrajectory`, Lemma 4.18), finite-time ball convergence (`finite_time_of_isDMMTrajectory`, `finite_time_of_isDFTrajectory`, Proposition 4.20), main convergence theorems (`dmm_convergence`, `df_convergence`, Theorem 4.11), and exact-init hyper-rectangle containment (`yInf_mem_hyperrect_of_exact_init`) |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2403_06502'
lake exe axioms --module 'Papers.arxiv_2403_06502'
```
