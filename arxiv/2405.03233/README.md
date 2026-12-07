# ADMM for Nonconvex Optimization under Minimal Continuity Assumption

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory of **IPDS-ADMM** (Increasing Penalization and
Decreasing Smoothing Alternating Direction Method of Multipliers) from Ganzhao Yuan, *"ADMM for
Nonconvex Optimization under Minimal Continuity Assumption"*, `arXiv:2405.03233` (2025-03-31
source snapshot).

## Formalization Notes

The items below record mathematical statement discrepancies encountered while formalizing the
compiled source `arxiv.tex` of Ganzhao Yuan, *"ADMM for Nonconvex
Optimization under Minimal Continuity Assumption"*, `arXiv:2405.03233` (2025-03-31 source
snapshot). For each item, [`Counterexamples.lean`](Papers/arxiv_2405_03233/Counterexamples.lean) provides a machine-checked
counterexample on a non-degenerate `Problem` and `IpdsAdmmRun` trajectory satisfying all seven
standing assumptions of the paper and all local assumptions of the cited statement, and the
corresponding module proves the amended theorem under standard Lean axioms.

---

### 1. Missing Square on `C_h` in the Base Augmented-Lagrangian Potential `Θ_L^t`

- **Source location (`arXiv:2405.03233`, 2025-03-31 source snapshot)**: Section 4, Lemma 4.1
  (`arxiv.tex` line 838) and Appendix D.1 (`arxiv.tex` line 2118; also echoed in Appendix D.11 line 2672).
- **Note**: In Lemma 4.1, the base potential is written as
  `Θ_L^t = L(x^t, z^t; β^t, μ^t) + (1 / 2) C_h μ^t` without squaring the Lipschitz constant `C_h`
  of `h_n`, whereas Lemma 3.4 (`arxiv.tex` line 593) and step `(a)` of the
  proof (`arxiv.tex` lines 2060–2064) bound the Moreau-envelope decrease as
  `h_n(x_n^{t+1}; μ^{t+1}) - h_n(x_n^{t+1}; μ^t) ≤ (1 / 2) C_h^2 (μ^t - μ^{t+1})`. Whenever
  `C_h > 1` and `(x^t, z^t)` is a stationary fixed point of IPDS-ADMM at which the Moreau
  subgradient saturates `‖∂ h_n‖ = C_h` (`h_n(u; μ^t) = h_n(u) - (1 / 2) C_h^2 μ^t`), the
  unadjusted expression `stepEnergy + Θ_L^{t+1,unrep} - Θ_L^{t,unrep}` equals
  `(1 / 2) (C_h^2 - C_h) (μ^t - μ^{t+1}) > 0`, while the right-hand side of Lemma 4.1 vanishes
  because `z^{t+1} = z^t`.
- **Lean counterexample**:
  `Papers.arxiv_2405_03233.errata1_unrepaired_sufficient_decrease_false`
  (`Papers/arxiv_2405_03233/Counterexamples.lean`), constructed on a two-block `Problem` with
  `ConditionBI P`, `ConditionSU P`, `∀ i, P.A i ≠ 0`, and `C_h = 4` along a stationary
  `IpdsAdmmRun P (choiceSU P)` trajectory.
- **Formalized statement**: `IpdsAdmmRun.thetaLag` defines
  `Θ_L^t = L(x^t, z^t; β^t, μ^t) + (1 / 2) C_h^2 μ^t`, and
  `Papers.arxiv_2405_03233.IpdsAdmmRun.sufficient_decrease` (`Papers/arxiv_2405_03233/Descent.lean`)
  proves the five-part sufficient decrease inequality for all `t ≥ 1`.

---

### 2. Spectral Norm of `Q^t = θ_2 L_n^t I - β^t A_n^T A_n` and Bijective Step-Size Range on `κ ∈ (1, 2)`

- **Source location (`arXiv:2405.03233`, 2025-03-31 source snapshot)**: Section 3.4, Eq. (5)
  (`arxiv.tex` line 760); Section 4, Lemma 4.3(b,c) (`arxiv.tex` lines 930–932) and Appendix D.3
  (`arxiv.tex` lines 2210–2215); Section 4.1, Lemma 4.5 (`arxiv.tex` lines 963–972) and
  Appendix D.5 (`arxiv.tex` lines 2292–2303); and Appendix D.13, Lemma D.1(b)
  (`arxiv.tex` line 2749).
- **Note**: For a symmetric matrix `Q^t = θ_2 L_n^t I - β^t A_n^T A_n` whose spectrum lies
  in `[θ_2 L_n^t - β^t λ_up, θ_2 L_n^t - β^t λ_down']`, the operator norm `‖Q^t‖` equals the
  maximum of the magnitudes of both spectral endpoints rather than the upper endpoint
  `β^t λ_up q` (`q = θ_2 (1 + δ) - λ_down' / λ_up`) alone. In Appendix D.3 (`arxiv.tex` line 2212),
  the lower spectral bound uses `θ_2 ≥ 1`, which holds under Eq. (6)
  (`θ_2 = 3 / 2`) and on conformal bijective blocks (`κ = 1` with small `δ`), whereas Eq. (5)
  allows `κ ∈ (1, 2)` with `θ_2 < 1` and even `q < 0` (for instance, at
  `κ = 3 / 2`, `ξ = 1`, `δ = 1 / 12`, `σ = 1`, one has `q < 0 < ‖Q^t‖`), making the inequality
  `‖Q^t‖ ≤ β^t λ_up q` false and flipping the sign of `1 - θ_2 - q` in Lemma 4.5.
- **Lean counterexample**:
  `Papers.arxiv_2405_03233.errata2_unrepaired_hOp_bound_false`
  (`Papers/arxiv_2405_03233/Counterexamples.lean`), constructed on a two-block `Problem` on
  `ℝ^2 × ℝ^2` satisfying `ConditionBI P` with `P.condNum = 3 / 2 ∈ [1, 2)` and admissible
  `params = choiceBI P 1 (1 / 12) 1`, where `qPaper P params < 0 < ‖run.hOp t‖` for all `t : ℕ`.
- **Formalized statement**: `Descent.lean` defines `qSharp P params = max (qPaper P params) (1 - params.θ₂)`
  (which agrees with `qPaper P params` whenever `1 - params.θ₂ ≤ qPaper P params`, and satisfies
  `qSharp ≤ qSU` whenever `params.θ₂ ≥ 1`), proving `IpdsAdmmRun.norm_hOp_le` and
  `IpdsAdmmRun.norm_uLastSucc_le` (and `critC4` in Lemma D.1(b)) with `qSharp`. In `Lyapunov.lean`,
  `Convergence.lean`, and `Complexity.lean`, the general `ConditionBI` theorems include the explicit
  condition `1 - θ_2 ≤ qPaper`, while `choiceBI_eps_pos_of_condNum_eq_one`,
  `ergodic_critResidual_le_BI_conformal`, and `iteration_complexity_BI_conformal` discharge it
  unconditionally on conformal bijective blocks (`P.condNum = 1`, covering Sparse PCA and Robust
  Sparse Regression).

---

### 3. Absolute Value on `1 - 1 / σ` in Dual-Step Stationarity Constants `c_3` and `c_6`

- **Source location (`arXiv:2405.03233`, 2025-03-31 source snapshot)**: Appendix D.13, Lemma D.1(b,c)
  (`arxiv.tex` lines 2744–2750 and proof lines 2796, 2826).
- **Note**: Lemma D.1 defines the dual-step stationarity constants as
  `c_3 = (1 - 1 / σ) A_up` and `c_6 = (1 - 1 / σ) A_up (n - 1)` without absolute values when
  bounding `‖(1 - 1 / σ) A_i^T (z^{t+1} - z^t)‖` via the triangle inequality. Under Condition
  `SU` (Eq. (6), `arxiv.tex` line 761), the relaxation parameter satisfies
  `σ = 0.01 / κ ∈ (0, 1)`, so `1 - 1 / σ ≤ -99 < 0`. When `x^{t+1} = x^t`, `L_n = 0`, `C_h = 0`,
  and `z^{t+1} ≠ z^t`, the right-hand sides of Lemma D.1(b,c) become strictly negative while the
  left-hand sides (norms of subgradients / distances to stationarity sets) are strictly positive.
- **Lean counterexample**:
  `Papers.arxiv_2405_03233.errata3_unrepaired_crit_c3_false`
  (`Papers/arxiv_2405_03233/Counterexamples.lean`), constructed on a two-block `Problem` satisfying
  both `ConditionSU P` and `ConditionBI P` under `choiceSU P`, where at `t = 0` all stationarity
  sets are nonempty and positive-norm while the unsigned `(1 - 1 / σ)` bounds are strictly negative.
- **Formalized statement**: `Complexity.lean` defines `critC3 = |1 - 1 / params.σ| * P.aUp` and
  `critC6 = |1 - 1 / params.σ| * P.aUp * ((P.n - 1 : ℕ) : ℝ)`, proving
  `IpdsAdmmRun.infDist_stationaritySet_last_le`, `IpdsAdmmRun.sum_infDist_stationaritySet_init_le`,
  and `IpdsAdmmRun.critResidual_approxPoint_succ_le` for the entire parameter range `σ ∈ (0, 2)`.

---

### 4. Nonzero Initial-Block Matrices `A_i ≠ 0` Required for `A_down > 0` in Theorem 4.12

- **Source location (`arXiv:2405.03233`, 2025-03-31 source snapshot)**: Section 1, Assumption 1.3
  (`arxiv.tex` lines 440–451 and Remark (iii) line 475); and Section 4.3, Theorem
  4.12 (`arxiv.tex` lines 1073–1097) and Appendix D.12 (`arxiv.tex` lines 2696–2726).
- **Note**: Assumption 1.3 constrains only the last block matrix `A_n` and explicitly leaves
  `A_1, ..., A_{n-1}` unrestricted (`arxiv.tex` line 475), while Notation (`arxiv.tex` line 1465)
  defines `A_down = min_{i ∈ [n]} ‖A_i‖`. In the proof of Theorem 4.12 (`arxiv.tex` lines
  2706–2714), the step-energy lower bound uses `L_i^t = L_i + β^t ‖A_i‖^2 ≥ β^t A_down^2` and
  divides by `K' = min(min(ε_1, ε_2) A_down^2, ε_3)`, implicitly assuming `A_down > 0` (i.e.,
  `A_i ≠ 0` for every `i ∈ [n]`). When `A_1 = 0`, `f_1 = 0`, and `h_1` is the indicator of the
  two-point compact nonconvex set `{0, e_1} ⊂ ℝ^1`, `L_1^t = 0` for all `t`, so alternating
  `x_1^t ∈ {0, e_1}` is a valid `IpdsAdmmRun` trajectory along which
  `‖β^t (x^{t+1} - x^t)‖^2 = (β^t)^2`; consequently `∑_{t=1}^T ‖β^t (x^{t+1} - x^t)‖^2` grows at
  least as `(β^T)^2 ≫ β^T` and `min_{1 ≤ t ≤ T} ‖β^t (x^{t+1} - x^t)‖^2 ≥ (β^0)^2 ≫ β^T / T`, so
  no finite constant `K` satisfies either conclusion of Theorem 4.12.
- **Lean counterexample**:
  `Papers.arxiv_2405_03233.errata4_zero_block_aDown_continuing_analysis`
  (`Papers/arxiv_2405_03233/Counterexamples.lean`), constructed on a two-block `Problem` satisfying
  all seven standing assumptions together with `ConditionBI P`, `ConditionSU P`, and
  `LyapunovPotential` under `choiceSU P`, giving a counterexample to both conclusions of Theorem 4.12 for every
  `K : ℝ` when `A_0 = 0`.
- **Formalized statement**: `Problem.aDown_pos_of_forall_ne_zero` (`Problem.lean`) proves
  `0 < P.aDown` under `hA : ∀ i : Fin P.n, P.A i ≠ 0`, and `continuing_analysis_SU`,
  `continuing_analysis_SUPow`, `continuing_analysis_BI`, and `continuing_analysis_BIPow`
  (`Complexity.lean`) state `hA : ∀ i : Fin P.n, P.A i ≠ 0` explicitly. By contrast, Theorem 4.15
  (`ergodic_critResidual_le_SU`, `ergodic_critResidual_le_BI`, `iteration_complexity_SU`,
  `iteration_complexity_BI`, and `iteration_complexity_BI_conformal`) holds **without** `hA` by
  bounding `critResidual` directly from the blockwise step energy `stepEnergy` rather than routing
  through `A_down`.

---

### 5. Missing `√(n - 1)` and `√n` Cauchy–Schwarz Factors in Primal-Step Constant `c_7` of Lemma D.1(c)

- **Source location (`arXiv:2405.03233`, 2025-03-31 source snapshot)**: Appendix D.13, Lemma D.1(c)
  (`arxiv.tex` lines 2746, 2750, and proof lines 2805–2826).
- **Note**: Lemma D.1(c) states the primal-step constant as
  `c_7 = L_bar √(n - 1) / β^0 + θ_1 (L_bar / β^0 + A_up^2) + A_up^2 (n - 1)`. In lines 2805–2810 of
  `arxiv.tex`, the sum of block norms `∑_{i=1}^{n-1} ‖u_i^{t+1}‖` is bounded using
  `∑_{i=1}^{n-1} ‖x_i^{t+1} - x_i^t‖ ≤ ‖x^{t+1} - x^t‖` and `∑_{j=1}^n ‖x_j^{t+1} - x_j^t‖ ≤ ‖x^{t+1} - x^t‖`
  without the Euclidean `ℓ_1`–`ℓ_2` Cauchy–Schwarz factors `√(n - 1)` and `√n`. When `n = 7`,
  `m = 1`, `d_i = 1`, `A_i = 1`, `b = 0`, `f_i = 0`, `x^0 = (1, ..., 1)`, and `x^1 = 0` with
  `z^1 = z^0` (so the `c_6` dual-step term is identically zero), the sum of initial-block
  stationarity distances equals `20.94 β^0`, strictly exceeding `(7.01 √7) β^0 ≈ 18.55 β^0`.
- **Lean counterexample**:
  `Papers.arxiv_2405_03233.errata5_unrepaired_crit_c7_false`
  (`Papers/arxiv_2405_03233/Counterexamples.lean`), constructed on a seven-block `Problem`
  satisfying all seven standing assumptions together with `ConditionBI P`, `ConditionSU P`, and
  `∀ i, P.A i ≠ 0` along an `IpdsAdmmRun P (choiceSU P)` trajectory with `z^1 = z^0`.
- **Formalized statement**: `Complexity.lean` defines
  `critC7 = L_bar √(n - 1) / β^0 + θ_1 √(n - 1) (L_bar / β^0 + A_up^2) + A_up^2 (n - 1) √n` and
  proves `IpdsAdmmRun.sum_infDist_stationaritySet_init_le` for all `n ≥ 1` and `t : ℕ`.

## Source & Attribution

- **Title**: *ADMM for Nonconvex Optimization under Minimal Continuity Assumption*
- **Author(s)**: Ganzhao Yuan
- **Copyright**: Copyright © 2025 Ganzhao Yuan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.03233 (`arXiv:2405.03233v4`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical scope**: Sections 1–4 and Appendices A–D of `arXiv:2405.03233`
  (2025-03-31 source snapshot), covering all 7 problem assumptions, Moreau-Yosida smoothing and
  sublinear penalization schedules, Algorithm 1 (`IPDS-ADMM`) and unconditional trajectory
  existence, Lyapunov sufficient decrease under both spectral conditions (`ConditionBI` and
  `ConditionSU`), primal and scaled-dual boundedness, global step-residual convergence rates,
  general-`p ∈ (0, 1)` ergodic criticality rates (`O(T^{(p - 1) / 2}) + O(T^{-p})`), `O(T^{-1/3})`
  ergodic convergence and `O(1 / ε^3)` iteration complexity to `ε`-critical points at `p = 1 / 3`,
  and three concrete nonconvex nonsmooth machine-learning optimization formulations (Sparse PCA on
  the Stiefel manifold, Nonnegative-Constrained Sparse Signal Recovery with wide surjective `A_n`,
  and Robust Sparse Regression with an `ℓ_0` cardinality ball).
- **Statement adjustments (`## Formalization Notes`)**: Five mathematical statement adjustments in intermediate
  constants and hypotheses (the squared Lipschitz constant `C_h^2` in the base potential, the
  nonnegative operator bound `qSharp = max q (1 - θ_2)` and step-size threshold `1 - θ_2 ≤ q` in
  the general `κ ∈ (1, 2)` bijective regime, the absolute value `|1 - 1 / σ|` in the dual-step
  criticality constants `c_3, c_6` for `σ ∈ (0, 1)`, the explicit nonzero block-matrix hypothesis
  `∀ i, A_i ≠ 0` ensuring `A_down > 0` in Theorem 4.12 while proving Theorem 4.15 without it, and
  the `√(n - 1)` / `√n` Cauchy–Schwarz factors in the primal-step constant `c_7` of Lemma D.1(c))
  are documented in `## Formalization Notes` alongside compiling counterexamples on genuine
  `Problem` and `IpdsAdmmRun` instances in `Counterexamples.lean`.
- **Empirical sections**: Section 5 (`Experiments`) and Appendix E (`Additional Experiment Details
  and Results`) report empirical runtime tables and convergence plots on synthetic and LIBSVM/text
  datasets rather than mathematical theorems; the Stiefel-manifold Sparse PCA formulation tested
  there is formalized in `Applications.lean`.

## Canonical Mathematical Carriers

All definitions and theorems are stated on shared upstream carriers from `Mathlib`, `TauCeti`, and
`PaperLib`:

- **Euclidean block & product spaces**: `EuclideanSpace ℝ (Fin (d i))`, primal product space
  `PiLp 2 (fun i : Fin n ↦ EuclideanSpace ℝ (Fin (d i)))`, and dual space
  `EuclideanSpace ℝ (Fin m)`.
- **Matrix operators & spectral extrema**: `Matrix.toEuclideanLin` lifted to continuous linear
  maps, `ContinuousLinearMap.adjoint`, and `Matrix.IsSymm.minEigenvalue` / `maxEigenvalue`
  (`PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic`).
- **Smoothness, Moreau envelope & proximal operator**: `TauCeti.HasLipschitzGrad`,
  `TauCeti.moreauYosida`, `TauCeti.subdifferential`, and `VariationalAnalysis.proximalOp`
  (`PaperLib.Optimization.VariationalAnalysis.MoreauSmoothing`).
- **Nonconvex limiting subdifferentials & matrix manifolds**:
  `VariationalAnalysis.innerFrechetSubdiff`, `VariationalAnalysis.innerLimitingSubdiff`, and
  `VariationalAnalysis.charIndicator` (`PaperLib.Optimization.VariationalAnalysis.HorizonClarke`),
  together with `Matrix.stiefelMatrixSet`, `EuclideanSpace.l1Norm`, and `EuclideanSpace.l0Norm`
  (`PaperLib.Analysis.Matrix.MetricProjection`).

## Section-to-Module Mapping

| Source section (`arxiv.tex`) | Lean module | Main formalized contents |
|:--- |:--- |:--- |
| Appendix A.3 (Preliminary sequence & algebra lemmas) | `Papers/arxiv_2405_03233/SequenceEstimates.lean` | Three-point Pythagoras identities, over-relaxation norm inequality on `(0, 2)`, real-power difference and partial-sum estimates, linear contraction recurrence, concave quadratic step-size bound |
| Section 3.1–3.2 & Appendix C (Penalization & Moreau smoothing) | `PaperLib/Optimization/VariationalAnalysis/MoreauSmoothing.lean`, `Papers/arxiv_2405_03233/SmoothingPenalty.lean` | Reusable Hilbert-space Moreau-Yosida smoothing calculus (`MoreauSmoothing.lean`); sublinear penalty `penaltySeq`, decreasing smoothing `smoothingSeq`, parameter-sensitivity bounds, closed-form quadratically regularized Moreau subproblem |
| Section 1 & Appendix A.1–A.2 (Problem formulation, assumptions & subdifferentials) | `Papers/arxiv_2405_03233/Problem.lean` | Fréchet/limiting subdifferential calculus rules, proximal existence and boundedness on bounded-below functions, multi-block `Problem`, spectral conditions `ConditionBI` and `ConditionSU` |
| Section 3.3–3.4 & Section 4.4 (IPDS-ADMM, step schedules & `ε`-criticality) | `Papers/arxiv_2405_03233/Algorithm.lean`, `Papers/arxiv_2405_03233/Existence.lean` | Smoothed augmented Lagrangian `augLag`, cyclic proximal-linearized step relations `IpdsAdmmRun`, stationarity residual `critResidual` and `IsEpsCriticalPoint`, step schedules `StepRule`, `choiceBIPow` / `choiceBI`, `choiceSUPow` / `choiceSU`, unconditional trajectory existence `exists_ipdsAdmmRun` |
| Section 4 (opening) & Appendix D.1–D.3 (Sufficient decrease & first-order optimality) | `Papers/arxiv_2405_03233/Descent.lean` | Augmented-Lagrangian sufficient decrease `sufficient_decrease`, blockwise first-order optimality identities `first_order_init` / `first_order_last` / `first_order_rec_BI` / `first_order_rec_SU`, last-block operator and truncation bounds |
| Section 4.1–4.2 & Appendix D.4–D.7 (Dual bounds & Lyapunov descent) | `Papers/arxiv_2405_03233/Lyapunov.lean` | Dual-by-primal bounds `dual_bound_BI` and `dual_bound_SU`, Lyapunov descent theorems `lyapunov_descent_BI`, `lyapunov_descent_SUPow`, and `lyapunov_descent_SU`, conformal `condNum = 1` specialization `choiceBI_eps_pos_of_condNum_eq_one`, `LyapunovPotential` |
| Section 4.3, 4.5 & Appendix D.8–D.11, D.14 (Lower bounds & iterate/multiplier boundedness) | `Papers/arxiv_2405_03233/Convergence.lean` | Tail-series and step-energy summability, potential lower bounds `thetaSU_bddBelow` / `thetaBI_bddBelow`, multiplier growth `‖z^t‖^2 ≤ Z β^t`, scaled-multiplier convergence `dual_and_scaledDual_bounded_SU` / `_BI`, primal boundedness `primal_bounded_SU` / `_BI` |
| Section 4.4 & Appendix D.12–D.13 (Global rates & `O(1 / ε^3)` iteration complexity) | `Papers/arxiv_2405_03233/Complexity.lean` | Primal-dual step-residual rates `continuing_analysis_SU` / `continuing_analysis_BI`, surrogate-point criticality bounds `critResidual_approxPoint_succ_le`, general-`p ∈ (0, 1)` ergodic bounds `ergodic_critResidual_le_SU` / `ergodic_critResidual_le_BI`, and `O(1 / ε^3)` complexity `iteration_complexity_SU`, `iteration_complexity_BI`, `iteration_complexity_BI_conformal` |
| Section 2 & Appendix B (Motivating nonconvex nonsmooth applications) | `Papers/arxiv_2405_03233/Applications.lean` | Sparse PCA on the Stiefel manifold (`sparsePCAProblem`), Nonnegative Sparse Signal Recovery (`nonnegSparseRecoveryProblem`, proving strict separation `ConditionSU P ∧ ¬ ConditionBI P` when `m < d_2`), Robust Sparse Regression on `l0Ball` (`robustSparseRegProblem`), and end-to-end `O(1 / ε^3)` complexity corollaries |
| Repaired-statement counterexamples (`## Formalization Notes`) | `Papers/arxiv_2405_03233/Counterexamples.lean` | Non-degenerate `Problem` and `IpdsAdmmRun` counterexamples certifying all five adjustments in `## Formalization Notes` |
| Umbrella export | `Papers/arxiv_2405_03233.lean` | Public re-export of `Papers.arxiv_2405_03233` |
