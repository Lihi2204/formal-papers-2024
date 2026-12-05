# Near-Optimal Distributed Minimax Optimization under the Second-Order Similarity

Lean 4 formalization of the theoretical results in Qihao Zhou, Haishan Ye, and Luo Luo,
*Near-Optimal Distributed Minimax Optimization under the Second-Order Similarity*
(`arXiv:2405.16126v1`, `main.tex`).

## Source & Attribution

- **Title**: *Near-Optimal Distributed Minimax Optimization under the Second-Order Similarity*
- **Author(s)**: Qihao Zhou, Haishan Ye, Luo Luo
- **Copyright**: Copyright © 2024 Qihao Zhou, Haishan Ye, Luo Luo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.16126 (`arXiv:2405.16126v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: Covers all theoretical results in Sections 2–6 and Appendices
  A–G of `main.tex` (excluding the empirical experiments in Section 7
  and Appendix H).
- **Namespace**: All declarations live in `namespace Papers.arxiv_2405_16126`. Variational
  inequality solutions, Hilbert projections, and strong monotonicity are imported directly from
  `PaperLib.Optimization.GameTheory.VariationalInequality`, martingale-difference predicates
  from `PaperLib.Probability.StochasticApproximation.MartingaleDifference`, and the
  martingale-difference inner-product supremum bound from
  `PaperLib.Probability.Martingale.InnerProductSupremum`.
- **Verification**: [`ErrataAlgorithmCounterexamples.lean`](Papers/arxiv_2405_16126/ErrataAlgorithmCounterexamples.lean),
  [`ErrataGradientCounterexamples.lean`](Papers/arxiv_2405_16126/ErrataGradientCounterexamples.lean),
  [`ErrataCounterexamples.lean`](Papers/arxiv_2405_16126/ErrataCounterexamples.lean),
  [`ErrataSCSCCounterexamples.lean`](Papers/arxiv_2405_16126/ErrataSCSCCounterexamples.lean),
  [`ErrataLowerBounds.lean`](Papers/arxiv_2405_16126/ErrataLowerBounds.lean), and
  [`ErrataSCSCAlgorithm.lean`](Papers/arxiv_2405_16126/ErrataSCSCAlgorithm.lean) verify all edge-case discrepancies
  documented below constructively under standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`), [`NonVacuityWitnesses.lean`](Papers/arxiv_2405_16126/NonVacuityWitnesses.lean)
  provides explicit heterogeneous $n = 2$ non-vacuity witnesses jointly inhabiting all main
  constructive complexity and gradient-mapping bounds, and every theorem, lemma, and corollary in
  the paper holds under the documented repaired hypotheses.

## Module Overview

| Module | Contents |
| :--- | :--- |
| [`Basic.lean`](Papers/arxiv_2405_16126/Basic.lean) | `SaddleSpace` (`WithLp 2 (X × Y)`), smoothness (`IsSmoothOp`), convex-concave / SCSC definitions, second-order similarity (`IsSecondOrderSimilar`, `IsAverageSecondOrderSimilar`, `IsMeanSquaredSimilar`), Proposition 1 (Appendix A), and Lemma 3 (Appendix A) |
| [`OptimalityCriteria.lean`](Papers/arxiv_2405_16126/OptimalityCriteria.lean) | Duality gap (`dualityGap`), averaged-iterate gap bound (Eq. (10)), projected gradient mapping (`gradientMapping`), and VI solution existence/uniqueness (Eq. (2)) |
| [`ProbabilityTools.lean`](Papers/arxiv_2405_16126/ProbabilityTools.lean) | Auxiliary mirror sequence, martingale-difference supremum bound (Lemma 4, Appendix A), uniform mini-batch expectation and variance bounds |
| [`SVOGSAlgorithm.lean`](Papers/arxiv_2405_16126/SVOGSAlgorithm.lean) | SVOGS optimistic gradient estimator (`svogsDelta`), original and aligned Lyapunov functions (Appendix B non-negativity), one-step drift/three-point inequalities (including literal Lemma 5 via `svogs_stochastic_drift_cross_le` and `svogs_drift_bound_scsc_exact`, plus Lemma 6), and exact finite-horizon trajectory expectation `svogsExp` |
| [`SVOGSLyapunov.lean`](Papers/arxiv_2405_16126/SVOGSLyapunov.lean) | One-step Lyapunov contraction (Lemma 1 for SCSC and CC; repaired Lemma 7 via `private lemma svogs_scsc_pointwise_step`, publicly subsumed by `svogs_three_point_step` and `svogs_one_step_contraction_scsc`; Lemma 8 via `lem_lem1prooflem4_scsc`), multi-step contraction, CC energy summation (both relative and uniform absolute error), and Theorem 2 |
| [`SVOGSConvergenceAux.lean`](Papers/arxiv_2405_16126/SVOGSConvergenceAux.lean) | Convex-concave drift lemma (Lemma 9, Appendix C.2), pathwise potential step, prefix-zero martingale expectation identities, CC parameter validation, and uniform absolute subproblem thresholds `ccZeta` / `ccEnergyZeta` / `ccTotalZeta` |
| [`SVOGSConvergence.lean`](Papers/arxiv_2405_16126/SVOGSConvergence.lean) | Martingale-difference variance bounds (Lemma 10, Appendix C.2) and Theorem 1 |
| [`ComplexityBounds.lean`](Papers/arxiv_2405_16126/ComplexityBounds.lean) | Projected Extragradient (EG) linear convergence for the SVOGS subproblem, constructive EG Corollary 1, general + constructive EG Corollary 2, and direct bridges from `IsSecondOrderSimilar` including `svogs_convergence_cc_of_min_tol_secondOrderSimilar` |
| [`GradientMapping.lean`](Papers/arxiv_2405_16126/GradientMapping.lean) | Regularized problem (Eq. (11)), smoothness/SCSC/similarity preservation, repaired constrained and unconstrained Appendix G gradient-mapping bounds, and CC/SCSC gradient-mapping complexity (Section 5.3, Table 3) |
| [`DFOModel.lean`](Papers/arxiv_2405_16126/DFOModel.lean) | Zero-chain subspaces $\mathcal{F}_k$, DFO memory and deterministic trace class (Definition 1, Appendix D), and uniform-batch randomized DFO expectation & Markov bounds |
| [`DFOBatchTrace.lean`](Papers/arxiv_2405_16126/DFOBatchTrace.lean) | Multi-round uniform-batch randomized DFO executions (`BatchDFOExecution`) and realization-coupled DFO traces (`BatchDFOTrace`) |
| [`LowerBoundsDirectSum.lean`](Papers/arxiv_2405_16126/LowerBoundsDirectSum.lean) | Orthogonal direct-sum splitting on `Vec (d₁ + d₂)` and `SaddleSpace`, preservation of smoothness, convex-concavity, SCSC, and mean-squared similarity, duality-gap additivity, DFO memory/execution/trace projections, and tightened Markov bound `batchDFOExp_markov_lower_succ` |
| [`LowerBoundsCC.lean`](Papers/arxiv_2405_16126/LowerBoundsCC.lean) | Bidiagonal operators `lowerBidiagMul`/`upperBidiagMul`, adjointness, norm bounds, and bilinear duality-gap lower bound |
| [`LowerBoundsCCRounds.lean`](Papers/arxiv_2405_16126/LowerBoundsCCRounds.lean) | Even/odd bidiagonal split, Proposition 2, Lemma 11, Theorem 3 (`thm_lowerboundKcc`, proved over deterministic `DFOTrace`), Lemma 14, Proposition 4, Lemma 15, and Lemma 2 (`lem_lowerboundG2cc`) |
| [`LowerBoundsCCGrad.lean`](Papers/arxiv_2405_16126/LowerBoundsCCGrad.lean) | Randomized batch-DFO local gradient bounds on `ccIdenticalLocalObj` and `coordLinObj`, including Lemma 2 (`lem_lowerboundG2cc_batch`) and `batchDFO_coordLin_comm_mem` |
| [`LowerBoundsCCComm.lean`](Papers/arxiv_2405_16126/LowerBoundsCCComm.lean) | Row-split bidiagonal instance ($n \ge 3$) and $n = 2$ parity-split instance (`twoNodeObj`), Proposition 3, Lemma 12, Lemma 13, and Theorem 4 proved unconditionally for all $\varepsilon > 0$ on both communication $V$ and expected local gradient calls $\mathbb{E}[C]$ (via direct-sum splitting and `coordLinObj`, with zero $V \le \mathbb{E}[C]$ assumption) |
| [`LowerBoundsCCCombined.lean`](Papers/arxiv_2405_16126/LowerBoundsCCCombined.lean) | Theorem 5 proved unconditionally under componentwise `IsSecondOrderSimilar` (Assumption 6) directly via `lem_lowerboundG2cc_batch` (`LowerBoundsCCGrad.lean`), with zero $V \le \mathbb{E}[C]$ assumption |
| [`LowerBoundsSCSC.lean`](Papers/arxiv_2405_16126/LowerBoundsSCSC.lean) | Closed-form geometric decay rate `tridiagDecayRate`, exact tridiagonal saddle point `tridiagSaddleX`/`tridiagSaddleY`, tail squared-norm lower bound `tridiagSaddleY_zeroChain_dist_sq_ge`, and decay-rate log bounds |
| [`LowerBoundsSCSCRounds.lean`](Papers/arxiv_2405_16126/LowerBoundsSCSCRounds.lean) | Direct first-principles deterministic and randomized batch-DFO proofs of Theorem 6 (`thm_lowerboundKscsc`, `thm_lowerboundKscsc_batch`) via 3-group even/odd row splitting, and repaired Appendix F.2 (Lemma 19, Lemma 20, and Lemma 16 via `lem_lowerboundG2scsc` and `lem_lowerboundG2scsc_batch`) |
| [`LowerBoundsSCSCCommCore.lean`](Papers/arxiv_2405_16126/LowerBoundsSCSCCommCore.lean) | Repaired row-split SCSC instance (Appendix F.1, `main.tex:1731`), Lemma 17, and Lemma 18 |
| [`LowerBoundsSCSCCommTwoNode.lean`](Papers/arxiv_2405_16126/LowerBoundsSCSCCommTwoNode.lean) | Even/odd $n = 2$ parity-split remedy (`twoSCSCObj`) and communication lower bound |
| [`LowerBoundsSCSCCommInstances.lean`](Papers/arxiv_2405_16126/LowerBoundsSCSCCommInstances.lean) | SCSC communication and local-gradient hard-instance constructions (`scscComm_instance`, `scscGrad_instance`, `scscGrad_instance_full`) and parameter bounds (`scsc_param_bounds`, `scscGrad_param_bound`) |
| [`LowerBoundsSCSCComm.lean`](Papers/arxiv_2405_16126/LowerBoundsSCSCComm.lean) | Direct-sum SCSC construction `scsc_directSum_instance` and unconditional Theorem 8 (`thm_lowerboundVG1scsc`) via orthogonal direct-sum splitting with zero $V \le \mathbb{E}[C]$ assumption |
| [`LowerBoundsSCSCCombined.lean`](Papers/arxiv_2405_16126/LowerBoundsSCSCCombined.lean) | Unconditional Theorem 9 (`thm_lowerboundGscsc`, both `BatchDFOExecution` and `BatchDFOTrace` under $L \ge 2\mu$, $n\mu + \sqrt{n}\delta \le 63 L$, $0 < \varepsilon < 1/8$, and componentwise `IsSecondOrderSimilar`) and unified single-instance Theorem 7 (`thm_lowerboundGG2scsc`) with zero $V \le \mathbb{E}[C]$ assumption |
| [`ErrataAlgorithmCounterexamples.lean`](Papers/arxiv_2405_16126/ErrataAlgorithmCounterexamples.lean) | Machine-checked counterexamples on canonical carriers for Formalization Notes 1–2 (SVOGS algorithm) |
| [`ErrataGradientCounterexamples.lean`](Papers/arxiv_2405_16126/ErrataGradientCounterexamples.lean) | Machine-checked counterexamples on canonical carriers for Formalization Note 3 (Appendix G gradient mapping) |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2405_16126/ErrataCounterexamples.lean) | Machine-checked counterexamples on canonical carriers for Formalization Notes 4–5 and 6a–6c (CC lower bounds) |
| [`ErrataSCSCCounterexamples.lean`](Papers/arxiv_2405_16126/ErrataSCSCCounterexamples.lean) | Machine-checked counterexamples on canonical carriers for Formalization Notes 6a (SCSC) and 7a–7c |
| [`ErrataLowerBounds.lean`](Papers/arxiv_2405_16126/ErrataLowerBounds.lean) | Machine-checked counterexamples on canonical carriers for Formalization Notes 6d–6e (refutations of unconstrained $C \ge V$ / $M \le 2C/n$ under Definition 1 and $L$-smoothness at $L = \max\{\mu, \delta\}$) and Formalization Notes 7d–7e ($L = \mu$ affine collapse of Theorems 6 and 7) |
| [`ErrataSCSCAlgorithm.lean`](Papers/arxiv_2405_16126/ErrataSCSCAlgorithm.lean) | Full-batch Picard iteration counterexample (`erratum7f_scsc_small_delta_beats_n_log_inv_eps`, Formalization Note 7f) showing why Theorems 6–7 require $\delta \ge \sqrt{n}\mu$ for the $\Omega(n \log(1/\varepsilon))$ communication and local-gradient lower bounds |
| [`NonVacuityWitnesses.lean`](Papers/arxiv_2405_16126/NonVacuityWitnesses.lean) | Concrete non-degenerate heterogeneous $n = 2$ joint witnesses inhabiting constructive Extragradient Corollaries 1–2 and CC/SCSC gradient-mapping complexity bounds |

## Source-to-Lean Theorem Index

| Paper Result (`main.tex`) | Lean Declaration (`Papers.arxiv_2405_16126.*`) | Module | Notes |
| :--- | :--- | :--- | :--- |
| Assumptions 1–5 (Section 2) | `prodConstraint`, `HasDiameterBound`, `IsSmoothOp`, `IsConvexConcave`, `IsStronglyConvexConcave` | `Basic.lean` | Exact match |
| Assumption 6 (Section 2) | `IsSecondOrderSimilar` | `Basic.lean` | Componentwise $\delta$-second-order similarity |
| Assumption 7 (Appendix A) | `IsAverageSecondOrderSimilar` | `Basic.lean` | Average $\delta$-second-order similarity |
| Algorithm 1, Eq. (2) | `svogsDelta`, `SVOGSState`, `SVOGSOutcome`, `svogsExp`, `svogsTraj`, `existsUnique_subproblem_sol` | `SVOGSAlgorithm.lean`, `OptimalityCriteria.lean` | Exact snapshot rule $w^{k+1} = z^{k+1}$ w.p. $p$ |
| Eq. (10) (Section 5.1) | `dualityGap_avg_le_of_convexConcave` | `OptimalityCriteria.lean` | Exact match |
| Lemma 1 (Section 5) | `svogs_one_step_contraction_scsc`, `svogs_one_step_contraction_cc`, `svogs_one_step_contraction`, `svogs_cc_energy_sum_abs` | `SVOGSLyapunov.lean` | Repaired snapshot alignment & CC tolerance (Notes 1–2) |
| Lemmas 5–6, 8 (Appendix C.1) | `svogs_stochastic_drift_cross_le`, `svogs_drift_bound_scsc_exact`, `svogs_drift_bound_scsc`, `svogs_drift_bound_cc`, `svogs_quad_split_scsc`, `lem_lem1prooflem4_scsc` | `SVOGSAlgorithm.lean`, `SVOGSLyapunov.lean` | Literal proof components of Lemma 1 (both Parts 1 & 2 of Lemma 5 with `64` constants, plus `128`-constant helper; Lemma 8 with `lyapunovAligned`) |
| Lemma 7 (Appendix C.1) | `erratum1_snapshot_alignment_counterexample`, `svogs_three_point_step`, `svogs_one_step_contraction_scsc` | `ErrataAlgorithmCounterexamples.lean`, `SVOGSAlgorithm.lean`, `SVOGSLyapunov.lean` | Literal snapshot expectation at `main.tex:999` is refuted by `erratum1_snapshot_alignment_counterexample`; repaired aligned step (`private lemma svogs_scsc_pointwise_step`) is publicly subsumed by `svogs_three_point_step` and `svogs_one_step_contraction_scsc` (Note 1) |
| Lemmas 9–10 (Appendix C.2) | `svogs_cc_drift_bound`, `svogs_cc_martingale_variance_bounds` | `SVOGSConvergenceAux.lean`, `SVOGSConvergence.lean` | Exact proof components of Theorem 1 (with Note 1 snapshot alignment in Lemma 10) |
| Theorem 1 (Section 5.1) | `svogs_convergence_cc`, `svogs_convergence_cc_of_min_tol`, `svogs_convergence_cc_of_secondOrderSimilar`, `svogs_convergence_cc_of_min_tol_secondOrderSimilar` | `SVOGSConvergence.lean`, `ComplexityBounds.lean` | Uniform absolute CC tolerance `ccTotalZeta` (Note 2) |
| Corollary 1 (Section 5.1) | `cor_complexity_svogs_cc`, `cor_complexity_svogs_cc_of_secondOrderSimilar` | `ComplexityBounds.lean` | Directly instantiates constructive `egIter` solver (`Tsub` steps) |
| Theorem 2 (Section 5.2) | `svogs_convergence_scsc` | `SVOGSLyapunov.lean` | Repaired snapshot alignment (Note 1) |
| Corollary 2 (Section 5.2) | `cor_complexity_svogs_scsc`, `cor_complexity_svogs_scsc_eg`, `cor_complexity_svogs_scsc_of_secondOrderSimilar`, `cor_complexity_svogs_scsc_constrained_eg`, `cor_complexity_svogs_scsc_constrained_of_secondOrderSimilar` | `ComplexityBounds.lean` | General + directly instantiated constructive `egIter` solver |
| Section 5.3 / Appendix G, Table 3 | `gradientMapping_norm_le_of_reg_viSol`, `svogs_gradientMapping_cc`, `svogs_gradientMapping_scsc`, `cor_gradientMapping_cc_of_secondOrderSimilar`, `cor_gradientMapping_scsc_of_secondOrderSimilar` | `GradientMapping.lean` | Repaired constrained bound & $L+\lambda$ smoothness (Note 3) |
| Definition 1 (Appendix D) | `DFOMemory`, `DFOTrace`, `BatchDFOExecution`, `BatchDFOTrace` | `DFOModel.lean`, `DFOBatchTrace.lean` | Exact DFO oracle class |
| Theorem 3 (Section 6.1) | `thm_lowerboundKcc` | `LowerBoundsCCRounds.lean` | Repaired lower-bidiagonal $B=A^\top$ & balanced 3-group split (Notes 4–5); proved over deterministic `DFOTrace` protocols |
| Theorem 4 (Section 6.1) | `thm_lowerboundVG1cc` | `LowerBoundsCCComm.lean` | Repaired $B=A^\top$, $n \ge 2$ (parity split at $n=2$), $L \ge \sqrt{n}\delta/4$, mean-squared SS, unconditional $V$ and $\mathbb{E}[C]$ lower bounds for all $\varepsilon > 0$ (zero $V \le \mathbb{E}[C]$; Notes 4, 6) |
| Lemma 2 (Section 6.1) | `lem_lowerboundG2cc`, `lem_lowerboundG2cc_batch` | `LowerBoundsCCRounds.lean`, `LowerBoundsCCGrad.lean` | Repaired $B=A^\top$, $L$-for-$\delta$ adjustment, $\Omega(n + LD^2/\varepsilon)$ lower bound (Notes 4, 6) |
| Theorem 5 (Section 6.1) | `thm_lowerboundGcc` | `LowerBoundsCCCombined.lean` | Unconditional $\Omega(n + (\sqrt{n}\delta + L)D^2/\varepsilon)$ gradient bound under componentwise `IsSecondOrderSimilar` (Assumption 6), $n \ge 2$, $L \ge \sqrt{n}\delta/4$ for all $\varepsilon > 0$ (zero $V \le \mathbb{E}[C]$; Notes 4, 6) |
| Theorem 6 (Section 6.2) | `thm_lowerboundKscsc`, `thm_lowerboundKscsc_batch` | `LowerBoundsSCSCRounds.lean` | Deterministic `DFOTrace` and randomized `BatchDFOExecution`/`BatchDFOTrace` bounds under $L \ge 2\mu$ (Note 7) |
| Theorem 7 (Section 6.2) | `thm_lowerboundGG2scsc` | `LowerBoundsSCSCCombined.lean` | Unified single-instance SCSC communication & local-gradient lower bound (`IsMeanSquaredSimilar`, $n \ge 2$, $L \ge \mu+\sqrt{n}\delta/2$, $\delta \ge \sqrt{n}\mu$, $0 < \varepsilon \le e^{-16}/16$, zero $V \le \mathbb{E}[C]$; Notes 6–7) |
| Theorem 8 (Appendix F.1) | `thm_lowerboundVG1scsc` | `LowerBoundsSCSCComm.lean` | Unconditional SCSC communication & local-gradient lower bound via orthogonal direct-sum splitting (`IsMeanSquaredSimilar`, $n \ge 2$ with parity split at $n=2$, $L \ge \mu+\sqrt{n}\delta/2$, $\delta \ge \sqrt{n}\mu$, $0 < \varepsilon \le e^{-16}/16$, zero $V \le \mathbb{E}[C]$; Notes 6–7) |
| Lemma 16 (Appendix F.2) | `lem_lowerboundG2scsc`, `lem_lowerboundG2scsc_batch` | `LowerBoundsSCSCRounds.lean` | SCSC local-gradient lower bound under $L \ge 2\mu$, $0 < \varepsilon < 1/8$, upper-bidiagonal $A$ with $(L-\mu)/2$ scaling (Note 7) |
| Theorem 9 (Appendix F.2) | `thm_lowerboundGscsc` | `LowerBoundsSCSCCombined.lean` | Unconditional SCSC local-gradient lower bound under componentwise `IsSecondOrderSimilar` (`BatchDFOExecution`/`BatchDFOTrace`, $L \ge 2\mu$, $n\mu + \sqrt{n}\delta \le 63 L$, $0 < \varepsilon < 1/8$, zero $V \le \mathbb{E}[C]$; Notes 6–7) |
| Lemma 3 (Appendix A) | `lipschitz_sub_avgSaddleOp_of_secondOrderSimilar` | `Basic.lean` | Exact match |
| Lemma 4 (Appendix A) | `integral_sSup_sum_inner_le`, `integral_sSup_sum_inner_le_scaled` | `ProbabilityTools.lean` | Exact match on general probability spaces (`PaperLib`) |
| Proposition 1 (Appendix A) | `isSecondOrderSimilar_of_average`, `isAverageSecondOrderSimilar_of_secondOrderSimilar` | `Basic.lean` | Exact match |
| Propositions 2–4 (Appendix E) | `prop_lowerccrounds`, `prop_lowerccrounds2`, `prop_lowerccrounds3` | `LowerBoundsCCRounds.lean`, `LowerBoundsCCComm.lean` | With repaired $B=A^\top$ and stated hypotheses |
| Lemmas 11–15, 17–20 (Appendices E–F) | `lem_zero_chain`, `lem_coordinatebound`, `lem_coordinate`, `lem_zero_chain2`, `lem_coordinatebound2`, `lem_lower_scsc_000`, `lem_lower_scsc_001`, `lem_zero_chain3`, `lem_lowerboundG2modified` | `LowerBounds{CC,SCSC}{Rounds,Comm,CommCore}.lean` | All proved under standard Lean axioms |
| Non-vacuity witnesses | `intended_domain_nonvacuity_cc`, `intended_domain_nonvacuity_scsc`, `intended_domain_nonvacuity_gradientMapping_cc`, `intended_domain_nonvacuity_scsc_constrained`, `intended_domain_nonvacuity_gradientMapping_scsc` | `NonVacuityWitnesses.lean` | Explicit heterogeneous $n = 2$ witnesses |

## Formalization Notes

Several statements and proof steps in `main.tex` (`arXiv:2405.16126v1`)
require minor technical adjustments for full formal soundness.
[`ErrataAlgorithmCounterexamples.lean`](Papers/arxiv_2405_16126/ErrataAlgorithmCounterexamples.lean),
[`ErrataGradientCounterexamples.lean`](Papers/arxiv_2405_16126/ErrataGradientCounterexamples.lean),
[`ErrataCounterexamples.lean`](Papers/arxiv_2405_16126/ErrataCounterexamples.lean),
[`ErrataSCSCCounterexamples.lean`](Papers/arxiv_2405_16126/ErrataSCSCCounterexamples.lean),
[`ErrataLowerBounds.lean`](Papers/arxiv_2405_16126/ErrataLowerBounds.lean), and
[`ErrataSCSCAlgorithm.lean`](Papers/arxiv_2405_16126/ErrataSCSCAlgorithm.lean) verify these edge-case discrepancies
constructively on genuine Euclidean/Hilbert saddle-point carriers under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), while every theorem, lemma, and corollary in the
paper holds under the documented repaired hypotheses. In addition,
[`NonVacuityWitnesses.lean`](Papers/arxiv_2405_16126/NonVacuityWitnesses.lean) provides non-degenerate heterogeneous
$n = 2$ witnesses (`Papers.arxiv_2405_16126.intended_domain_nonvacuity_cc`,
`Papers.arxiv_2405_16126.intended_domain_nonvacuity_scsc`,
`Papers.arxiv_2405_16126.intended_domain_nonvacuity_gradientMapping_cc`,
`Papers.arxiv_2405_16126.intended_domain_nonvacuity_scsc_constrained`, and
`Papers.arxiv_2405_16126.intended_domain_nonvacuity_gradientMapping_scsc`) jointly inhabiting
all main complexity and gradient-mapping bounds.

### 1. Snapshot Alignment in the Lyapunov Potential (Lemma 1, Lemma 7, Algorithm 1)

- **Source location**: `main.tex:338` (Algorithm 1, line 10), `main.tex:445–448`
  (Eq. (8)), `main.tex:453–458` (Lemma 1),
  `main.tex:997–999` (proof of Lemma 7), and `main.tex:1116` (Theorem 1
  proof, error decomposition) of `arXiv:2405.16126v1`.
- **Observation**: Algorithm 1 (`main.tex:338`) updates the snapshot $w^{k+1}$ to $z^{k+1}$ with
  probability $p$ and retains $w^k$ with probability $1 - p$. In the proofs at `main.tex:999` and
  `main.tex:1116` (defining $e_2(z, k) := \|w^{k+1} - z\|^2 - p\|z^k - z\|^2 -
  (1-p)\|w^k - z\|^2$), however, $\mathbb{E}_{w^{k+1}}[\|w^{k+1} - z\|^2]$ is evaluated as
  $p\|z^k - z\|^2 + (1-p)\|w^k - z\|^2$, matching a snapshot update to $z^k$ rather than $z^{k+1}$.
  Under Algorithm 1's literal rule $w^{k+1} = z^{k+1}$, both `main.tex:999` (Lemma 7) and
  $\mathbb{E}[e_2(z, k)] = 0$ (`main.tex:1116`) fail at $k = 0$, and the literal Lyapunov potential
  `Papers.arxiv_2405_16126.lyapunovOriginal` (`main.tex:446`, with leading coefficient
  $\eta^{-1} + \mu$ on $\|z^k - z^*\|^2$) can strictly increase in expectation over a single
  stochastic step.
- **Verified counterexample**:
  `Papers.arxiv_2405_16126.erratum1_snapshot_alignment_counterexample`
  ([`ErrataAlgorithmCounterexamples.lean`](Papers/arxiv_2405_16126/ErrataAlgorithmCounterexamples.lean)):
  1. On the $2$-smooth, $1$-SCSC, $1$-second-order-similar problem
     $f_0(x, y) = -xy + \frac{1}{2}(x^2 - y^2)$, $f_1(x, y) = xy + \frac{1}{2}(x^2 - y^2)$
     ($z^* = 0$), starting from Algorithm 1's initialization
     $z^0 = w^0 = z^{-1} = w^{-1} = (1, 0)$ with $\eta = 1/32$, the exact step $z^1 = u^0$ has
     $\|z^1\|^2 < \|z^0\|^2$, so $p\|z^1\|^2 + (1-p)\|w^0\|^2 < p\|z^0\|^2 + (1-p)\|w^0\|^2$ for
     every $p > 0$, refuting `main.tex:999` (Lemma 7) and $\mathbb{E}[e_2(0, 0)] = 0$
     (`main.tex:1116`).
  2. On the $1$-smooth, convex-concave ($\mu = 0$), $1$-second-order-similar problem
     $f_0(x, y) = -xy$, $f_1(x, y) = xy$ ($z^* = 0$) with $\eta = 1/32$, $\gamma = p = 1/8$, $b = 1$
     at state $(z^k, z^{k-1}, w^{k-1}, w^k) = ((4/5, 0), (4/5, 0), (1, 0), (1, 0))$, averaging over
     the exact uniform mini-batch $S \in \mathrm{Fin}\ 1 \to \mathrm{Fin}\ 2$
     (`Papers.arxiv_2405_16126.svogsDelta`), exact subproblem solution $u(S)$, and random snapshot
     $w^{k+1} \in \{u(S), w^k\}$ strictly increases `Papers.arxiv_2405_16126.lyapunovOriginal`.
- **Formalized remedy**: The formalization preserves Algorithm 1's literal snapshot rule
  $w^{k+1} = z^{k+1}$ w.p. $p$ / $w^k$ w.p. $1 - p$ throughout
  [`SVOGSAlgorithm.lean`](Papers/arxiv_2405_16126/SVOGSAlgorithm.lean), aligns the leading $\|z^k - z^*\|^2$ coefficient in
  the Lyapunov potential from $\eta^{-1} + \mu$ to $(1 - \gamma)/\eta + \mu/2$ in
  `Papers.arxiv_2405_16126.lyapunovAligned` (absorbing the $(\gamma/\eta + \mu/2)\|z^{k+1} -
  z^*\|^2$ term from $\frac{2\gamma + \eta\mu}{2p\eta}\mathbb{E}_{w^{k+1}}[\|w^{k+1} -
  z^*\|^2]$), and defines the zero-mean martingale term $e_2(z, k)$ using $\|z^{k+1} - z\|^2$.
  For Lemma 7, the literal snapshot expectation at `main.tex:999` is refuted by
  `Papers.arxiv_2405_16126.erratum1_snapshot_alignment_counterexample`, while the repaired aligned
  one-step inequality (`private lemma svogs_scsc_pointwise_step` in
  [`SVOGSLyapunov.lean`](Papers/arxiv_2405_16126/SVOGSLyapunov.lean)) is publicly subsumed by
  `Papers.arxiv_2405_16126.svogs_three_point_step` and
  `Papers.arxiv_2405_16126.svogs_one_step_contraction_scsc`. Under
  `Papers.arxiv_2405_16126.lyapunovAligned`, Appendix B non-negativity
  (`Papers.arxiv_2405_16126.lyapunovAligned_nonneg`), Lemma 1
  (`Papers.arxiv_2405_16126.svogs_one_step_contraction_scsc`,
  `Papers.arxiv_2405_16126.svogs_one_step_contraction_cc`), Lemma 8
  (`Papers.arxiv_2405_16126.lem_lem1prooflem4_scsc`), Theorem 1
  (`Papers.arxiv_2405_16126.svogs_convergence_cc`), and Theorem 2
  (`Papers.arxiv_2405_16126.svogs_convergence_scsc`) all hold with the claimed rates and
  complexity bounds.

### 2. Subproblem Tolerance Exponent in the Convex-Concave Case (Lemma 1, Theorem 1)

- **Source location**: `main.tex:456` (Lemma 1), `main.tex:474` (Theorem 1), and
  `main.tex:1039–1041` (Appendix C.1) of `arXiv:2405.16126v1`.
- **Observation**: In the convex-concave ($\mu = 0$) case, the subproblem stopping condition at
  `main.tex:456` and `main.tex:474` is stated as $\|u^k - \hat{u}^k\|^2 \le c^{-1}
  \min\{\|\hat{u}^k - z^k\|, \|\hat{u}^k - z^k\|^2\}$, while the proof at `main.tex:1040` uses
  the linear bound $\|u^k - \hat{u}^k\| \le c^{-1} \|\hat{u}^k - z^k\|^2$.
- **Verified counterexample**:
  `Papers.arxiv_2405_16126.erratum2_cc_subproblem_tolerance_counterexample`
  ([`ErrataAlgorithmCounterexamples.lean`](Papers/arxiv_2405_16126/ErrataAlgorithmCounterexamples.lean)): on the $1$-smooth convex-concave
  bilinear game $f_0(x, y) = xy$ over $[-1, 1]^2$, for every $c > 1$ there exist feasible
  $z, \hat{u}, u \in [-1, 1]^2$ satisfying $\|u - \hat{u}\|^2 \le c^{-1} \min\{\|\hat{u} - z\|,
  \|\hat{u} - z\|^2\}$ while $\|u - \hat{u}\| > c^{-1} \|\hat{u} - z\|$.
- **Formalized remedy**: `Papers.arxiv_2405_16126.svogs_one_step_contraction_cc` and
  `Papers.arxiv_2405_16126.svogs_cc_energy_sum` ([`SVOGSLyapunov.lean`](Papers/arxiv_2405_16126/SVOGSLyapunov.lean))
  use the linear relative stopping condition
  $\|u^k - \hat{u}^k\| \le c_{\mathrm{cc}}^{-1} \min\{\|\hat{u}^k - z^k\|, \|\hat{u}^k - z^k\|^2\}$.
  Moreover, because no fixed finite number $T_{\mathrm{sub}}$ of Extragradient iterations can
  guarantee a quadratic relative bound $\le c_{\mathrm{cc}}^{-1}\|\hat{u}^k - z^k\|^2$ uniformly
  as $\|\hat{u}^k - z^k\| \to 0$, `Papers.arxiv_2405_16126.svogs_cc_energy_sum_abs`
  establishes the energy bound under the uniform absolute squared-error threshold
  $\|u^k - \hat{u}^k\|^2 \le \zeta_{\mathrm{tot}} =
  \mathrm{ccTotalZeta}(\eta, L, \delta, \gamma, D, F_{0,\max}, \varepsilon)$
  (`Papers.arxiv_2405_16126.ccTotalZeta`, polynomial in
  $\varepsilon, \eta, \delta, L, D$). This yields Theorem 1
  (`Papers.arxiv_2405_16126.svogs_convergence_cc`,
  `Papers.arxiv_2405_16126.svogs_convergence_cc_of_min_tol`, and
  `Papers.arxiv_2405_16126.svogs_convergence_cc_of_secondOrderSimilar` in
  [`SVOGSConvergence.lean`](Papers/arxiv_2405_16126/SVOGSConvergence.lean), together with
  `Papers.arxiv_2405_16126.svogs_convergence_cc_of_min_tol_secondOrderSimilar` in
  [`ComplexityBounds.lean`](Papers/arxiv_2405_16126/ComplexityBounds.lean)) and Corollary 1
  (`Papers.arxiv_2405_16126.cor_complexity_svogs_cc`,
  `Papers.arxiv_2405_16126.cor_complexity_svogs_cc_of_secondOrderSimilar` in
  [`ComplexityBounds.lean`](Papers/arxiv_2405_16126/ComplexityBounds.lean)) constructively for the fixed-$T_{\mathrm{sub}}$
  Extragradient solver `Papers.arxiv_2405_16126.egIter`, preserving the claimed
  $\widetilde{\mathcal{O}}((n + (\sqrt{n}\delta + L)D^2/\varepsilon)\log(1/\varepsilon))$
  complexity bound.

### 3. Constrained Gradient-Mapping Bound and Smoothness Constant (Appendix G, Section 5.3)

- **Source location**: `main.tex:311` (Table 3), `main.tex:528–537`
  (Section 5.3), and `main.tex:1828–1847` (Appendix G) of `arXiv:2405.16126v1`.
- **Observations**:
  1. At `main.tex:1831–1832`, the derivation replaces $\|\hat{F}(z^K)\|$ by
     $\|\hat{F}(z^K) - \hat{F}(\hat{z}^*)\|$ citing $\mathscr{F}_\tau(\hat{z}^*) = 0$. On a
     constrained domain $\mathcal{Z} \neq \mathbb{R}^d$, $\hat{\mathscr{F}}_\tau(\hat{z}^*) = 0$
     does not imply $\hat{F}(\hat{z}^*) = 0$ when $\hat{z}^*$ lies on $\partial\mathcal{Z}$.
  2. At `main.tex:1833`, $\|\hat{F}(z^K) - \hat{F}(\hat{z}^*)\|$ is bounded by $L\|z^K -
     \hat{z}^*\|$, whereas the regularized operator $\hat{F}(z) = F(z) + \lambda(z - z^0)$ is
     $(L + \lambda)$-smooth (as noted at `main.tex:533`), not $L$-smooth.
  3. Table 3 (`main.tex:311`) and `main.tex:1847` state the local gradient complexity as
     $\tilde{\mathcal{O}}((n + \sqrt{n} L D / \sqrt{\varepsilon}) \log(1/\varepsilon))$, which
     holds (since $\sqrt{n}\delta + L \le 2\sqrt{n}L$) and is sharpened by Corollary 2 to
     $\tilde{\mathcal{O}}((n + (\sqrt{n}\delta + L) D / \sqrt{\varepsilon}) \log(1/\varepsilon))$.
- **Verified counterexamples**:
  - `Papers.arxiv_2405_16126.erratum3_appendixG_constrained_counterexample`
    ([`ErrataGradientCounterexamples.lean`](Papers/arxiv_2405_16126/ErrataGradientCounterexamples.lean)): on
    $\mathcal{Z} = [0, 1] \times \{0\}$, $f(x, y) = 10x$, $L = 1/10$, $\lambda = 1/10$, $\tau = 1$,
    $z^0 = \hat{z}^* = (0, 0)$, and $z = (1/2, 0)$, $\hat{F}(\hat{z}^*) \neq 0$ and
    $\|\mathscr{F}_1(z)\| = 1/2 > 1/10 = L\|z - \hat{z}^*\| + \lambda\|z - z^0\|$.
  - `Papers.arxiv_2405_16126.erratum3_appendixG_unconstrained_smoothness_counterexample`
    ([`ErrataGradientCounterexamples.lean`](Papers/arxiv_2405_16126/ErrataGradientCounterexamples.lean)): on
    $\mathcal{Z} = \mathbb{R} \times \mathbb{R}$, $f(x, y) = \frac{L}{2}(x^2 - y^2)$, for every
    $L > 0, \lambda > 0$, $\|\hat{F}(z) - \hat{F}(\hat{z}^*)\| = (L + \lambda)\|z - \hat{z}^*\| >
    L\|z - \hat{z}^*\|$.
- **Formalized remedy**: [`GradientMapping.lean`](Papers/arxiv_2405_16126/GradientMapping.lean) proves the valid
  constrained bound $\|\mathscr{F}_\tau(z)\| \le (2/\tau + L + \lambda)\|z - \hat{z}^*\| +
  \lambda\|z - z^0\|$ (`Papers.arxiv_2405_16126.gradientMapping_norm_le_of_reg_viSol`) and the
  sharper unconstrained bound $\|\mathscr{F}_\tau(z)\| \le (L + \lambda)\|z - \hat{z}^*\| +
  \lambda\|z - z^0\|$ (`Papers.arxiv_2405_16126.gradientMapping_univ_norm_le_of_reg_viSol`),
  yielding the Corollary-2-based
  $\tilde{\mathcal{O}}((n + (\sqrt{n}\delta + L) D / \sqrt{\varepsilon}) \log(1/\varepsilon))$
  complexity bounds in `Papers.arxiv_2405_16126.svogs_gradientMapping_cc`,
  `Papers.arxiv_2405_16126.svogs_gradientMapping_scsc`,
  `Papers.arxiv_2405_16126.cor_gradientMapping_cc_eg`, and
  `Papers.arxiv_2405_16126.cor_gradientMapping_scsc_eg` (under $\lambda = \sqrt{\varepsilon}/(2D)
  \le \delta$).

### 4. Matrix Orientation in the Convex-Concave Lower Bounds (Appendix E.1–E.3)

- **Source location**: `main.tex:1502` (Appendix E.1 objective), `main.tex:1505–1526`
  (bidiagonal matrix $A$), `main.tex:1541` (Proposition 2), `main.tex:1603`
  (Appendix E.2 objective), `main.tex:1616` (Proposition 3), `main.tex:1671`
  (Appendix E.3 objective), and `main.tex:1689` (Proposition 4) of
  `arXiv:2405.16126v1`.
- **Observation**: Pairing the upper-bidiagonal matrix $A$ (`main.tex:1505–1526`, which has
  first column $A e_1 = e_1$) with the linear term $- c (R_y / \sqrt{d}) e_1^\top x$ yields
  $\mathrm{Gap}(0, (R_y / \sqrt{d}) e_1) = 0$ at $(0, (R_y / \sqrt{d}) e_1) \in
  (\mathcal{X} \times \mathcal{Y}) \cap \mathcal{F}_1^2$. (The referenced construction in Han et
  al. 2024, Proposition 3.31, uses the lower-bidiagonal transpose $B = A^\top$.)
- **Verified counterexample**:
  `Papers.arxiv_2405_16126.erratum4_upperBidiag_zero_gap_counterexample`
  ([`ErrataCounterexamples.lean`](Papers/arxiv_2405_16126/ErrataCounterexamples.lean)): for all $d \ge 4$ and
  $c, R_x, R_y > 0$, the upper-bidiagonal objective satisfies $\mathrm{Gap}(0, y_0) = 0$ at
  $y_0 = (R_y/\sqrt{d}) e_0 \in \mathcal{Y} \cap \mathcal{F}_1$.
- **Formalized remedy**: The lower-bound formalization uses the lower-bidiagonal transpose
  $B = A^\top$ (`Papers.arxiv_2405_16126.lowerBidiagMul` in
  [`LowerBoundsCC.lean`](Papers/arxiv_2405_16126/LowerBoundsCC.lean)), for which
  `Papers.arxiv_2405_16126.lowerBidiag_dualityGap_ge` establishes the exact
  $\Omega(c R_x R_y / \sqrt{d(k+1)})$ duality-gap lower bound and Propositions 2–4
  (`Papers.arxiv_2405_16126.prop_lowerccrounds`,
  `Papers.arxiv_2405_16126.prop_lowerccrounds2`,
  `Papers.arxiv_2405_16126.prop_lowerccrounds3`), Lemma 2
  (`Papers.arxiv_2405_16126.lem_lowerboundG2cc`), and Theorems 3–5
  (`Papers.arxiv_2405_16126.thm_lowerboundKcc`, `Papers.arxiv_2405_16126.thm_lowerboundVG1cc`,
  `Papers.arxiv_2405_16126.thm_lowerboundGcc`) all hold. Note that Theorem 3
  (`Papers.arxiv_2405_16126.thm_lowerboundKcc`) is formalized over deterministic `DFOTrace`
  protocols (in contrast to `Papers.arxiv_2405_16126.thm_lowerboundKscsc_batch`, which additionally
  wraps Theorem 6 for randomized `BatchDFOExecution`).

### 5. Client Partitioning When $3 \nmid n$ (Appendix E.1)

- **Source location**: `main.tex:1493–1499` (Appendix E.1 client partition) of
  `arXiv:2405.16126v1`.
- **Observation**: Partitioning clients $i \in \{1, \dots, n\}$ by $i - 1 \equiv 1, 2 \pmod 3$
  produces unequal group sizes whenever $3 \nmid n$ (for instance at $n = 5$, two clients receive
  $A_1$ and one receives $A_2$), so the average $\frac{1}{n}\sum_i f_i$ does not equal the
  target global objective (`main.tex:1502`).
- **Verified counterexample**:
  `Papers.arxiv_2405_16126.erratum5_mod3_unbalanced_counterexample`
  ([`ErrataCounterexamples.lean`](Papers/arxiv_2405_16126/ErrataCounterexamples.lean)) at $n = 5$, $d = 3$.
- **Formalized remedy**: [`LowerBoundsCCRounds.lean`](Papers/arxiv_2405_16126/LowerBoundsCCRounds.lean) assigns
  $m = \lfloor n / 3 \rfloor \ge 1$ clients to Group 1 ($B_1$) and $m = \lfloor n / 3 \rfloor$
  clients to Group 2 ($B_2$), with the remaining $n - 2m$ nodes receiving $0$. This reproduces
  exact $\delta / 6$ when $3 \mid n$ and $\ge \delta / 10$ for every $n \ge 3$ while preserving
  componentwise $\delta$-second-order similarity in `Papers.arxiv_2405_16126.thm_lowerboundKcc`
  (proved over deterministic `DFOTrace` protocols).

### 6. Row-Split Hypotheses, $n = 2$ Parity-Split Remedies, $C \ge V$ Coupling, and Identical-Node Complexity (Theorem 4, Lemma 2, Theorem 5, Lemma 13, Appendix F.1, Lemma 17)

- **Source location**: `main.tex:560–563` (Theorem 4), `main.tex:575–578` (Lemma 2),
  `main.tex:584–587` (Theorem 5), `main.tex:1594–1699` (Appendices E.2–E.3), and
  `main.tex:1731–1751` (Appendix F.1 row-split construction and Lemma 17) of
  `arXiv:2405.16126v1`.
- **Observations**:
  1. *Mean-squared similarity and smoothness thresholds*: The row-split constructions in
     Appendix E.2 (`main.tex:1594`) and Appendix F.1 (`main.tex:1731`) scale each
     client's matrix by $\Theta(\sqrt{n}\,\delta)$. They satisfy mean-squared operator similarity
     (`Papers.arxiv_2405_16126.IsMeanSquaredSimilar`), which is strictly weaker for large $n$
     than both componentwise $\delta$-second-order similarity
     (`Papers.arxiv_2405_16126.IsSecondOrderSimilar`, Assumption 6) and average
     $\delta$-second-order similarity (`Papers.arxiv_2405_16126.IsAverageSecondOrderSimilar`,
     Assumption 7, which implies Assumption 6 via Proposition 1,
     `Papers.arxiv_2405_16126.isSecondOrderSimilar_of_average`). Local operator norms also scale
     as $\Theta(\sqrt{n}\,\delta)$, requiring $L \ge \sqrt{n}\delta/4$ (CC, as stated in
     Proposition 3 at `main.tex:1612`) and $L \ge \mu + \sqrt{n}\delta/2$ (SCSC, versus
     `main.tex:1742`).
  2. *The $n = 2$ row-split collapse*: In the Appendix E.2 (`main.tex:1594`) and Appendix F.1
     (`main.tex:1734`, where `main.tex:1734` also prints $i > 2$ for
     $i \ge 2$) row-split constructions, when $n = 2$ there is only one non-server client ($i = 2$),
     which holds all rows of the matrix, so $V = 2$ communication units suffice for any dimension $d$.
  3. *Identical-node Lemma 2 and Lemma 15*:
     `main.tex:576` and `main.tex:1695` print $\delta$ in place of $L$ in the dimension and
     $\varepsilon$ thresholds; additionally, because all $n$ nodes hold $f_i = f$ in the Appendix E.3
     objective (`main.tex:1671`), the server alone solves it with $0$ communications and
     $O(d)$ local gradient calls independent of $n$ (while the $+n$ term in Theorem 5 comes from
     Theorem 4 / `coordLinObj`).
  4. *Decoupled communication and local gradient calls (Lemma 13,
     `main.tex:1658–1661`; Lemma 17, `main.tex:1751`)*: Under Definition 1
     (Appendix D), communication and local gradient calls are independent counters, so a
     legal full-batch ($b_r = n$) protocol can broadcast to all $n$ clients ($V = 2dn$) while
     querying only the single active row-owner `rowOwner(k)` at step $k$, spanning all $d$
     coordinates in $C \le 2d$ local gradient calls and violating unconstrained $C \ge V$ and
     $M \le 2C/n$ for $n \ge 5$.
- **Verified counterexamples**:
  - `Papers.arxiv_2405_16126.erratum6a_rowSplit_fails_componentwise_SS`
    ([`ErrataCounterexamples.lean`](Papers/arxiv_2405_16126/ErrataCounterexamples.lean)) and
    `Papers.arxiv_2405_16126.erratum6a_scsc_rowSplit_fails_componentwise_SS`
    ([`ErrataSCSCCounterexamples.lean`](Papers/arxiv_2405_16126/ErrataSCSCCounterexamples.lean)): at $n = 100, d = 3, \delta = 1$,
    both the Appendix E.2 (`main.tex:1594`) and Appendix F.1 (`main.tex:1731`, with $\mu = b_0 = 1$)
    row-split constructions violate componentwise `IsSecondOrderSimilar` (and hence Assumption 7).
  - `Papers.arxiv_2405_16126.erratum6b_rowSplit_n2_collapses`
    ([`ErrataCounterexamples.lean`](Papers/arxiv_2405_16126/ErrataCounterexamples.lean)): at $n = 2$, client `1` holds the
    entire matrix and an explicit `DFOTrace` spans all $d$ coordinates in $V = 2$ communications.
  - `Papers.arxiv_2405_16126.erratum6c_identical_nodes_no_n_lowerbound`
    ([`ErrataCounterexamples.lean`](Papers/arxiv_2405_16126/ErrataCounterexamples.lean)): on the Appendix E.3 identical-node
    objective (`main.tex:1671`) for any $n \ge 1, d \ge 1$, a server-only `DFOTrace` spans all $d$
    coordinates in $0$ communications and $2d$ gradient calls.
  - `Papers.arxiv_2405_16126.erratum6d_rowSplit_comm_exceeds_grads_counterexample`,
    `Papers.arxiv_2405_16126.erratum6d_cc_rowSplit_comm_exceeds_grads`, and
    `Papers.arxiv_2405_16126.erratum6d_scsc_rowSplit_comm_exceeds_grads`
    ([`ErrataLowerBounds.lean`](Papers/arxiv_2405_16126/ErrataLowerBounds.lean)): for every $n \ge 5, d \ge 1$, constructs
    legal full-batch `BatchDFOExecution` (CC and SCSC) and `DFOTrace` protocols spanning all $d$
    coordinates (achieving `dualityGap = 0` on CC) with $V = 2dn$ and $C \le 2d$, refuting
    unconstrained $C \ge V$ and $M \le 2C/n$.
  - `Papers.arxiv_2405_16126.erratum6e_rowSplit_fails_smoothness_cc_and_scsc`
    ([`ErrataLowerBounds.lean`](Papers/arxiv_2405_16126/ErrataLowerBounds.lean)): at $n = 100, d = 3, \delta = \mu = L = 1$,
    disproves `∀ i, IsSmoothOp (canonicalSaddleOp (f i)) 1` for both `ccCommLocalObj`
    (`main.tex:1594`) and `scscCommObj` (`main.tex:1731`).
- **Formalized remedies (unconditional bounds without $V \le \mathbb{E}[C]$, including $n = 2$ parity splits for CC and SCSC)**:
  - While unconstrained $C \ge V$ / $M \le 2C/n$ fails on the isolated row-split instances
    ([`ErrataLowerBounds.lean`](Papers/arxiv_2405_16126/ErrataLowerBounds.lean), Note 6d), the formalization eliminates
    the protocol-coupling assumption $V \le \mathbb{E}[C]$ completely from **all** lower-bound
    theorems (`Papers.arxiv_2405_16126.thm_lowerboundVG1cc`,
    `Papers.arxiv_2405_16126.thm_lowerboundGcc`,
    `Papers.arxiv_2405_16126.thm_lowerboundVG1scsc`,
    `Papers.arxiv_2405_16126.thm_lowerboundGscsc`, and
    `Papers.arxiv_2405_16126.thm_lowerboundGG2scsc`), with
    `Papers.arxiv_2405_16126.lem_coordinate` (Lemma 13) and
    `Papers.arxiv_2405_16126.lem_lower_scsc_000` (Lemma 17)
    establishing $M \le 2V/n$.
  - Specifically, Theorem 5 (`Papers.arxiv_2405_16126.thm_lowerboundGcc` in
    [`LowerBoundsCCCombined.lean`](Papers/arxiv_2405_16126/LowerBoundsCCCombined.lean)) and Theorem 9
    (`Papers.arxiv_2405_16126.thm_lowerboundGscsc` in
    [`LowerBoundsSCSCCombined.lean`](Papers/arxiv_2405_16126/LowerBoundsSCSCCombined.lean)) follow unconditionally from
    `Papers.arxiv_2405_16126.lem_lowerboundG2cc_batch`
    ([`LowerBoundsCCGrad.lean`](Papers/arxiv_2405_16126/LowerBoundsCCGrad.lean)) and
    `Papers.arxiv_2405_16126.scscGradObj`
    ([`LowerBoundsSCSCRounds.lean`](Papers/arxiv_2405_16126/LowerBoundsSCSCRounds.lean)), respectively, under full
    componentwise `Papers.arxiv_2405_16126.IsSecondOrderSimilar` (Assumption 6), since
    $L \ge \sqrt{n}\delta/4$ (CC) and $n\mu + \sqrt{n}\delta \le 63 L$, $L \ge 2\mu$ (SCSC, via
    `Papers.arxiv_2405_16126.scscGrad_instance_full` and
    `Papers.arxiv_2405_16126.scscGrad_param_bound`) absorb the $n\mu + \sqrt{n}\delta$ term
    without requiring $\delta \ge \sqrt{n}\mu$ or $L \ge \mu + \sqrt{n}\delta/2$.
  - Theorem 4 (`Papers.arxiv_2405_16126.thm_lowerboundVG1cc` in
    [`LowerBoundsCCComm.lean`](Papers/arxiv_2405_16126/LowerBoundsCCComm.lean)), Theorem 8
    (`Papers.arxiv_2405_16126.thm_lowerboundVG1scsc` in
    [`LowerBoundsSCSCComm.lean`](Papers/arxiv_2405_16126/LowerBoundsSCSCComm.lean)), and unified single-instance
    Theorem 7 (`Papers.arxiv_2405_16126.thm_lowerboundGG2scsc` in
    [`LowerBoundsSCSCCombined.lean`](Papers/arxiv_2405_16126/LowerBoundsSCSCCombined.lean)) combine the communication-hard
    instance (`ccCommLocalObj` for $n \ge 3$ and the even/odd parity-split `twoNodeObj` for
    $n = 2$ in CC; `scscCommObj` for $n \ge 3$ and the even/odd parity-split `twoSCSCObj` for
    $n = 2$ in SCSC) with the gradient-hard instance (`lem_lowerboundG2cc_batch` / `scscGradObj`)
    via orthogonal direct-sum splitting ([`LowerBoundsDirectSum.lean`](Papers/arxiv_2405_16126/LowerBoundsDirectSum.lean)),
    plus `coordLinObj` in the large-$\varepsilon$ CC regime, forcing both $V$ and $\mathbb{E}[C]$
    lower bounds simultaneously on a single instance for all $n \ge 2$ under
    `Papers.arxiv_2405_16126.IsMeanSquaredSimilar` and $L \ge \sqrt{n}\delta/4$ (CC) /
    $L \ge \mu + \sqrt{n}\delta/2$ and $\delta \ge \sqrt{n}\mu$ (SCSC).
  - Lemma 15 (`Papers.arxiv_2405_16126.lem_coordinatebound2`),
    Lemma 2 (`Papers.arxiv_2405_16126.lem_lowerboundG2cc` in
    [`LowerBoundsCCRounds.lean`](Papers/arxiv_2405_16126/LowerBoundsCCRounds.lean), and
    `Papers.arxiv_2405_16126.lem_lowerboundG2cc_batch` in
    [`LowerBoundsCCGrad.lean`](Papers/arxiv_2405_16126/LowerBoundsCCGrad.lean)) adjust $\delta \to L$ and prove the exact
    $\Omega(n + L D^2/\varepsilon)$ local gradient lower bound.

### 7. Strongly-Convex-Strongly-Concave Lower Bounds (Theorem 6, Theorem 7, Lemma 18, Appendix F.2, Lemma 19)

- **Source location**: `main.tex:601–609` (Section 6.2, Theorems 6–7), `main.tex:1754–1759`
  (Appendix F.1, Lemma 18), and `main.tex:1769–1790` (Appendix F.2,
  anti-diagonal objective and Lemma 19) of `arXiv:2405.16126v1`.
- **Observations**:
  1. *Degeneracy at $L = \mu$*: When $L = \mu > 0$, any $L$-smooth $\mu$-strongly-monotone operator
     on a Hilbert space is necessarily affine, $F(z) = \mu z + F(0)$, so $z^* = -\mu^{-1} F(0)$ is
     recovered in a single query at $0$ (refuting an $\Omega(\log(1/\varepsilon))$ lower bound at
     $L = \mu$).
  2. *Exponent bound in Lemma 18 for large $\alpha$*: The estimate
     $q(\alpha)^{2M} \ge \exp(-16 M / (1 + \sqrt{1/\alpha + 1}))$ holds for $0 < \alpha \le 16$
     (i.e., $\delta \ge \sqrt{n}\,\mu$, proved in
     `Papers.arxiv_2405_16126.two_log_inv_tridiagDecayRate_le_appendixF`) and fails for large
     $\alpha$ (e.g., $\alpha = 100$).
  3. *Anti-diagonal matrix $\tilde{A}$ and $L/2$ scaling in Appendix F.2 (`main.tex:1769`)*: For
     $d \ge 3$, the anti-diagonal matrix $\tilde{A}$ maps $e_1 \in \mathcal{F}_1$ to
     $\tilde{A}^\top e_1 = e_d \notin \mathcal{F}_2$ (breaking Lemma 19), and
     adding $\frac{\mu}{2}(\|x\|^2 - \|y\|^2)$ to $\frac{L}{2} x^\top \tilde{A} y$ produces a
     Lipschitz constant exceeding $L$.
  4. *Small-similarity regime $\delta < \sqrt{n}\mu$ in Theorems 6–7*: When $\delta$ is small
     relative to $\mu$ and $n$ is large (violating $\delta \ge \sqrt{n}\mu$ even with $L \ge 2\mu$
     and $\delta \le L$), a deterministic full-batch Picard iteration performing $K_{\mathrm{loc}} =
     \Theta(\log(1/\delta))$ local contraction steps at node $0$ per outer round solves every
     $L$-smooth, convex-concave, $\mu$-SCSC, $\delta$-second-order-similar problem to
     $\varepsilon$-accuracy in $O((n + \log(1/\varepsilon)/\log(1/(4\delta))))$ communications and
     local gradients, beating any $c\,(n + \sqrt{n}\delta/\mu)\log(1/\varepsilon)$ or
     $c\,(n + (\sqrt{n}\delta + L)/\mu)\log(1/\varepsilon)$ lower bound as $\varepsilon \to 0^+$.
- **Verified counterexamples**:
  - `Papers.arxiv_2405_16126.erratum7a_L_eq_mu_affine_collapse`
    ([`ErrataSCSCCounterexamples.lean`](Papers/arxiv_2405_16126/ErrataSCSCCounterexamples.lean)): proves $F(z) = \mu z + F(0)$
    for every $\mu$-smooth $\mu$-strongly-monotone operator on any real inner product space.
  - `Papers.arxiv_2405_16126.erratum7b_appendixF_exponent_fails_large_alpha`
    ([`ErrataSCSCCounterexamples.lean`](Papers/arxiv_2405_16126/ErrataSCSCCounterexamples.lean)): proves
    $16 / (1 + \sqrt{1/100 + 1}) < 2 \log(1 / q(100))$ at $\alpha = 100$.
  - `Papers.arxiv_2405_16126.erratum7c_antidiag_breaks_zero_chain3_and_smoothness`
    ([`ErrataSCSCCounterexamples.lean`](Papers/arxiv_2405_16126/ErrataSCSCCounterexamples.lean)): proves at $d = 3$ that
    $\tilde{A}^\top e_0 \notin \mathcal{F}_2$ and that the $L/2$-scaled operator violates
    $L$-smoothness even when $L = 2\mu$.
  - `Papers.arxiv_2405_16126.erratum7d_scsc_lowerboundKscsc_fails_at_L_eq_mu` and
    `Papers.arxiv_2405_16126.erratum7e_scsc_lowerboundGG2scsc_fails_at_L_eq_mu`
    ([`ErrataLowerBounds.lean`](Papers/arxiv_2405_16126/ErrataLowerBounds.lean)): at $\mu = \delta = L = 1$ and $n = 3$,
    for every $d \ge 1$ and every $1$-smooth, convex-concave distributed objective whose average is
    $1$-SCSC, an explicit $1$-round DFO trace / `BatchDFOExecution` (`rounds = 1`, `comm = 3`,
    `grads = 3`) recovers $z^*$ exactly with $\|z - z^*\|^2 = 0 \le \varepsilon$.
  - `Papers.arxiv_2405_16126.erratum7f_scsc_small_delta_beats_n_log_inv_eps`
    ([`ErrataSCSCAlgorithm.lean`](Papers/arxiv_2405_16126/ErrataSCSCAlgorithm.lean)): for every $c > 0$, exhibits fixed
    $n \ge 2$, $\mu = 1$, $L = 2$, and $0 < \delta < 1/4$ ($2\mu \le L$, $\delta \le L$) such that
    every $L$-smooth, convex-concave, $\mu$-SCSC, $\delta$-second-order-similar problem admits a
    full-batch Picard `BatchDFOTrace` reaching $\mathbb{E}[\|z - z^*\|^2] \le \varepsilon$ with
    both total communication strictly below $c\,(n + \sqrt{n}\delta/\mu)\log(1/(16\varepsilon))$
    and expected local gradient calls strictly below
    $c\,(n + (\sqrt{n}\delta + L)/\mu)\log(1/(16\varepsilon))$ for all sufficiently small
    $\varepsilon > 0$.
- **Formalized remedy**: [`LowerBoundsSCSCRounds.lean`](Papers/arxiv_2405_16126/LowerBoundsSCSCRounds.lean),
  [`LowerBoundsSCSCComm.lean`](Papers/arxiv_2405_16126/LowerBoundsSCSCComm.lean), and
  [`LowerBoundsSCSCCombined.lean`](Papers/arxiv_2405_16126/LowerBoundsSCSCCombined.lean) prove Theorem 6
  (`Papers.arxiv_2405_16126.thm_lowerboundKscsc`, and randomized batch-DFO
  `Papers.arxiv_2405_16126.thm_lowerboundKscsc_batch`), Appendix F.2
  (Lemma 19 `Papers.arxiv_2405_16126.lem_zero_chain3`,
  Lemma 20 `Papers.arxiv_2405_16126.lem_lowerboundG2modified`,
  Lemma 16 `Papers.arxiv_2405_16126.lem_lowerboundG2scsc`, and randomized batch-DFO
  `Papers.arxiv_2405_16126.lem_lowerboundG2scsc_batch`), and Theorem 9
  (`Papers.arxiv_2405_16126.thm_lowerboundGscsc`) under
  $L \ge 2\mu$ using the upper-bidiagonal matrix $A$ with scaling $(L - \mu)/2$ (exact
  $L$-smoothness; `thm_lowerboundGscsc` additionally requires only $n\mu + \sqrt{n}\delta \le 63 L$
  with componentwise `IsSecondOrderSimilar`), while Lemma 18
  (`Papers.arxiv_2405_16126.lem_lower_scsc_001`) proves both the universal $2\sqrt{\alpha}$ bound
  for all $\alpha > 0$ and the exact Appendix F exponent under $\delta \ge \sqrt{n}\,\mu$
  (matching Note 7f).
