# IPM-LSTM: A Learning-Based Interior Point Method for Solving Nonlinear Programs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the mathematical theory, algorithms, and optimization formulations in *IPM-LSTM: A Learning-Based Interior Point Method for Solving Nonlinear Programs* (`arXiv:2410.15731`, `arXiv:2410.15731v1`).

## Formalization Notes

The notes below record mathematical statement discrepancies observed in the compiled source text of `arXiv:2410.15731` (`main.tex`, `arXiv:2410.15731v1`, dated `2024-10-21`), along with verified Lean counterexamples and amended formulations proved under standard Lean axioms.

---

### 1. Statement Discrepancy in Section 3.2 Proposition 1 and Appendix B Proof Step 3

- **Source location**: `main.tex` (`arXiv:2410.15731v1`), Section 3.2 (Proposition 1, lines 317–320) and Appendix B (Proof of Proposition 1, Step 3, eq. (28), line 915).
- **Note**:
  1. As stated in Section 3.2, Proposition 1 (lines 317–320) assumes only that the iterate sequence `(x^k, \lambda^k, z^k)` satisfies Section 3.2 Assumption 1 (eqs. (5)–(6), lines 301–310) and has a limit point `(x^*, \lambda^*, z^*)`, and concludes convergence `(x^k, \lambda^k, z^k) \to (x^*, \lambda^*, z^*)` with `F_0(x^*, \lambda^*, z^*) = 0`. In Bellavia's convergence theorem (*SIAM J. Optim.* 1998, cited as Bellavia (1998)), this conclusion depends essentially on the iterate update `w^{k+1} = w^k + \alpha^k y^k` with `\alpha^k \in (0, 1]`, the uniform forcing-term margin `\sigma^k + \eta^k \le \eta_{\max} < 1`, the sufficient-decrease condition `\|F_0(w^{k+1})\| \le (1 - \beta(1 - \hat{\eta}^k)) \|F_0(w^k)\|` (Appendix B, eq. (25)), and a mechanism preventing summable stepsizes `\sum \alpha^k < \infty` (such as Armijo/Bellavia backtracking acceptance).
  2. In Appendix B Step 3 (eq. (28), line 915), the backtracking termination inequality is printed as
     `1 - \hat{\eta}^k \ge \min(\alpha^k(1 - \sigma^k - \eta^k), \theta \delta / (\Gamma S))`,
     including the factor `\alpha^k` inside the first branch. Because `1 - \hat{\eta}^k = \alpha^k(1 - \sigma^k - \eta^k)` by Appendix B Step 1 (eq. (23), line 865), that displayed inequality is identically satisfied for every `\alpha^k > 0` and therefore does not bound `\alpha^k` away from zero or force `\sum_k (1 - \hat{\eta}^k) = \infty`. (The intended backtracking bound from Lemma 5.1 of Eisenstat–Walker 1994 is `1 - \hat{\eta}^k \ge \min(c_0 (1 - \sigma^k - \eta^k), \theta \delta (1 - \sigma^k - \eta^k) / ((1 + \eta_{\max}) S))`, equivalently `\alpha^k \ge \min(c_0, \theta \delta / ((1 + \eta_{\max}) S))`.)
- **Lean counterexample**:
  `Papers.arxiv_2410_15731.prop1_literal_counterexample` in `Papers/arxiv_2410_15731/InexactConvergence.lean` constructs a feasible `C^2` problem (`n = 1, m = 0`, `f(x) = x`) with strictly positive iterates `w^k = (3/4 + (1/4)(1/2)^k, 1)`, exact Newton steps `y^k`, stepsizes `\alpha^k \in (0, 1]` satisfying `w^{k+1} = w^k + \alpha^k y^k`, Assumption 1 (`InexactNewtonStep`, `\sigma = 1/2, \eta = 1/4`), Bellavia sufficient decrease (`BellaviaDecrease`, `\beta = 1/2`), and the literal line-915 inequality for all `c : \mathbb{R}`, yet `w^k \to w^* = (3/4, 1)` where `\|F_0(w^*)\| = 3/4 \ne 0`.
- **Amended theorems**:
  - `Papers.arxiv_2410_15731.prop1_repaired_of_divergent_stepsizes`: global convergence to a KKT point under the iterate update, `0 \le \sigma^k + \eta^k \le \eta_{\max} < 1`, `BellaviaDecrease`, and `\neg \mathrm{Summable}\ \alpha`.
  - `Papers.arxiv_2410_15731.prop1_repaired_backtracking` and `prop1_repaired_backtracking_of_mapClusterPt` derive `\alpha^k \ge \min(c_0, \theta \delta / ((1 + \eta_{\max}) S))` eventually and convergence to a KKT point under an explicit backtracking termination hypothesis `hbt` carrying a positive trial-step floor `c_0 > 0` (abstracting Appendix B Step 2's appeal to Bellavia (1998) Theorem 3.2, whose update rule (11) is omitted from `main.tex`).
  - `Papers.arxiv_2410_15731.fin2_inexactConvergence_witness`: instantiates `prop1_repaired_of_divergent_stepsizes` on the `n = 2, m = 1` problem `fin2ClassicNLP`.

---

### 2. Typographical Discrepancy in Appendix A Initial Primal Point Formula

- **Source location**: `main.tex` (`arXiv:2410.15731v1`), Appendix A (Implementation Details, eq. (16), lines 801–809).
- **Note**:
  For general bounded NLPs (Appendix A, eq. (9), lines 717–729) with lower/upper variable bounds `x_i^L, x_i^U`, the displayed formula for the initial primal variable `x` (eq. (16), lines 802–809) uses the dual multiplier vectors `z_i^L, z_i^U` (initialized to `1` on line 801) in place of the primal bounds `x_i^L, x_i^U`:
  `x_i = z_i^L + 1` for `i \in I^L \setminus I^U`, `z_i^U - 1` for `i \in I^U \setminus I^L`, `(z_i^L + z_i^U)/2` for `i \in I^L \cap I^U`, and `0` otherwise. With `z^L = z^U = 1`, this evaluates identically to `2`, `0`, `1`, `0` independent of `x_i^L` and `x_i^U`, so it can violate the variable bounds `x_i^L \le x_i \le x_i^U`.
- **Lean counterexample**:
  `Papers.arxiv_2410_15731.literalInitPrimal_violates_bounds_witness` in `Papers/arxiv_2410_15731/BoundedNLP.lean` constructs a feasible `C^2` bounded NLP (`n = 1`, `f(x) = x^2`, `x_0^L = 10`, `I^U = \emptyset`) on which the literal formula `BoundedNLP.literalInitPrimal` evaluated at `z^L = 1` yields `x_0 = 2 < 10 = x_0^L`.
- **Formalized statement**:
  `Papers.arxiv_2410_15731.BoundedNLP.repairedInitPrimal` and `BoundedNLP.repairedInitPoint` replace `z_i^L, z_i^U` with `x_i^L, x_i^U` (`x_i^L + 1`, `x_i^U - 1`, `(x_i^L + x_i^U)/2`, `0`), and `BoundedNLP.repairedInitPrimal_strictInterior` / `BoundedNLP.repairedInitPoint_strictInterior` prove strict interior box feasibility (`x_i^L < x_i < x_i^U`) whenever `x_i^L < x_i^U` on two-sided bounded coordinates.

## Source & Attribution

- **Title**: *IPM-LSTM: A Learning-Based Interior Point Method for Solving Nonlinear Programs*
- **Author(s)**: Xi Gao, Jinxin Xiong, Akang Wang, Qihong Duan, Jiang Xue, Qingjiang Shi
- **Copyright**: Copyright © 2024 Xi Gao, Jinxin Xiong, Akang Wang, Qihong Duan, Jiang Xue, Qingjiang Shi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.15731 (`arXiv:2410.15731`, `arXiv:2410.15731v1`, dated `2024-10-21`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Verification

- **Axiom profile**: Every definition and theorem in `Papers.arxiv_2410_15731` is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero custom axioms, and zero external pillar postulates.
- **Formalized scope**:
  - **Section 3.1 & Section 3.2 (eq. (4))**: standard-form NLPs (`ClassicNLP`), Euclidean primal-dual space (`KKTVec`), perturbed KKT conditions and exact KKT correspondence (`ClassicNLP.kktResidual`, `isPerturbedKKT_zero_iff_isKKTPoint`), centrality bounds, exact Fréchet differentiability of `kktResidual` (`hasFDerivAt_kktResidual`), exact Newton–least-squares equivalence (`isExactNewtonStep_tfae_of_isUnit`), and `[0, 1]`-capped damped fraction-to-boundary steps (`classicStepToBoundary`, `ClassicIPMFractionStep`, `classicStepToBoundary_eq_sSup`, `classicIPMFractionStep_stepSize_bounds`).
  - **Section 3.2 (Assumption 1, Proposition 1) & Appendix B (Proof of Proposition 1)**: exact forcing-term and Bellavia sufficient-decrease analysis (`InexactNewtonStep`, `BellaviaDecrease`), an explicit counterexample (`prop1_literal_counterexample`) showing why the literal wording of Proposition 1 and eq. (28) (line 915) fails without line-search/non-summability hypotheses, and two sharp repaired convergence theorems (`prop1_repaired_of_divergent_stepsizes`, `prop1_repaired_backtracking`) with a joint `n = 2, m = 1` witness (`fin2_inexactConvergence_witness`).
  - **Sections 3.3–3.4 & Appendix C.5.3**: coordinate-wise LSTM optimizer (`CoordWiseLstmOptimizer`) with dimension-independent parameter count `hidDim * (4 * hidDim + 13) + 1`, bounded hidden states, `ContDiff ℝ ⊤` smoothness, self-supervised training loss (`instanceTrainingLoss`, `trainingLoss`), symmetric Ruiz preconditioning of the normal equations (`ClassicNLP.normalGram`, `l2CondNumber_diagEquilibrate_normalGram_le_symmRuizSeq`), two-stage `[0, 1]`-capped fraction-to-boundary positivity and warm-start guarantees (`stageOneStep_stepSize_bounds`, `stageOneRun_pos`, `stageTwo_warmStart_pos`), and steepest-descent conditioning bounds (`(1 - 2 / (κ(J)^2 + 1))^2`).
  - **Section 4.2 & Appendix C.1–C.4**: problem families and convexity/Hessian properties for convex/non-convex QPs (`QPInstance`), convex QCQPs (`QCQPInstance`), and non-convex sinusoidal programs (`SinProgramInstance`), with concrete `Fin 2` non-degenerate witnesses.
  - **Appendix A (Implementation Details)**: general bounded NLPs (`BoundedNLP`) with optional `±∞` box bounds, 6-block KKT residual and Fréchet-derivative Jacobian, fraction-to-boundary step lengths, and both the bound-violating literal initial-point witness (`literalInitPrimal_violates_bounds_witness`) and repaired strict-interior initialization (`repairedInitPoint_strictInterior`).
- **Outside deductive scope**: Empirical benchmark experiments (Tables 1–8) and PyTorch/IPOPT/OSQP runtime and training plots in Section 4 and Appendix C are empirical evaluations outside deductive formalization. Architectural diagrams (`IPM-LSTM.jpg` and `LSTM.jpg`, not bundled in the LaTeX source archive) are modeled functionally via `CoordWiseLstmOptimizer` and `stageOneRun` / `stageTwo_warmStart_pos`.

## Section-to-Module Mapping

| Source section / items (`main.tex`) | Module | Key declarations |
|:--- |:--- |:--- |
| §3.1 (eqs. (1)–(3), Algorithm 1), §3.2 (eq. (4)) | `Papers/arxiv_2410_15731/ClassicIPM.lean` | `ClassicNLP`, `KKTVec`, `ClassicNLP.kktResidual`, `ClassicNLP.kktJacobian`, `ClassicNLP.hasFDerivAt_kktResidual`, `ClassicNLP.isExactNewtonStep_tfae_of_isUnit`, `classicStepToBoundary`, `ClassicIPMFractionStep`, `classicIPMFractionStep_stepSize_bounds`, `fin2_classicNLP_newton_leastSquares_witness` |
| §3.2 (Assumption 1, eqs. (5)–(6), Proposition 1), App. B (Proof of Proposition 1, eqs. (22)–(29)) | `Papers/arxiv_2410_15731/InexactConvergence.lean` | `InexactNewtonStep`, `BellaviaDecrease`, `prop1_literal_counterexample`, `kktResidual_zero_linearization_of_isC2`, `prop1_repaired_of_divergent_stepsizes`, `prop1_repaired_backtracking`, `fin2_inexactConvergence_witness` |
| §3.3 (eq. (7), training loss, Ruiz preconditioning), §3.4 (Two-Stage Framework), App. C.5.3 (eqs. (31)–(32)) | `Papers/arxiv_2410_15731/IPMLSTM.lean` | `phiGrad`, `CoordWiseLstmOptimizer`, `instanceTrainingLoss`, `trainingLoss`, `ClassicNLP.normalGram`, `ClassicNLP.l2CondNumber_diagEquilibrate_normalGram_le_sq`, `stageOneStep`, `stageOneStep_stepSize_bounds`, `stageOneRun`, `stageTwo_warmStart_pos`, `quadLeastSquaresObj_classicNewton_steepestDescent_le`, `fin2_ipmLstm_witness` |
| §4.2, App. C.1–C.4 (eqs. (8), (30), convex QCQPs, non-convex QPs, simple non-convex programs) | `Papers/arxiv_2410_15731/Benchmarks.lean` | `QPInstance`, `QCQPInstance`, `SinProgramInstance`, `convexQPWitness`, `nonconvexQPWitness`, `convexQCQPWitness`, `simpleNonconvexWitness` |
| App. A (eqs. (9)–(21): general bounded NLP, perturbed KKT system, 6×6 Jacobian, initial points, step lengths) | `Papers/arxiv_2410_15731/BoundedNLP.lean` | `BoundedNLP`, `BoundedKKTPoint`, `BoundedNLP.boundedKKTResidual`, `BoundedNLP.hasFDerivAt_boundedKKTResidual`, `literalInitPrimal_violates_bounds_witness`, `BoundedNLP.repairedInitPrimal_strictInterior`, `BoundedNLP.boundedStepLength`, `benchmarkBoundedNLP_stepLength_witness` |

## Source Notes

Two statement discrepancies in the compiled source `arXiv:2410.15731v1` are documented—with explicit Lean counterexamples on genuine instances and sharp amended theorems—in `## Formalization Notes`.
