# Formalization of `arXiv:2408.15193`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All items below concern the compiled LaTeX source of `arXiv:2408.15193v3` (submitted 2024-08-27, updated 2024-10-02). Each substantive mathematical discrepancy is accompanied by a compiling Lean counterexample and an amended statement under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Proposition 3(a): Non-Convexity of $`\mathcal{G}`$ in the Constraint-Tuple Variable (`Problem_Setup.tex`, lines 96–109)

- **Compiled source**: Proposition 3(a) (`Problem_Setup.tex`, lines 102–103) states that if $`\mathcal{A}`$ is convex, then the relaxed value function $`\mathcal{G}(\bar{d})`$ of the relaxed minimization problem (`Problem_Setup.tex`, line 87) is convex on $`\overline{\mathsf{C}} = (\mathcal{A} \times K)^{\overline{N}}`$.
- **Note**: For a fixed decision $`X`$, the quadratic-form constraints $`v_j^\top X v_j \ge 0`$ are not jointly convex in $`(X, \bar{d})`$ because $`v_j`$ enters quadratically (even though $`\mathcal{G}`$ is convex in the right-hand side $`b`$). As a result, $`\mathcal{G}`$ need not be convex in $`\bar{d} = ((A^j, v_j))_{j=1}^{\overline{N}}`$.
- **Counterexample (`SISDP/RegularityAndErrata.lean`)**: `not_convexOn_relaxedValueReal_prop_regularity_a` constructs $`n = 2`$, $`\mathcal{A} = \mathrm{closedBall}(0, 2)`$ (compact and convex), $`b = 1`$, $`C = \mathrm{diag}(-1, 0)`$ satisfying uniform strict feasibility (`isStrictlyFeasible_counterexampleIndexSet`), and two tuples `convPlusTuple, convMinusTuple ∈ sampledConstraintSet 2 𝒜` with `relaxedValueReal 2 C 1 convPlusTuple ≤ -4/3` and `relaxedValueReal 2 C 1 convMinusTuple ≤ -4/3`, whose midpoint `convMidTuple` satisfies `relaxedValueReal 2 C 1 convMidTuple = -1`.
- **Formalized statement**: `convexOn_relaxedValueRhs` establishes convexity of the finite-SDP value `relaxedValueRhs` with respect to the right-hand-side vector `rhs : Fin (nBar n) → ℝ` for fixed constraint parameters.

### 2. Proposition 3(b): Failure of Upper Semicontinuity of $`\mathcal{G}`$ Without Tuple Strict Feasibility (`Problem_Setup.tex`, lines 96–109)

- **Compiled source**: Proposition 3(b) (`Problem_Setup.tex`, lines 104–108) asserts that $`\mathcal{G}`$ is upper semicontinuous on $`\overline{\mathsf{C}}`$ under Assumption 1 alone (which requires nonemptiness of $`\overline{F}(\bar{d})`$ for some tuple $`\bar{d}`$).
- **Note**: Even under uniform strict feasibility of $`\mathcal{A}`$ (`IsStrictlyFeasible`, hence Assumption 1), a limit tuple $`d_0`$ can include $`v_j = 0`$, where $`0^\top X 0 \ge 0`$ becomes vacuous while nearby tuples with $`v_j \neq 0`$ enforce $`e_1^\top X e_1 \ge 0`$. Consequently, the feasible-set correspondence can fail to be lower hemicontinuous at $`d_0`$ (so $`\mathcal{G}`$ need not be upper semicontinuous everywhere on $`\overline{\mathsf{C}}`$). Note also that Theorem 4 (`value_func_equality`) holds directly via Sion's minimax theorem / conic separation without invoking upper semicontinuity of $`\mathcal{G}`$.
- **Counterexample (`SISDP/RegularityAndErrata.lean`)**: `not_usc_relaxedValueReal_prop_regularity_b` exhibits $`C = \mathrm{diag}(1, 0)`$ and a convergent sequence `uscSeq k → uscLim` in `sampledConstraintSet 2 (closedBall 0 2)` ($`v_{\mathrm{seq}}(k) = (1/(2(k+1)), 0) \to 0`$) such that `relaxedValueReal 2 C 1 (uscSeq k) = 0` for every `k : ℕ` while `relaxedValueReal 2 C 1 uscLim = -1`.
- **Formalized statement**: `eventually_relaxedValue_lt_of_strictTuple` proves upper semicontinuity at any tuple $`d_0`$ admitting a strictly feasible matrix `Xbar` (`inner ℝ (d_0 j).1 Xbar < b` and `0 < v_j^\top Xbar v_j` for all `j`).

### 3. Block Layout of the Covariance LMIs (`Main_Results.tex`, lines 90–105)

- **Compiled source**:
  1. The covariance update LMI (`Main_Results.tex`, lines 90–97) displays a $`4 \times 4`$ block matrix placing $`\bar{A}_t^\top`$ in row 2, column 1 (so $`(1, 2)`$ is $`\bar{A}_t`$ instead of $`\bar{A}_t \Sigma_t^x`$, while $`(2, 2)`$ is $`\Sigma_t^x`$) and summing the $`q`$ noise terms $`\sum_{j=1}^q \sigma_{w,j}^{1/2} \bar{C}_{j,t}`$ and $`\sum_{j=1}^q \sigma_{w,j}^{1/2} \bar{d}_{j,t}`$ into single diagonal blocks of size $`\Sigma_t^x`$.
  2. The initial covariance LMI (`Main_Results.tex`, lines 100–105) leaves the index $`j`$ unstacked in a $`2 \times 2`$ block matrix with off-diagonal $`\sigma_{w,j}^{1/2} \bar{d}_{j,0}`$ and $`(2, 2)`$ block $`I_d`$.
- **Note**: Because the cross-terms between distinct channels $`j \neq j'`$ do not vanish when summing inside a single block (and $`\bar{A}_t \neq \bar{A}_t \Sigma_t^x`$ unless $`\Sigma_t^x = I_d`$), the Schur complement of the literal block matrix does not match the covariance update (`Main_Results.tex`, line 86) when $`q \ge 2`$ (or $`\Sigma_t^x \neq I_d`$).
- **Counterexamples (`DRMPC/CovarianceLMI.lean`)**:
  - `literal_covUpdateLMI_not_equiv_cov_update` exhibits a $`d = 1, m = 1, q = 2`$ system ($`A = 1, B = 0, C_0 = 1, C_1 = -1, D = 0, \sigma_w = (1, 1), \Sigma_t^x = 2, \Sigma_{t+1}^x = 2`$) where `literalCovUpdateLMI1D` is positive definite (as $`\sqrt{1} C_0 S_x + \sqrt{1} C_1 S_x = 0`$), whereas the true covariance update yields $`6 > 2`$.
  - `literal_covInitLMI_not_equiv_cov_init` exhibits a $`d = 1, m = 1, q = 2`$ system ($`C_0 = 0, C_1 = 1, x_0 = 1, \sigma_w = (1, 1), S_1 = 1/2`$) where the single-channel $`j = 0`$ block LMI is positive definite even though $`S_1 - \sum_{j=1}^q \sigma_{w,j} \bar{d}_{j,0} \bar{d}_{j,0}^\top = -1/2 < 0`$.
- **Formalized statement**: `covUpdateLMI` (`posDef_covUpdateLMI_iff`) uses $`(1, 2)`$ block $`\bar{A}_t \Sigma_t^x = A \Sigma_t^x + B U_t`$ and stacks $`q`$ independent blocks $`\sqrt{\sigma_{w,j}} \bar{C}_{j,t}`$ (against $`\Sigma_t^x`$) and $`\sqrt{\sigma_{w,j}} \bar{d}_{j,t}`$ (against $`1`$), while `covInitLMI` (`posDef_covInitLMI_iff`) stacks $`[\sqrt{\sigma_{w,j}} (C_j x_0 + D_j u_0)]_{j=1}^q`$ against $`I_q`$.

### 4. Stage Index Range in the Stage Constraints (`Main_Results.tex`, lines 133–143)

- **Compiled source**: The chance/expectation constraints (`Main_Results.tex`, line 19) impose the state-action and state-only constraints for $`t = 0, \ldots, N - 1`$, whereas the stage state-action LMI constraint (`Main_Results.tex`, line 139) writes $`t = 1, \ldots, N - 1`$ (omitting $`t = 0`$) and the stage state-only LMI constraint (`Main_Results.tex`, line 143) writes $`t = 1, \ldots, N`$.
- **Note**: Omitting $`t = 0`$ in these stage constraints permits a candidate SI-SDP decision to violate the $`t = 0`$ constraint.
- **Counterexample (`DRMPC/CorollaryAndTightness.lean`)**: `const2_const3_omitting_t0_not_sound` constructs a $`d = 1, m = 1, q = 1, N = 2`$ multiplicative-noise system ($`A = 1/4, B = 1, C_0 = 1/4, D_0 = 0, \hat{\sigma}_w = 1, \gamma = 1, x_0 = 2`$, unit quadratic constraints) whose decision $`\eta`$ satisfies every structural, covariance, moment, $`t = 1`$ stage, and terminal constraint, while `η.toPolicy` violates the $`t = 0`$ constraint ($`x_0^2 = 4 > 1`$) and hence fails `IsDRMPCFeasible`.
- **Formalized statement**: `IsDRMPCStructFeasible` enforces both stage constraints over all `t : Fin N` ($`t = 0, \ldots, N - 1`$), matching `Main_Results.tex` line 19 and proving soundness in `drmpcSISDP_sound`.

### 5. Minor Typographical Notes Normalized Quietly in the Formalization

- In the relaxed feasibility set (`Problem_Setup.tex`, line 80), $`X_i^j`$ carries a stray superscript $`j`$ and the quantifier text writes $`d_1, \ldots, d_{\overline{N}} \in \overline{\mathsf{C}}`$ instead of $`j = 1, \ldots, \overline{N}`$; the formalization uses the shared decision `X` and `j : Fin (nBar n)`.
- In the state covariance recursion (`Main_Results.tex`, line 86), the inline label writes $`\Sigma_{t+1}^x := \mathsf{E}_{\bar{x}}[x_{t+1}]`$ instead of the state covariance $`\mathrm{Cov}(x_{t+1})`$ and sums over $`i = 1..q`$ while indexing summands by $`j`$; formalized using `vecCov` and `j : Fin q`.
- In the DRMPC SI-SDP and its relaxation (`Main_Results.tex`, lines 165 and 180), the terminal constraint writes $`\mathrm{tr}(\mathbb{M}_F P_N)`$ while the moment LMI (`Main_Results.tex`, line 128) defines $`P_N^x`$ ($`d \times d`$) ; formalized as $`\mathrm{tr}(M_F P_N^x)`$. Also $`M`$ in line 165 denotes $`\mathrm{diag}(Q, R)`$ (`Matrix.fromBlocks obj.Q 0 0 obj.R`).

## Source & Attribution

- **Title**: *Data-driven distributionally robust MPC for systems with multiplicative noise: A semi-infinite semi-definite programming approach*
- **Author(s)**: Souvik Das, Siddhartha Ganguly, Ashwin Aravind, Debasish Chatterjee
- **Copyright**: Copyright © 2024 Souvik Das, Siddhartha Ganguly, Ashwin Aravind, Debasish Chatterjee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.15193 (`arXiv:2408.15193v3`); arXiv math.OC (2024, submitted 2024-08-27, updated 2024-10-02)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

This directory provides a complete, `sorry`-free Lean 4 formalization of the mathematical definitions, lemmas, propositions, theorems, corollaries, algorithms, and numerical benchmark data from `arXiv:2408.15193` inside `namespace Papers.arxiv_2408_15193`, verified strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms.

### Scope & Repairs

- All definitions and theorems are stated on canonical `Mathlib` and `PaperLib` carriers: `Matrix.SymmFrobenius`, `ProperCone.psdCone`, `Matrix.PosSemidef`/`PosDef`, `MeasureTheory.Measure.infinitePi`, `ProbabilityTheory.iIndepFun`, and `EReal`.
- Extended-real (`EReal`) objective infima allow $`y^* = -\infty`$ without truncation, while real-valued variants (`value_func_equality_real`, `cor_value_func_equality_real`) connect finite optima to `.toReal`.
- Several mathematical discrepancies in the compiled source are documented with Lean counterexamples and amended formulations in `## Formalization Notes` (Proposition 3(a)/(b), the block layouts of the covariance LMIs, and the $`t = 0`$ index omission in the stage constraints).

## Section-to-Module Mapping

| Source section | Lean module | Main formalized content |
|:--- |:--- |:--- |
| Section 2 (`Problem_Setup.tex`) | [`SISDP/Problem.lean`](Papers/arxiv_2408_15193/SISDP/Problem.lean) | SI-SDP formulations, `nBar`, `unitBall`, `admissibleSet`, `IsStrictlyFeasible`, `relaxedFeasibleSet`, `relaxedValue`, `SlaterTupleAssumption` |
| Section 2.1, Proposition 3 (`Problem_Setup.tex`) | [`SISDP/RegularityAndErrata.lean`](Papers/arxiv_2408_15193/SISDP/RegularityAndErrata.lean) | Counterexamples `not_convexOn_relaxedValueReal_prop_regularity_a` and `not_usc_relaxedValueReal_prop_regularity_b`; repaired `convexOn_relaxedValueRhs` and `eventually_relaxedValue_lt_of_strictTuple` |
| Section 2.1, Theorem 4 (`Problem_Setup.tex`) | [`SISDP/ValueEquality.lean`](Papers/arxiv_2408_15193/SISDP/ValueEquality.lean) | Exact relaxation theorem `value_func_equality`, `value_func_equality_real`, and `Fin 2` witness `fin2_sisdp_value_equality_witness` |
| Section 3.1 (`Main_Results.tex`) | [`DRMPC/StochasticSystem.lean`](Papers/arxiv_2408_15193/DRMPC/StochasticSystem.lean) | Multiplicative-noise rollout `closedLoopStateTraj`, `AffineDeviationPolicy`, mean/covariance recursions `meanState_succ_eq`, `covState_succ_eq`, baseline SOCP |
| Section 3.1–3.2 (`Main_Results.tex`) | [`DRMPC/CovarianceLMI.lean`](Papers/arxiv_2408_15193/DRMPC/CovarianceLMI.lean) | `AmbiguitySet`, `RealizableEmpiricalCovSet`, `AssumptionABST`, `covUpdateLMI`, `covInitLMI`, `stageMomentLMI`, `terminalMomentLMI`, counterexamples for literal covariance LMIs |
| Section 3.1–3.2 (`Main_Results.tex`) | [`DRMPC/DRMPCProblem.lean`](Papers/arxiv_2408_15193/DRMPC/DRMPCProblem.lean) | `DRMPCNoiseModel`, `IsDRMPCFeasible`, `drmpcOptVal`, `DRMPCDecision`, `IsDRMPCSISDPFeasible`, `drmpcSISDPValue`, `drmpcRelaxedValue`, weak duality |
| Section 3.2 (`Main_Results.tex`) | [`DRMPC/Soundness.lean`](Papers/arxiv_2408_15193/DRMPC/Soundness.lean) | `detStateMean`, `trueStateCov`, `cov_loewner_dominance_of_covLMIFeasible`, soundness `drmpcSISDP_sound` and `drmpcOptVal_le_drmpcSISDPValue` |
| Section 3.2, Corollary 1 (`Main_Results.tex`) | [`DRMPC/CorollaryAndTightness.lean`](Papers/arxiv_2408_15193/DRMPC/CorollaryAndTightness.lean) | `cor_value_func_equality`, `cor_value_func_equality_real`, epigraph equivalence, `worstCaseNoiseModel`, `exists_drmpcSISDP_tight_approx`, `t = 0` counterexample `const2_const3_omitting_t0_not_sound` |
| Sections 2.2 & 3.3 (`Problem_Setup.tex`, `Main_Results.tex`) | [`DRMPC/Algorithms.lean`](Papers/arxiv_2408_15193/DRMPC/Algorithms.lean) | `SamplingAlgState`/`samplingAlgRun`, Algorithm 1 (`sisdpAlgRun`), Algorithm 2 (`drmpcAlgRun`), Remark 3 specialization |
| Section 4 (`Numerics.tex`) | [`DRMPC/NumericalExample.lean`](Papers/arxiv_2408_15193/DRMPC/NumericalExample.lean) | Concrete `2 × 2` benchmark (`numDyn`, `numObj`, `numMF`, `numX0`), matrix definiteness, joint non-vacuity witness `num_benchmark_joint_nonvacuity` |
| Package root | [`../arxiv-2408.15193.lean`](Papers/arxiv_2408_15193/) | Top-level module re-exporting all submodules |
