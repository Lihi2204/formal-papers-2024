# Formalization of *Local Approximation of Secrecy Capacity* (`arXiv:2403.13345v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the paper by Emmanouil M. Athanasakos, Nicholas Kalouptsidis, and
Hariprasad Manjunath.

## Formalization Notes

All references below are to the compiled LaTeX source
`manath_LIC.tex` of `arXiv:2403.13345v1` (*Local Approximation
of Secrecy Capacity*). All items below do not hold as stated under the preprint's
standing assumptions, and each is accompanied by a compiling counterexample on genuine channel and
distribution carriers together with the sharp amended result formalized in
`Papers.arxiv_2403_13345`.

### 1. Boundedness and positivity of the dual function (Section IV, line 636)

- **Compiled statement**: *"Note that the dual function $\mathcal{G}(\nu,\rho,\pmb\xi,\pmb\mu) =
  \inf_{L_u}\mathcal{L}$ is finite and positive, i.e., $0 < \mathcal{G} < \infty$, provided that
  $K \succeq 0$."* (`manath_LIC.tex:636`).
- **Note**: Both inequalities fail under $K(\nu, \rho) \succeq 0$:
  1. **Sign (`0 < \mathcal{G}`)**: Evaluating Eq. (18) at $L = 0$ yields
     $\mathcal{L}(0, \nu, \rho, \pmb\xi, \pmb\mu) = -\nu\Theta - \rho R \le 0$ whenever $R, \Theta,
     \nu, \rho \ge 0$ (`qcqpLagrangian_zero`, `qcqpDualFunction_nonpos_of_nonneg`). Thus
     $\mathcal{G} \le 0$ whenever the dual multipliers and thresholds are nonnegative.
  2. **Boundedness below (`\mathcal{G} > -\infty`)**: Because $\mathcal{L}$ retains linear inner
     products $\sum_u \langle \xi(u)\sqrt{P_X} + P_U(u)\pmb\mu, L_u\rangle$, the condition
     $K(\nu, \rho) \succeq 0$ alone does not prevent $\mathcal{L}$ from diverging to $-\infty$
     along directions in $\ker K(\nu, \rho)$ (`not_bddBelow_qcqpLagrangian_of_ker`,
     `not_bddBelow_qcqpLagrangian_of_zero_kMatrix`).
- **Lean counterexample**: `exists_wiretap_posSemidef_kMatrix_not_bddBelow` in
  [`LagrangianCounterexamples.lean`](Papers/arxiv_2403_13345/LagrangianCounterexamples.lean) constructs a strictly positive
  physically degraded 3-ary wiretap channel with $R = 1/2$, $\Theta = 1/4$, $(\nu, \rho) = (0, 1)$
  such that $K(0, 1) \succeq 0$ and $K(0, 1) \ne 0$, yet $\mathcal{L}$ is unbounded below for
  $(\xi \equiv 1, \mu = 0)$ and $\mathcal{G}(0, 1, 0, 0) = -1/2 < 0$.
- **Formalization**: In `LagrangianDuality.lean`, `isDualDomain_zero_of_posSemidef` proves that
  $K(\nu, \rho) \succeq 0$ with $\nu, \rho \ge 0$ guarantees finiteness at $(\pmb\xi, \pmb\mu) =
  (0, 0)$ with value $\mathcal{G}(\nu, \rho, 0, 0) = -\nu\Theta - \rho R \le 0$, and
  `dualOptimal_eq_20_21` shows that every dual optimum automatically satisfies Eqs. (20)–(21) so
  the linear terms vanish at primal-feasible perturbations.

### 2. Unqualified nullspace condition $K(\nu^\star, \rho^\star) L^\star_u = 0$ (Theorem 1, Eq. (22))

- **Compiled statement**: Theorem 1 (, `manath_LIC.tex:637-644`) states that for
  any primal optimal $L^\star_u$ and dual optimal $(\nu^\star, \rho^\star, \pmb\xi^\star,
  \pmb\mu^\star)$, Eq. (22) (, `manath_LIC.tex:641`) holds:
  $K(\nu^\star, \rho^\star) L^\star_u = 0$ for all $u \in \mathcal{U}$.
- **Note**: Two conditions are required for Eq. (22) to follow:
  1. **Zero duality gap / KKT stationarity**: Problem (17) is non-convex (minimizing $-L_u^\top V
     L_u$ subject to upper bounds on quadratic forms and linear orthogonality constraints). In the
     dual problem, $K(\nu, \rho) \succeq 0$ restricts the spectrum even in the $\sqrt{P_X}$
     direction orthogonal to all primal-feasible $L_u$, so a strict duality gap can exist; when it
     does, primal and dual optima do not form a saddle point of $\mathcal{L}$, and $K(\nu^\star,
     \rho^\star)$ can be strictly positive definite on the orthogonal subspace $\{L: \sqrt{P_X}^\top
     L = 0\}$.
  2. **Strict positivity $P_U(u) > 0$**: If $P_U(u) = 0$ at some $u \in \mathcal{U}$, then $L_u$
     drops out of the objective and quadratic constraints of (17), and Eq. (27) (,
     `manath_LIC.tex:923`) simplifies to $\xi^\star(u)\sqrt{P_X} = 0$, placing no restriction on
     $K(\nu^\star, \rho^\star) L^\star_u$.
- **Lean counterexamples**:
  - `exists_degraded_wiretap_primal_dual_optimal_kMatrix_mulVec_ne_zero` in
    [`LagrangianCounterexamples.lean`](Papers/arxiv_2403_13345/LagrangianCounterexamples.lean) constructs a strictly
    positive 3-ary physically degraded wiretap channel ($P_X, P_U, P_Y, P_Z > 0$, $0 < \Theta =
    1/4 < R = 1/2$) admitting primal and dual optima in which *every* dual optimum satisfies
    $K(\nu^\star, \rho^\star) L^\star_0 \ne 0$ due to a strict duality gap ($-\tfrac{1}{8}$ vs
    $-\tfrac{481}{1600}$).
  - `exists_zero_gap_zero_weight_kMatrix_mulVec_ne_zero` in
    [`LagrangianCounterexamples.lean`](Papers/arxiv_2403_13345/LagrangianCounterexamples.lean) constructs a 3-ary degraded
    wiretap instance achieving zero duality gap with $P_U(2) = 0$ where
    $K(\nu^\star, \rho^\star) L^\star_2 \ne 0$.
- **Formalization**: In `LagrangianDuality.lean`, `dualOptimal_eq_20_21` establishes Eqs. (20)–(21)
  unconditionally; `primal_dual_zero_gap_optimality` establishes the weighted nullspace relation
  $P_U(u)\, K(\nu^\star, \rho^\star) L^\star_u = 0$ under zero duality gap; and
  `primal_dual_zero_gap_optimality_pos` / `primal_dual_zero_gap_optimality_dtm` recover Eq. (22)
  ($K(\nu^\star, \rho^\star) L^\star_u = 0$ for all $u$) when additionally `IsStrictlyPositivePMF
  pU` holds (with `kkt_optimality_conditions` and `kkt_optimality_conditions_pos` proving the
  same under `IsKKTStationary`).

### 3. Rate-active KKT multipliers and strong duality for the BSWC (Section IV.A, line 727)

- **Compiled statement**: In the rate-active BSWC regime (`manath_LIC.tex:727`), the preprint
  states: *"Finally, for the case in which only the rate constraint is active it follows that
  $\nu = 0$, $\rho = \lambda_V$, with $\lambda_V \ge 1$ and $R \ge \frac{\Theta}{\lambda_\Lambda}$.
  Therefore $\lambda_\Lambda \le \frac{\Theta}{R}$ and the approximated secrecy capacity becomes:
  $\sum_u P_U(u) L_u^\top V L_u = R\lambda_V$."*
- **Note**: Three distinct issues arise in the KKT argument at line 727:
  1. **Inequality direction**: $R \ge \Theta / \lambda_\Lambda$ rearranges to $\Theta / R \le
     \lambda_\Lambda$, the opposite of $\lambda_\Lambda \le \Theta / R$. Rate-constraint dominance
     requires $R \le \Theta / \lambda_\Lambda$, i.e., $\lambda_\Lambda \le \Theta / R$.
  2. **Infeasibility of $(\nu, \rho) = (0, \lambda_V)$**: Since $\lambda_V = (1 - 2p)^2$, one has
     $\lambda_V < 1$ for every interior crossover probability $p \in (0, 1)$ (`bscGramEigenval_lt_one`).
     Because $K(\nu, \rho) \succeq 0 \iff \nu + \rho \ge 1 \land \nu\lambda_\Lambda + \rho \ge
     \lambda_V$ (`posSemidef_kMatrix_bsc_iff`), the multiplier pair $(0, \lambda_V)$ violates
     $\nu + \rho \ge 1$ and never belongs to `IsDualDomain` (`not_isDualDomain_bsc_rateMultiplier`).
  3. **Strict duality gap**: Whenever $p \in (0, 1)$ and $\lambda_\Lambda < \Theta / R < 1$ (which
     includes all Figure 2 parameters $q = 0.45$, $\delta = \Theta / R = 0.085$, $\varepsilon =
     10^{-3}$), the unconstrained Lagrangian exhibits a strict duality gap of at least
     $\frac{2R}{\varepsilon^2} \frac{(\delta - \lambda_\Lambda)(1 - \lambda_V)}{1 - \lambda_\Lambda}
     > 0$.
  (In addition, line 684 asserts that the BSC DTMs $B_{Y|X}, B_{Z|X}$ are non-negative definite;
  `posSemidef_divergenceTransferMatrix_bsc_iff` shows $B_{Y|X} \succeq 0 \iff p \le 1/2$, whereas
  the Gram matrices $V, \Lambda$ are PSD for all $p, q \in [0, 1]$.)
- **Lean counterexamples**: `not_isDualDomain_bsc_rateMultiplier`,
  `bsc_rateActive_strict_duality_gap`, and `fig2_bsc_rateActive_strict_duality_gap` in
  [`BinarySymmetricExactCapacity.lean`](Papers/arxiv_2403_13345/BinarySymmetricExactCapacity.lean).
- **Formalization**: Eq. (26) (`bscApproxSecrecyCap`) holds unconditionally as the exact **primal**
  maximum of both the linearized secrecy problem and the QCQP for all $p, q \in [0, 1]$ and
  $R > 0, \Theta \ge 0$ (`bsc_linearized_primal_optimal`, `bsc_qcqp_primal_optimal` in
  [`BinarySymmetricWiretap.lean`](Papers/arxiv_2403_13345/BinarySymmetricWiretap.lean)), proved directly via orthogonal
  decomposition (`eq_smul_bscEigenvecTau_of_inner_sqrtPMF_eq_zero`) and explicit collinear
  perturbations (`bscCollinearPerturbation`) without relying on rate-active KKT strong duality.
  In the leakage-active regime $0 < \Theta / R \le \lambda_\Lambda \le \lambda_V$, KKT
  stationarity and zero duality gap both hold (`bsc_leakageActive_strong_duality`,
  `exists_bsc_leakageActive_strong_duality_witness` in
  [`BinarySymmetricExactCapacity.lean`](Papers/arxiv_2403_13345/BinarySymmetricExactCapacity.lean)).

## Source & Attribution

- **Title**: *Local Approximation of Secrecy Capacity*
- **Author(s)**: Emmanouil M. Athanasakos, Nicholas Kalouptsidis, Hariprasad Manjunath
- **Copyright**: Copyright © 2024 Emmanouil M. Athanasakos, Nicholas Kalouptsidis, Hariprasad
  Manjunath (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.13345 (`arXiv:2403.13345v1`); arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion
  `README.md` files are an AI-generated mathematical formalization adapted from the
  source preprint. No endorsement by or affiliation with the original authors or copyright holders
  is implied.

## Verification Scope

All declarations in `Papers.arxiv_2403_13345` compile with zero `sorry`s under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or external theorem
oracles. All statements are formalized over canonical `PMF`, `InformationTheory.DiscreteChannel`,
`InformationTheory.discreteKLDiv`, `InformationTheory.klDiv`,
`InformationTheory.channelMutualInfoNat`, `InformationTheory.mutualInfo`,
`InformationTheory.chiSqDiv`, `InformationTheory.binarySymmetricChannel`, `Real.binEntropy`,
`Real.qaryEntropyBase`, `EuclideanSpace`, and `Matrix` types.

Scope notes:

- **Compiled TeX coverage**: Formalizes every mathematical definition, lemma, proposition,
  theorem, and illustrative wiretap example in `manath_LIC.tex`
  (`arXiv:2403.13345v1`, Sections II–IV and Appendices A–B), together with the wiretap model in
  Figure 1 (`channel.pdf_tex`) and the binary symmetric wiretap comparison in Figure 2
  (`new_23_lic.eps`).
- **Algorithm 1**: The preprint itself defers global convergence analysis of
  the alternating loop to a future extended paper (`manath_LIC.tex:621`). The formalization proves
  compactness and existence of exact minimizers for both the QCQP and LP subproblems and monotone
  descent of each alternating step (`exists_isMinOn_qcqpSubproblem`, `exists_isMinOn_lpSubproblem`,
  `alternatingStep_mono`, `exists_alternatingStep`).
- **Statement discrepancies and repairs**: Three claims in Sections IV and IV.A (Section IV line
  636 on boundedness and positivity of the dual function; Theorem 1 Eq. (22) on $K L^\star_u = 0$
  without zero duality gap or $P_U(u) > 0$; and Section IV.A line 727 on the rate-active BSWC
  KKT multipliers and strong duality) fail under the preprint's stated assumptions. Sharp repaired
  theorems and compiling counterexamples are provided and documented in `## Formalization Notes`.
- **Scaling convention**: Throughout `LagrangianDuality.lean`, `BinarySymmetricWiretap.lean`, and
  `BinarySymmetricExactCapacity.lean`, the QCQP threshold parameters `rBound` and `θBound`
  correspond to $2R/\varepsilon^2$ and $2\Theta/\varepsilon^2$ from problem (16), while
  `bscApproxSecrecyCap` preserves the $(2/\varepsilon^2)$ factor of Eq. (26) and
  `half_sq_mul_bscApproxSecrecyCap` recovers the $\varepsilon^2/2$-scaled Eqs. (23)–(25).

## Module Map

| Module | Source correspondence | Key declarations |
|:--- |:--- |:--- |
| [`Papers.arxiv_2403_13345.Defs`](Papers/arxiv_2403_13345/Defs.lean) | Sec. II Eqs. (1)–(4), (10), Def. 1 (`Def_Eregion`) | `IsStrictlyPositivePMF`, `sqrtPMF`, `sphericalPerturbation`, `IsValidSphericalFamily`, `pearsonChiSq`, `epsilonRegion`, `pmfKLDiv`, `channelMutualInfoNat_eq_sum_pmfKLDiv` |
| [`Papers.arxiv_2403_13345.DivergenceMatrix`](Papers/arxiv_2403_13345/DivergenceMatrix.lean) | Sec. II Def. 2 (`Def_Divergence_matrix`), Sec. IV Eqs. (16)–(17) | `channelComp`, `channelMatrix`, `divergenceTransferMatrix`, `dtmGramMatrix`, `posSemidef_dtmGramMatrix`, `IsLinearizedSecrecyFeasible`, `linearizedSecrecyObjective`, `IsQCQPFeasible`, `qcqpCost` |
| [`Papers.arxiv_2403_13345.LocalApproximation`](Papers/arxiv_2403_13345/LocalApproximation.lean) | Sec. II Eqs. (5)–(9), Lemma 1 (`prop_1`), Appendix A | `positivityRadius`, `perturbedPMF`, `pmfKLDiv_perturbed_isLittleO`, `pearsonChiSq_channelOutputPMF_le`, `lemma1_localApprox_wiretap`, `sphericalPerturbedChannel` |
| [`Papers.arxiv_2403_13345.ProblemFormulation`](Papers/arxiv_2403_13345/ProblemFormulation.lean) | Sec. III Eqs. (13)–(15), DPI (`R ≤ Θ`), Sec. IV Alg. 1 (`altoptim`) | `IsPhysicallyDegraded`, `oneShotSecrecyCapacity`, `wiretapEncodingCapacity`, `channelMutualInfoNat_channelComp_le`, `isLinearizedSecrecyFeasible_iff_of_le`, `exists_alternatingStep` |
| [`Papers.arxiv_2403_13345.PrivacyUtilityEquivalence`](Papers/arxiv_2403_13345/PrivacyUtilityEquivalence.lean) | Sec. III line 566 (Markov reversal & PUT equivalence) | `IsMarkovChainPMF`, `isMarkovChainPMF_reverse_iff`, `wiretapJointPMF`, `putJointPMF`, `putCapacity`, `wiretapPUTEquiv`, `wiretapEncodingCapacity_eq_putCapacity` |
| [`Papers.arxiv_2403_13345.LagrangianDuality`](Papers/arxiv_2403_13345/LagrangianDuality.lean) | Sec. IV Eqs. (18)–(22), Thm. 1 (`theorem_1`), Appendix B | `kMatrix`, `qcqpLagrangian`, `qcqpDualFunction`, `qcqpWeakDuality`, `dualOptimal_eq_20_21`, `kkt_optimality_conditions`, `primal_dual_zero_gap_optimality_pos` |
| [`Papers.arxiv_2403_13345.LagrangianCounterexamples`](Papers/arxiv_2403_13345/LagrangianCounterexamples.lean) | Sec. IV line 636, Thm. 1 Eq. (22) counterexamples | `exists_wiretap_posSemidef_kMatrix_not_bddBelow`, `exists_degraded_wiretap_primal_dual_optimal_kMatrix_mulVec_ne_zero`, `exists_zero_gap_zero_weight_kMatrix_mulVec_ne_zero` |
| [`Papers.arxiv_2403_13345.BinarySymmetricWiretap`](Papers/arxiv_2403_13345/BinarySymmetricWiretap.lean) | Sec. IV.A Eqs. (23)–(26) (`sec_cap_app_bsc`) | `bscGramEigenval`, `bscEigenvecTau`, `bscDiagQ`, `posSemidef_kMatrix_bsc_iff`, `bscApproxSecrecyCap`, `bsc_qcqp_primal_optimal`, `bsc_linearized_primal_optimal` |
| [`Papers.arxiv_2403_13345.BinarySymmetricExactCapacity`](Papers/arxiv_2403_13345/BinarySymmetricExactCapacity.lean) | Sec. IV.A line 723, line 727, Fig. 2, Csiszár–Körner | `bsc_leakageActive_strong_duality`, `exists_bsc_leakageActive_strong_duality_witness`, `not_isDualDomain_bsc_rateMultiplier`, `bsc_rateActive_strict_duality_gap`, `fig2_bsc_rateActive_strict_duality_gap`, `isPhysicallyDegraded_bsc_of_le`, `oneShotSecrecyCapacity_bsc` |
