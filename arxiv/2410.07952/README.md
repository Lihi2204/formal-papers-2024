# Eco-driving Incentive Mechanisms for Mitigating Emissions in Urban Transportation

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of M. Umar B. Niazi, Jung-Hoon Cho, Munther A. Dahleh, Roy Dong, and Cathy Wu,
*Eco-driving Incentive Mechanisms for Mitigating Emissions in Urban Transportation*
(`arXiv:2410.07952v2`).

## Formalization Notes

All references below are to the compiled TeX source `main.tex` of
M. Umar B. Niazi, Jung-Hoon Cho, Munther A. Dahleh, Roy Dong, and Cathy Wu,
*Eco-driving Incentive Mechanisms for Mitigating Emissions in Urban Transportation*
(`arXiv:2410.07952v2`).

### 1. Joint Continuity Omitted in Lemma 1 (Section 3.4, `main.tex:370–373`)

- **Source statement**: Lemma 1 states that under Assumption 1 (which requires only coordinatewise convexity and differentiability of $x_i(a_i, a_{-i})$ and $y_i(a_i, a_{-i})$ in each player's own action $a_i \in [0, 1]$), the induced eco-driving game $(\ell_1, \dots, \ell_n)$ admits a Nash equilibrium, citing Debreu (1952).
- **Note**: Debreu's social equilibrium existence theorem requires each payoff function to be jointly continuous on the product strategy space $A = [0, 1]^n$ (or suitably upper/lower hemicontinuous in the opponents' profile), whereas coordinatewise convexity and differentiability in $a_i$ do not restrict dependence on $a_{-i}$. Without joint continuity on $A$, a two-driver game satisfying positivity, Assumption 1, and nonincreasing emissions can fail to possess any Nash equilibrium.
- **Lean counterexample**: `Papers.arxiv_2410_07952.erratum_lemma1_no_nashEquilibrium` in [`Counterexamples.lean`](Papers/arxiv_2410_07952/Counterexamples.lean) constructs a two-driver instance (`err1X`, `err1Y`) satisfying `HasPositiveProfiles`, `HasConvexDiffMarginals`, and `IsEmissionNonincreasing` at $\theta = (1/2, 1/2)$ and $u = (0, 0)$ with a threshold jump in the opponent's action at $1/2$, and proves `¬∃ aStar, IsEDGNashEquilibrium err1X err1Y θ u aStar`.
- **Amended formalization**: `Papers.arxiv_2410_07952.exists_isEDGNashEquilibrium` in [`Model.lean`](Papers/arxiv_2410_07952/Model.lean) adds joint continuity of each $x_i$ and $y_i$ on `actionSpace ι` and proves existence via `GameTheory.exists_isNashEquilibriumOn_of_quasiconcaveOn`.

### 2. Boundary and Interior Regimes in Theorem 1 (Section 4.3, `main.tex:502–519`)

- **Source statement**: Theorem 1 asserts unconditional equivalence between the bilevel first-best mechanism `(7)` and the single-level constrained problem `(9)–(10)` with $u_i(\theta) = |\mathrm{D}_{a_i} c_i(f(\theta), \theta_i)|_+$ and budget constraint $\sum_{i=1}^n |\mathrm{D}_{a_i} c_i(a, \theta_i)|_+ \le b$.
- **Note**: Two boundary/interior regimes break literal equivalence:
  1. **Lower boundary $a_i = 0$ with $\mathrm{D}_{a_i} c_i(a, \theta_i) > 0$**: On $[0, 1]$, the KKT optimality condition at $a_i = 0$ is $u_i \le \mathrm{D}_{a_i} c_i(a, \theta_i)$, so $u_i = 0$ already implements $a_i = 0$ at zero budget cost, whereas `(9)–(10)` charges $|\mathrm{D}_{a_i} c_i(a, \theta_i)|_+ > 0$ against the budget $b$.
  2. **Interior $0 < a_i < 1$ with $\mathrm{D}_{a_i} c_i(a, \theta_i) < 0$**: At an interior point $a_i \in (0, 1)$, Nash optimality requires $u_i = \mathrm{D}_{a_i} c_i(a, \theta_i) < 0$, which is infeasible in $U_i = \mathbb{R}_+$; however, `(9)` evaluates $|\mathrm{D}_{a_i} c_i(a, \theta_i)|_+ = 0$ and can admit interior profiles—including global minimizers of `(9)`—that cannot be implemented as a Nash equilibrium by any $u \in U$.
- **Lean counterexamples**:
  - `Papers.arxiv_2410_07952.erratum_thm1_boundary_zero_mismatch` in [`Counterexamples.lean`](Papers/arxiv_2410_07952/Counterexamples.lean) constructs a two-driver instance (`err2AX`, `err2AY`) at $\theta = (0, 0)$ and $b = 0$ where $((0, 0), (0, 0))$ is optimal in `firstBestFeasibleSet` (`IsFirstBestOptimal`), while `firstBestEquivFeasibleSet err2AX err2AY θ 0 = ∅`.
  - `Papers.arxiv_2410_07952.erratum_thm1_interior_neg_deriv_not_ne` in [`Counterexamples.lean`](Papers/arxiv_2410_07952/Counterexamples.lean) constructs a two-driver instance (`err2BX`, `err2BY`) at $\theta = (1/2, 0)$ and $b = 2$ where $a^* = (1/2, 1)$ is a global minimizer of `totalEmissions err2BX` on `firstBestEquivFeasibleSet err2BX err2BY θ 2`, yet no $u \in \text{incentiveSpace}$ makes $a^* = (1/2, 1)$ a Nash equilibrium.
- **Amended formalization**: In [`FirstBest.lean`](Papers/arxiv_2410_07952/FirstBest.lean), `isFirstBestOptimal_iff_exactEquiv` provides the exact unguarded single-level reformulation using `firstBestMinRate` (charging $0$ when $a_i = 0$ and requiring $\mathrm{D}_{a_i} c_i(a, \theta_i) \ge 0$ whenever $a_i < 1$), while `isFirstBestOptimal_iff_equiv_of_regular` recovers the exact equivalence with `(9)–(10)` under interior positivity ($0 < a_i$) and nonnegative marginal nominal cost on $a_i < 1$.

### 3. Differentiability and Endpoint Continuity in Proposition 2 (Section 5.1, `main.tex:596–603` & Appendix A.1, `main.tex:837–869`)

- **Source statement**: Proposition 2 states that under Assumption 1, $(f, u)$ is truthful if and only if $t \mapsto \ell_i(f(t, \theta_{-i}), t, u_i(t, \theta_{-i}))$ is concave on $[0, 1]$ and satisfies $\mathrm{D}_{\theta_i} \ell_i(f(\theta_i, \theta_{-i}), \theta_i, u_i(\theta_i, \theta_{-i})) = x_i(f(\theta_i, \theta_{-i})) - y_i(f(\theta_i, \theta_{-i}))$ for every $\theta_i \in \Theta_i = [0, 1]$.
- **Note**: Two regularity issues affect the necessity direction:
  1. **Non-differentiability of the indirect cost**: A truthful step mechanism has a piecewise-linear concave indirect cost $t \mapsto \ell_i(f(t, \theta_{-i}), t, u_i(t, \theta_{-i}))$ with kinks where $\mathrm{D}_{\theta_i} \ell_i$ does not exist.
  2. **Boundary jump of $f$ at $\theta_i \in \{0, 1\}$**: Even when $t \mapsto \ell_i(f(t, \theta_{-i}), t, u_i(t, \theta_{-i}))$ is smooth ($C^\infty$) and concave on $[0, 1]$, an endpoint jump of $f(\cdot, \theta_{-i})$ at $0$ or $1$ only constrains one-sided secant slopes, allowing $\mathrm{D}_{\theta_i} \ell_i \ne x_i(f) - y_i(f)$ at the boundary point.
- **Lean counterexamples**:
  - `Papers.arxiv_2410_07952.erratum_prop2_nondiff_truthful` in [`Counterexamples.lean`](Papers/arxiv_2410_07952/Counterexamples.lean) exhibits a truthful mechanism (`err3X`, `err3Y`, `err3F`, `err3U`) whose `reportingCost` is not differentiable within $[0, 1]$ at $t = 1/4$.
  - `Papers.arxiv_2410_07952.erratum_prop2_smooth_boundary_jump` in [`Counterexamples.lean`](Papers/arxiv_2410_07952/Counterexamples.lean) exhibits a truthful mechanism (`err3SmoothX`, `err3SmoothY`, `err3SmoothF`, $u = 0$) whose `reportingCost` equals $1$ identically on $[0, 1]$ (hence smooth and concave with derivative $0$ at $0$), while `reportingMargin` at $0$ equals $1$.
- **Amended formalization**: In [`SecondBest.lean`](Papers/arxiv_2410_07952/SecondBest.lean), `isTruthful_iff_concaveOn_and_supergradient` establishes the exact unguarded equivalence via concavity and the Myerson supergradient inequality; `isTruthful_of_concaveOn_of_hasDerivWithinAt` proves sufficiency under differentiability and concavity; `reportingCost_derivWithin_eq_of_isTruthful_interior` proves derivative necessity on $(0, 1)$ without continuity of $f$; and `reportingCost_derivWithin_eq_of_isTruthful` proves derivative necessity on all of $[0, 1]$ under endpoint continuity of `reportingMargin` at $\{0, 1\}$.

### 4. Sign Split in Proof Step (b) of Theorem 2 (Section 5.2, `main.tex:648`)

- **Source statement**: In the proof of Theorem 2 (`main.tex:639–660`), step `(b)` at line 648 writes $\tau_i(a_i, f(\theta)) \ge (1 - \theta_i) \tau_i(a_i, f(\theta))$ from $\theta_i \in [0, 1]$.
- **Note**: For $\theta_i \in (0, 1]$, the inequality $\tau_i \ge (1 - \theta_i) \tau_i$ holds when $\tau_i \ge 0$ but reverses when $\tau_i < 0$. The theorem conclusion itself remains completely valid because $u_i = |\mathrm{D}_{a_i} y_i(f)|_+ \ge 0$ and $(1 - \theta_i)\tau_i \le 0 \le u_i$ whenever $\tau_i < 0$.
- **Lean counterexample & proof**: `Papers.arxiv_2410_07952.erratum_thm2_step_b_neg_tau` in [`Counterexamples.lean`](Papers/arxiv_2410_07952/Counterexamples.lean) exhibits an instance (`err4X`, `err4Y`) with $\tau_0 = -1 < -1/2 = (1 - \theta_0) \tau_0$ where obedience holds; `Papers.arxiv_2410_07952.isObedient_of_secondBestRate` in [`SecondBest.lean`](Papers/arxiv_2410_07952/SecondBest.lean) proves Theorem 2 unconditionally by splitting on the sign of `travelTimeRate`.

### 5. Multi-Agent Nash Equilibrium Compliance in Section 5.2 (`main.tex:679–683`)

- **Source statement**: In Section 5.2 (`main.tex:679–683`), the paper states that setting $u_i(\theta) = |\mathrm{D}_{a_i} y_i(f(\theta))|_+$ implies every driver chooses $a_i^* \ge f_i(\theta)$ at any Nash equilibrium $a^* \in A^*$ of the induced eco-driving game, citing Lemma 1.
- **Note**: Lemma 1 guarantees only existence of a Nash equilibrium, and Lemma 2 guarantees only that for a single unilateral deviation from $f(\theta)$ (with opponents fixed at $f_{-i}(\theta)$), each driver has a best response $a_i' \ge f_i(\theta)$. When travel-time marginals $\mathrm{D}_{a_i} y_i(a_i, a_{-i})$ vary with opponents' actions $a_{-i}$, simultaneous shifts of opponents can increase driver $i$'s marginal travel time at $f_i(\theta)$ above $|\mathrm{D}_{a_i} y_i(f(\theta))|_+$, allowing a Nash equilibrium $a^*$ with $a_i^* < f_i(\theta)$. Existence of a compliant Nash equilibrium $a^* \ge f(\theta)$ holds in general (under joint continuity and strategic complementarity), and in the Section 6.1 platoon dynamics every Nash equilibrium is compliant because $\mathrm{D}_{a_i} y_i(a)$ is antitone in $a_{-i}$, whereas for general cross-player couplings all-equilibrium compliance can fail.
- **Lean counterexample & proofs**: `Papers.arxiv_2410_07952.erratum_sec5_nash_compliance_fails` in [`Counterexamples.lean`](Papers/arxiv_2410_07952/Counterexamples.lean) constructs a two-driver instance (`err5X`, `err5Y`) satisfying `HasPositiveProfiles`, `HasConvexDiffMarginals`, `IsEmissionNonincreasing`, and joint continuity where at $\theta = (1/4, 1/2)$ and $b = 2$, $a_{\mathrm{rec}} = (1, 1/2)$ solves `IsSecondBestOptimal` with $u = |\mathrm{D}_{a_i} y_i(a_{\mathrm{rec}})|_+ = (2, 0)$ and admits the Nash equilibrium $a^* = (0, 1)$ violating $a_{\mathrm{rec}, 0} \le a_0^*$ ($a_0^* = 0 < 1 = a_{\mathrm{rec}, 0}$). In [`SecondBest.lean`](Papers/arxiv_2410_07952/SecondBest.lean), `exists_compliant_edgNashEquilibrium_of_secondBest` proves existence of a compliant Nash equilibrium $a^* \ge f(\theta)$ under joint continuity and strategic complementarity, and in [`SimulationModel.lean`](Papers/arxiv_2410_07952/SimulationModel.lean), `sim_all_edgNashEquilibrium_ge_of_secondBest` proves that every Nash equilibrium satisfies $a^* \ge f(\theta)$ in the Section 6.1 platoon model.

## Source & Attribution

- **Title**: *Eco-driving Incentive Mechanisms for Mitigating Emissions in Urban Transportation*
- **Author(s)**: M. Umar B. Niazi, Jung-Hoon Cho, Munther A. Dahleh, Roy Dong, Cathy Wu
- **Copyright**: Copyright © 2024–2025 M. Umar B. Niazi, Jung-Hoon Cho, Munther A. Dahleh, Roy Dong, Cathy Wu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.07952 (`arXiv:2410.07952v2`); arXiv cs.GT (2024, revised 2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: All definitions, propositions, lemmas, theorems, and proofs in Sections 3, 4, 5, and Appendix A.1, together with the parametric emission/travel-time models and parameter regimes in Section 6.1, are formalized in full. Where a compiled theorem statement or claim in `arXiv:2410.07952v2` requires additional regularity or boundary hypotheses for universal validity (Lemma 1, Theorem 1, Proposition 2, and Section 5.2 Nash equilibrium compliance), the formalization proves the exact amended statements and commits compiling Lean counterexamples on genuine model instances for the unguarded statements (see `## Formalization Notes`). Empirical MATLAB simulation plots and numerical sweeps in Sections 6.2–6.3 are outside the scope of formal proof, while concrete 2-driver and 10-driver instances in the Section 6.1 parameter regime are verified formally.

## Module Structure

| Paper Section / Result | Lean Module | Key Declarations (`Papers.arxiv_2410_07952`) |
|:--- |:--- |:--- |
| Sec. 3.1–3.4: Eco-driving game, costs, Nash equilibrium & Lemma 1 (repaired) | [`Model.lean`](Papers/arxiv_2410_07952/Model.lean) | `actionSpace`, `typeSpace`, `incentiveSpace`, `HasPositiveProfiles`, `HasConvexDiffMarginals`, `IsEmissionNonincreasing`, `nominalCost`, `incentivizedCost`, `totalEmissions`, `IsEDGNashEquilibrium`, `exists_isEDGNashEquilibrium` |
| Sec. 3.5 & Sec. 4.1: Obedience, Proposition 1 & Lemma 2 | [`Model.lean`](Papers/arxiv_2410_07952/Model.lean) | `IsObedient`, `emissionRate`, `travelTimeRate`, `isObedient_iff_rate_bound`, `ImplementsInNash`, `isObedient_of_implementsInNash`, `exists_bestResponse_ge_of_isObedient` |
| Sec. 4.2–4.3: First-best bilevel program, KKT reformulation & Theorem 1 (repaired) | [`FirstBest.lean`](Papers/arxiv_2410_07952/FirstBest.lean) | `edgEquilibriumSet`, `firstBestFeasibleSet`, `IsFirstBestOptimal`, `isMinOn_sub_mul_Icc_iff`, `isEDGNashEquilibrium_iff_kkt`, `firstBestMinRate`, `firstBestExactEquivSet`, `isFirstBestOptimal_iff_exactEquiv`, `firstBestEquivRate`, `firstBestEquivFeasibleSet`, `isFirstBestOptimal_iff_equiv_of_regular`, `isObedient_of_firstBestEquivRate`, `exists_isFirstBestOptimal` |
| Sec. 5.1 & App. A.1: Truthfulness & Proposition 2 (repaired) | [`SecondBest.lean`](Papers/arxiv_2410_07952/SecondBest.lean) | `IsTruthful`, `reportingCost`, `reportingMargin`, `isTruthful_iff_concaveOn_and_supergradient`, `isTruthful_of_concaveOn_of_hasDerivWithinAt`, `reportingCost_derivWithin_eq_of_isTruthful_interior`, `reportingCost_derivWithin_eq_of_isTruthful`, `incentiveBenefit_derivWithin_eq_of_isTruthful` |
| Sec. 5.2: Second-best EDIM, Theorem 2, budget dominance & equilibrium compliance | [`SecondBest.lean`](Papers/arxiv_2410_07952/SecondBest.lean) | `IsIncentiveCompatible`, `secondBestRate`, `secondBestFeasibleSet`, `IsSecondBestOptimal`, `isObedient_of_secondBestRate`, `isTruthful_of_const_mechanism`, `isIncentiveCompatible_of_secondBestOptimal`, `exists_isSecondBestOptimal`, `firstBestEquivRate_le_secondBestRate`, `secondBestMinEmissions_ge_firstBest`, `exists_bestResponse_ge_of_secondBest`, `exists_compliant_edgNashEquilibrium_of_secondBest` |
| Sec. 6.1: Parametric simulation functions, platoon compliance & non-vacuity witnesses | [`SimulationModel.lean`](Papers/arxiv_2410_07952/SimulationModel.lean) | `simEmission`, `simTravelTime`, `simHasPositiveProfiles`, `simHasConvexDiffMarginals`, `simIsEmissionNonincreasing`, `sim_all_edgNashEquilibrium_ge_of_secondBest`, `twoDriverSim_joint_nonvacuity`, `tenDriverSim_joint_nonvacuity` |
| Formalization notes counterexamples | [`Counterexamples.lean`](Papers/arxiv_2410_07952/Counterexamples.lean) | `erratum_lemma1_no_nashEquilibrium`, `erratum_thm1_boundary_zero_mismatch`, `erratum_thm1_interior_neg_deriv_not_ne`, `erratum_prop2_nondiff_truthful`, `erratum_prop2_smooth_boundary_jump`, `erratum_thm2_step_b_neg_tau`, `erratum_sec5_nash_compliance_fails` |
| Umbrella export | [`../arxiv_2410_07952.lean`](Papers/arxiv_2410_07952/) | Re-exports all five modules above |
