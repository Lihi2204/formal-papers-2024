# Infeasible and Critically Feasible Optimal Control (`arXiv:2401.08176v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory and benchmark control models of *Infeasible and Critically Feasible Optimal Control* by Regina S. Burachik, C. Yalçın Kaya, and Walaa M. Moursi (`arXiv:2401.08176v1`). Every definition, lemma, maximum principle, theorem, corollary, analytical benchmark, and counterexample in this directory is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` declarations, zero external megatheorem axioms, and zero unproved conjecture hypotheses.

## Formalization Notes

The notes below record statement discrepancies encountered while formalizing `arXiv:2401.08176v1` (*Infeasible and Critically Feasible Optimal Control*, Regina S. Burachik, C. Yalçın Kaya, and Walaa M. Moursi, compiled source `infeas_OC.tex`). Each item cites the exact compiled source location in `arXiv:2401.08176v1`, explains the mathematical discrepancy in understated terms, states the amended formulation proved in Lean under standard Lean axioms, and points to a concrete counterexample verified in `Papers/arxiv_2401_08176/Counterexamples.lean`.

---

### 1. Frozen-Time Propagator Arguments in the Controllability Gramian (Theorem 1, `infeas_OC.tex` lines 405–413)

- **Compiled source (`arXiv:2401.08176v1`, Section 3.3, lines 405 & 407–413)**:
  Line 405 writes the homogeneous solution of $\dot{x}(t) = A(t)x(t)$, $x(0) = x_0$, as $x(t) = \Phi_A(t_0, t_f)\,x_0$ (with fixed endpoints $t_0, t_f$ in place of $(t, 0)$), and Theorem 1 (citing Rugh 1996, Theorem 9.2) writes the controllability Gramian on $[t_0, t_f]$ as
  $$W(t_0, t_f) := \int_{t_0}^{t_f} \Phi_A(t_0, t_f)\,B(t)\,B^T(t)\,\Phi_A^T(t_0, t_f)\,dt.$$
- **Mathematical note**:
  Evaluating $\Phi_A$ at the fixed pair $(t_0, t_f)$ instead of the running integration variable $(t_0, t)$ makes $t \mapsto \Phi_A(t_0, t_f) x_0$ constant in $t$ and factors $\Phi_A(t_0, t_f)$ outside the integral in $W(t_0, t_f)$. Whenever $m < n$ and $B$ is constant (for example, any controllable single-input system with $n \ge 2$, such as the double integrator on $[0, 1]$), the frozen-propagator integral has rank at most $m < n$ and is singular despite controllability on $[t_0, t_f]$. In Rugh (1996, Theorem 9.2), the integrand uses the running propagator $\Phi_A(t_0, t)$:
  $$W_c(t_0, t_f) = \int_{t_0}^{t_f} \Phi_A(t_0, t)\,B(t)\,B^T(t)\,\Phi_A^T(t_0, t)\,dt.$$
- **Amended Lean theorems**:
  `Matrix.timeVaryingGramian`, `Matrix.isContinuousControllableOn_iff_posDef_timeVaryingGramian`, and `Matrix.isContinuousControllableOn_iff_isUnit_timeVaryingGramian` in `PaperLib/Optimization/Control/Controllability/TimeVarying.lean`.
- **Verified counterexamples**:
  `Papers.arxiv_2401_08176.counterexample_frozen_propagator_not_ode_solution` and `Papers.arxiv_2401_08176.counterexample_erroneous_gramian_doubleIntegrator` in `Papers/arxiv_2401_08176/Counterexamples.lean` (on the double integrator over $[0, 1]$, which is continuously controllable while `paperGramianErroneous` evaluates to $\begin{psmallmatrix} 1 & -1 \\ -1 & 1 \end{psmallmatrix}$ with determinant $0$).

---

### 2. Smoothness vs. Real-Analyticity in the LTV Bang–Bang Theorems (Theorems 3 and 4, `infeas_OC.tex` lines 443–487, 505 & 597–610)

- **Compiled source (`arXiv:2401.08176v1`, Section 3.4 Theorem 3 lines 443–487, Remark 2 line 505, and Section 4.2 Theorem 4 lines 597–610)**:
  Theorem 3 and Theorem 4 assume that $A(\cdot)$ and $B(\cdot)$ are "sufficiently smooth" and that the system is controllable with respect to $u_i$ on every nontrivial subinterval $[t', t''] \subset [0, 1]$, and conclude that $u_{\mathcal{B},i}(t)$ (in Eq. (25)) and $u_i(t)$ (in Eq. (38)) take their upper or lower bound for almost every $t \in [0, 1]$. In addition, Remark 2 (line 505) writes the time-invariant Silverman–Meadows recursion as $p_{i,k}(t) := (-1)^{k+1} A^k b_i$ for $k = 0, 1, \dots, n - 1$ (which gives $-b_i$ rather than $p_{i,0} = b_i$ at $k = 0$; the sign exponent matching Eqs. (28a)–(28b) is $(-1)^k A^k b_i$).
- **Mathematical note**:
  The subinterval controllability argument in the proofs of Theorems 3 and 4 rules out *singular subintervals*: the switching function $s_i(t) = b_i^T(t)\lambda(t)$ cannot vanish on any nonempty open interval $(t', t'') \subset [0, 1]$, so its zero set has empty interior. For $C^\infty$ time-varying matrices $(A(t), B(t))$, however, a smooth function on $[0, 1]$ can vanish on a nowhere-dense fat Cantor set $K \subset [0, 1]$ of positive Lebesgue measure while remaining strictly positive on $[0, 1] \setminus K$ (so the system is $C^\infty$ and controllable on every subinterval $[t', t''] \subset [0, 1]$). On $K$, the Hamiltonian minimization condition leaves the optimal control undetermined, allowing optimal best-approximation and critically feasible controls that equal $0 \notin \{-a, a\}$ throughout $K$. Almost-everywhere bang–bang behavior holds once $A$ and $B$ are real-analytic on $[0, 1]$ (in particular, for all linear time-invariant systems under the Kalman rank condition of Remark 2), where isolated zeros force the switching locus in $[0, 1]$ to be finite.
- **Amended Lean theorems**:
  - Elimination of singular subintervals and bang–bang law off the zero locus for general continuous LTV systems: `Papers.arxiv_2401_08176.bestApprox_no_singular_arc_of_isComponentControllableOn` (`BestApproximation.lean`) and `Papers.arxiv_2401_08176.criticallyFeasible_no_singular_arc` (`CriticalFeasibility.lean`).
  - Finite switching locus and almost-everywhere bang–bang law under real-analyticity and for LTI Kalman-controllable systems: `Papers.arxiv_2401_08176.bestApprox_bangBang_ae_of_analytic`, `Papers.arxiv_2401_08176.bestApprox_bangBang_ae_lti` (`BestApproximation.lean`), `Papers.arxiv_2401_08176.criticallyFeasible_bangBang_ae_of_analytic`, `Papers.arxiv_2401_08176.criticallyFeasible_bangBang_ae_lti` (`CriticalFeasibility.lean`), and `Matrix.silvermanMeadows_const` (`TimeVarying.lean`).
- **Verified counterexamples**:
  `Papers.arxiv_2401_08176.counterexample_thm3_not_ae_bangBang`, `Papers.arxiv_2401_08176.counterexample_thm4_not_ae_bangBang`, and `Papers.arxiv_2401_08176.counterexample_remark2_silvermanMeadows_sign` in `Papers/arxiv_2401_08176/Counterexamples.lean` (constructing a $C^\infty$ scalar system with $A = 0$ and $B(t) = [g(t)]$ vanishing on a fat Cantor set of measure at least $3/4$, controllable on every nontrivial subinterval of $[0, 1]$, where both Eq. (25) and Eq. (38) fail on a set of measure at least $3/4$).

---

### 3. Initial-Sign Orientation in the Double Integrator Corollaries (Corollaries 1 and 2, `infeas_OC.tex` lines 684–708)

- **Compiled source (`arXiv:2401.08176v1`, Section 4.3, Corollary 1 lines 684–696 and Corollary 2 lines 699–708)**:
  Corollary 1 (Eq. (44)) writes every critically feasible optimal control for `(PDI)` as $+a_c$ on $[0, t_c)$ and $-a_c$ on $[t_c, 1]$, and Corollary 2 (Eq. (45)) writes every infeasible best-approximation control in $\mathcal{B}_a$ for `(PDI)` as $+a$ on $[0, t_s)$ and $-a$ on $[t_s, 1]$.
- **Mathematical note**:
  Because the adjoint component $\lambda_2(t) = -c_1 t - c_2$ is affine with arbitrary real constants $(c_1, c_2) \neq (0, 0)$, $\lambda_2$ changes sign at most once on $[0, 1]$, but its initial sign can be either positive or negative depending on $(s_0, s_f, v_0, v_f)$. Thus a single-switch bang–bang control can switch either from $+a$ to $-a$ or from $-a$ to $+a$ (as Theorem 5 (Eq. (46)) and Remark 5 (Eq. (57)) subsequently reflect by introducing the signed amplitude $r = \pm a_c$, with $r = -(1 + \sqrt{2}) < 0$ on $[0, 1/\sqrt{2})$ in Remark 5).
- **Amended Lean theorems**:
  `Papers.arxiv_2401_08176.di_criticallyFeasible_bangBang_atMostOneSwitch` and `Papers.arxiv_2401_08176.di_bestApprox_bangBang_atMostOneSwitch` in `Papers/arxiv_2401_08176/DoubleIntegrator.lean` (introducing an explicit orientation sign $\sigma \in \{1, -1\}$).
- **Verified counterexamples**:
  `Papers.arxiv_2401_08176.counterexample_cor1_di_sign` (showing on the paper's benchmark $(s_0, s_f, v_0, v_f) = (0, 0, 1, 0)$ that no $+a_c \to -a_c$ control for any $t_c \in [0, 1]$ satisfies the boundary conditions) and `Papers.arxiv_2401_08176.counterexample_cor2_di_sign` (showing on $(s_0, s_f, v_0, v_f) = (0, -1, 0, 0)$ at $a = 1 < a_c = 4$ that no $+1 \to -1$ control for any $t_s \in [0, 1]$ is a best-approximation control in $\mathcal{B}_1$) in `Papers/arxiv_2401_08176/Counterexamples.lean`.

---

### 4. Sign of the Constant Control at $t_c = 0$ in Theorem 5(b) (Eq. (51), `infeas_OC.tex` lines 741–752)

- **Compiled source (`arXiv:2401.08176v1`, Section 4.3, Theorem 5(b), lines 741–752)**:
  When $s_f - s_0 = (v_0 + v_f)/2$, Theorem 5(b) states that $t_c = 0$ or $1$ and writes in Eq. (51):
  $$u_c(t) = \begin{cases} v_f - v_0, & \text{if } t_c = 1, \\ v_0 - v_f, & \text{if } t_c = 0, \end{cases} \qquad t \in [0, 1].$$
- **Mathematical note**:
  Integrating $\dot{x}_2(t) = u_c(t)$ over $[0, 1]$ requires $\int_0^1 u_c(t)\,dt = x_2(1) - x_2(0) = v_f - v_0$ in all cases (as confirmed in Cases (I) and (II) of the authors' proof on lines 760–763, both of which conclude $u(t) = v_f - v_0$ for all $t \in [0, 1]$). In the piecewise template Eq. (46) ($r$ on $[0, t_c)$ and $-r$ on $[t_c, 1]$), setting $t_c = 0$ corresponds to the signed parameter $r = v_0 - v_f$, which evaluates on $[0, 1]$ to $-r = v_f - v_0$ rather than $v_0 - v_f$; whenever $v_0 \neq v_f$, the constant control $v_0 - v_f$ yields terminal velocity $2v_0 - v_f \neq v_f$ and does not belong to $\mathcal{A}$.
- **Amended Lean theorem**:
  `Papers.arxiv_2401_08176.di_critical_case_b` in `Papers/arxiv_2401_08176/DoubleIntegrator.lean` (proving that the unique critically feasible control in $\mathcal{A} \cap \mathcal{B}_{|v_f - v_0|}$ is the constant control $u_c(t) = v_f - v_0$, realized equivalently as `diPiecewiseControl (v_f - v₀) 1` and `diPiecewiseControl (v₀ - v_f) 0`).
- **Counterexample**:
  `Papers.arxiv_2401_08176.counterexample_thm5b_sign` in `Papers/arxiv_2401_08176/Counterexamples.lean` (for $(s_0, s_f, v_0, v_f) = (0, 1/2, 0, 1)$, verifying $s_f - s_0 = (v_0 + v_f)/2$ and critical feasibility of $u_c \equiv 1$, while any control a.e. equal to $v_0 - v_f = -1$ lies outside $\mathcal{A}$).

## Source & Attribution

- **Title**: *Infeasible and Critically Feasible Optimal Control*
- **Author(s)**: Regina S. Burachik, C. Yalçın Kaya, Walaa M. Moursi
- **Copyright**: Copyright © 2024 Regina S. Burachik, C. Yalçın Kaya, Walaa M. Moursi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.08176 (`arXiv:2401.08176v1`, 2024-01-16); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:2401.08176v1` (`infeas_OC.tex`).
- **Axioms**: Standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only. Both Pontryagin-type necessary optimality principles invoked in the paper (the Maximum Principle for Problem `(Pf)` in Section 3.2 and the Maximum Principle for Problem `(Pcf2)` in Section 4.1) are proved directly from Hilbert-space duality, finite-codimension adjoint range theory, and finite-dimensional convex separation without external axioms.
- **Numerical experiments (Section 5)**: Section 5 reports AMPL–Ipopt discretized Euler trajectories and plots for three physical systems (the double integrator, a damped harmonic oscillator, and a seven-state machine tool manipulator). All three continuous-time state-space models, exact parameter values, boundary states, Kalman rank computations, and continuous-time controllability theorems are formalized in `Examples.lean`, and the analytical closed-form critical bound and switching time for the double integrator benchmark (`a_c = 1 + \sqrt{2} \in (2.414, 2.415)`, `t_c = 1 / \sqrt{2} \in (0.707, 0.708)`) are proved in `DoubleIntegrator.lean`; empirical Ipopt solver runtime tables and discretized plots are outside formal theorem scope.
- **Statement discrepancies**: Four statement discrepancies in `arXiv:2401.08176v1` (the frozen-time propagator typo in Theorem 1, smooth vs. real-analytic hypotheses in Theorems 3–4 plus a sign exponent in Remark 2, initial-sign orientation in Corollaries 1–2, and the $t_c = 0$ sign branch in Theorem 5(b)) are amended in the main modules and paired with concrete counterexamples in `Counterexamples.lean`; see `## Formalization Notes`.

## Module Structure

All paper-specific declarations reside inside `namespace Papers.arxiv_2401_08176` and are re-exported by `Papers/arxiv_2401_08176.lean`. Reusable paper-independent theory for linear time-varying (LTV) continuous-time controllability, state transition matrices, controllability Gramians (Theorem 1: `Matrix.timeVaryingGramian`, `Matrix.isContinuousControllableOn_iff_posDef_timeVaryingGramian`, `Matrix.isContinuousControllableOn_iff_isUnit_timeVaryingGramian`), and the Silverman–Meadows rank criterion (Theorem 2: `Matrix.silvermanMeadows` and its LTI specialization `Matrix.silvermanMeadows_const`) lives in `PaperLib/Optimization/Control/Controllability/TimeVarying.lean` (publicly imported by `Papers/arxiv_2401_08176/Basic.lean`).

| File | Contents |
|:--- |:--- |
| `Papers/arxiv_2401_08176/Basic.lean` | Canonical state space `StateSpace n` ($W^{1,2}((0, 1); \mathbb{R}^n)$), control space `ControlSpace m` ($L^2((0, 1); \mathbb{R}^m)$), endpoint trace map `stateEndpointPairL`, weak ODE predicate `SolvesStateODE`, constraint sets `setA`, `setB`, `symmBox`, `setD`, `solSetPf`, best-approximation pair `IsBestApproxPair` and `gapVector`, `IsComponentControllableOn`, `IsAdjointSolution`, `criticalBound`, `IsCriticallyFeasible`, and `controlLInfNorm` ($L^\infty$ norm equivalence). |
| `Papers/arxiv_2401_08176/DuhamelAndSets.lean` | Continuous linear Duhamel operator `duhamelControlOp`, variation-of-constants characterization `mem_setA_iff_exists_duhamel`, convexity/closedness/weak sequential closedness/controllability-nonemptiness of `setA`, convexity/closedness/boundedness/nonemptiness of `setB` and `symmBox`, and Lemma 1 (`convex_setD`, `isClosed_setD`, `isWeakSeqClosed_setD`, `isClosed_toWeakSpace_setD`). |
| `Papers/arxiv_2401_08176/BestApproximation.lean` | Closedness of $\mathcal{A} - \mathcal{B}$ (`isClosed_setA_sub_setB`), Lemma 2 existence and gap uniqueness (`exists_isBestApproxPair`, `nonempty_solSetPf`, `gap_unique_of_isBestApproxPair`), projection characterization (`isBestApproxPair_iff_norm_sub_eq_iInf`), Maximum Principle for Problem `(Pf)` (`isBestApproxPair_maximumPrinciple`, `infeasible_bestApprox_maximumPrinciple`), Theorem 3 singular-arc elimination and real-analytic/LTI bang–bang laws (`bestApprox_no_singular_arc_of_isComponentControllableOn`, `bestApprox_bangBang_ae_of_analytic`, `bestApprox_bangBang_ae_lti`), and Remark 1 (`bestApprox_uA_formula`). |
| `Papers/arxiv_2401_08176/CriticalFeasibility.lean` | Existence of bounded feasible controls (`exists_symmBox_inter_nonempty_of_nonempty_setA`), attainment and monotonicity of $a_c$ (`exists_isCriticallyFeasible`, `not_isFeasible_symmBox_of_lt_criticalBound`, `isFeasible_symmBox_of_criticalBound_le`), `(Pcf1)` $L^\infty$ equivalence (`criticalBound_eq_sInf_controlLInfNorm`, `isCriticallyFeasible_iff_controlLInfNorm`), Maximum Principle for `(Pcf2)` (`pcf2_maximumPrinciple`), Theorem 4 singular-arc elimination and real-analytic/LTI bang–bang laws (`criticallyFeasible_no_singular_arc`, `criticallyFeasible_bangBang_ae_of_analytic`, `criticallyFeasible_bangBang_ae_lti`), and zero-gap remark (`criticallyFeasible_gap_zero_remark`). |
| `Papers/arxiv_2401_08176/DoubleIntegrator.lean` | Double integrator boundary map `diBoundaryPhi` and moment characterization `mem_setA_di_iff`, unconstrained minimum-energy affine control `diUnconstrainedOptimalControl` and superfluous bound $a \ge 4$ (`di_example_a_ge_four_optimal`), amended Corollaries 1 & 2 (`di_criticallyFeasible_bangBang_atMostOneSwitch`, `di_bestApprox_bangBang_atMostOneSwitch`), complete amended Theorem 5 (`di_critical_case_ai`, `di_critical_case_aii`, `di_critical_case_b`), and Remark 5 (`di_example_criticalBound`). |
| `Papers/arxiv_2401_08176/Examples.lean` | Section 5 state-space models, boundary states, Kalman rank, and continuous-time controllability for the double integrator (`isContinuousControllableOn_doubleIntegrator`), parametric and benchmark damped oscillator (`isContinuousControllableOn_dampedOscillator_paper`), and seven-state machine tool manipulator (`isContinuousControllableOn_machineTool`). |
| `Papers/arxiv_2401_08176/Counterexamples.lean` | Verified counterexamples for all items in `## Formalization Notes`, including the singular frozen-propagator Gramian on the double integrator, a $C^\infty$ fat-Cantor LTV system controllable on every subinterval whose optimal controls fail to be a.e. bang–bang on a set of measure at least $3/4$, and concrete double-integrator sign counterexamples. |
