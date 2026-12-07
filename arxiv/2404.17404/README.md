# A Breiman's Theorem for Conditional Dependent Random Vector and Its Applications to Risk Theory

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Zhaolei Cui, Yuebao Wang
- **Preprint**: `arXiv:2404.17404v2` (<https://arxiv.org/abs/2404.17404>)
- **Root module**: [`Papers/arxiv-2404.17404.lean`](Papers/arxiv_2404_17404/)
- **Namespace**: `Papers.arxiv_2404_17404`
- **Axioms**: Standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)

## Overview

This directory contains a Lean 4 formalization of every definition, proposition, theorem, corollary,
remark, and example in Zhaolei Cui and Yuebao Wang, *"A Breiman's theorem for conditional
dependent random vector and its applications to risk theory"* (`arXiv:2404.17404v2`), together with
machine-checked counterexamples and sharp amended formulations wherever an unamended source claim
omits a mathematically necessary hypothesis.

All results are proved unconditionally under standard Lean axioms with zero `sorry`s and zero
custom axioms, building on `Mathlib`, `TauCeti`, and reusable `PaperLib` modules for regular
variation (`PaperLib.Analysis.Asymptotics.RegularVariation`), dominated variation and tail
classes (`PaperLib.Probability.ExtremeValue.{TailClass,DominatedVariation,TailEquivalence}`),
right-interval conditional tail differentiation
(`PaperLib.Probability.Kernel.RightIntervalDifferentiation`), and Archimedean copulas
(`PaperLib.Probability.Copula.{Measure,Archimedean.Frank,Archimedean.AliMikhailHaq}`,
`PaperLib.Statistics.Dependence.Copula.Sklar`).

## Module Map

| Module | Paper Section | Main Formalized Results |
|:--- |:--- |:--- |
| [`SarmanovDefs.lean`](Papers/arxiv_2404_17404/SarmanovDefs.lean) | Section 1 (Def. 1.1) | Topological supports `realSupport`, `IsBivariateSarmanov`, `IsProperBivariateSarmanov`, `sarmanovMeasure`, density and product-tail representations, right-interval conditional tail convergence |
| [`SarmanovExamples.lean`](Papers/arxiv_2404_17404/SarmanovExamples.lean) | Section 1 (Prop. 1.C, Cases 1–3) | `prop1_C_bounded` (boundedness of Sarmanov kernels on support), FGM kernels (`fgmKernel₁`, `fgmKernel₂`), exponential kernels (`expKernel₁`, `expKernel₂`), moment kernels (`momentKernel`, `not_isBivariateSarmanov_momentKernel_of_unbounded`) |
| [`SarmanovBreiman.lean`](Papers/arxiv_2404_17404/SarmanovBreiman.lean) | Section 1 (Thm. 1.C, Eq. 1.1) | `CutoffFor`, `rpow_integrable_of_le_aemeasurable`, `hasLighterTail_of_rpow_integrable`, `thm1_C_sarmanov_case_i`, `thm1_C_sarmanov_case_ii`, `thm1_C_sarmanov` (Breiman's theorem for bivariate Sarmanov random vectors) |
| [`IntroTailResults.lean`](Papers/arxiv_2404_17404/IntroTailResults.lean) | Section 1 (Props. 1.A–1.B, Thms. 1.A–1.B, Rem. 1.1) | `prop1_A_dominatedVarying_iff_cutoff`, `prop1_B_i_longTailed_iff`, `prop1_B_ii_subexponential_iff`, `thm1_A_breiman_indep`, `thm1_B_denisov_zwart_indep`, `exists_slowlyVarying_satisfying_107_not_103` |
| [`CondDepDefs.lean`](Papers/arxiv_2404_17404/CondDepDefs.lean) | Section 2.1 (Def. 2.1, Props. 2.1, 2.4, Rem. 2.1(i)) | `condTailRatio`, `condTailLim`, `HasCondTailLim`, `IsCondDepWith`, `IsCondDep`, `rem2_1_extend_off_support`, `prop2_4_bddAbove`, `prop2_1_sarmanov_isCondDepWith`, `prop2_1_sarmanov_isCondDepWith_of_eventuallyEq`, `prop2_1_unamended_counterexample` |
| [`CondDepFrank.lean`](Papers/arxiv_2404_17404/CondDepFrank.lean) | Section 2.1 (Def. 2.2, Prop. 2.2) | `copulaCoupling`, `condTailLim_of_jointCdf_hasDerivAt`, `IsBivariateFrank`, `frankMeasure`, `prop2_2_frank_condTailLim`, `prop2_2_frank_isCondDepWith` |
| [`CondDepAMH.lean`](Papers/arxiv_2404_17404/CondDepAMH.lean) | Section 2.1 (Def. 2.3, Prop. 2.3) | `IsBivariateAMH`, `amhMeasure`, `prop2_3_amh_condTailLim`, `prop2_3_amh_isCondDepWith`, `prop2_3_amh_neg_one_pointwise`, `prop2_3_amh_neg_one_uniform`, `prop2_3_amh_neg_one_not_isCondDep`, `prop2_3_amh_neg_one` |
| [`CondDepConstructions.lean`](Papers/arxiv_2404_17404/CondDepConstructions.lean) | Section 2.1 (Props. 2.5–2.6) | `hasCondTailLim_sub_of_rightContinuous`, `prop2_5_diff_isCondDepWith`, `prop2_5_diff_indep_isCondDepWith`, `prop2_5_unbounded_counterexample`, `prop2_5_not_hasCondTailLim_counterexample`, `prop2_6_indep_implies_s_eq_one`, `prop2_6_s_eq_one_not_indep`, `exists_isCondDepWith_one_not_indepFun` |
| [`BreimanCD.lean`](Papers/arxiv_2404_17404/BreimanCD.lean) | Section 2.2 (Thm. 2.1) | `thm2_1_breiman_cd_case_ii`, `thm2_1_breiman_cd_case_i`, `thm2_1_breiman_cd` (Breiman's theorem under uniform conditional dependence) |
| [`BreimanCDCorollaries.lean`](Papers/arxiv_2404_17404/BreimanCDCorollaries.lean) | Section 2.2 (Corols. 2.1–2.4, Rem. 2.2, Ex. 2.1) | `corol2_1_sarmanov`, `corol2_2_frank`, `corol2_3_amh`, `corol2_4_diff`, `rem2_1_moment_bound_of_isCondDepWith`, `ex2_1_no_pos_mean_zero_kernel`, `ex2_1_moment_reduction_sarmanov`, `ex2_1_bivariate_sarmanov_witness_breiman_cd` |
| [`RiskModel.lean`](Papers/arxiv_2404_17404/RiskModel.lean) | Section 3 (Eqs. 3.1–3.6) | `discountedLossSum`, `finiteTimeRuinProb`, `infiniteTimeRuinProb`, `geomFactorSum`, `backwardDiscountedSum`, distributional equivalence, positive-part invariance |
| [`RiskModelConv.lean`](Papers/arxiv_2404_17404/RiskModelConv.lean) | Section 3 (Thm. 3.1 induction step) | `rpow_integral_approx_step`, `conv_prod_tail_step_of_prod_asymp`, `conv_prod_tail_step` (tail asymptotics for `(W + X) * Y` with `W` independent of `(X, Y)`) |
| [`RiskModelFinite.lean`](Papers/arxiv_2404_17404/RiskModelFinite.lean) | Section 3 (Thms. 3.1, 3.A) | `posPart_mul_tail_eq`, `backwardDiscountedSum_tail_asymp_of_prod_asymp`, `finiteTimeRuin_of_prod_asymp`, `backwardDiscountedSum_tail_asymp`, `thm3_1_finiteTimeRuin_cd_one`, `thm3_1_finiteTimeRuin_cd`, `thm3_A_finiteTimeRuin_sarmanov`, `thm3_1_unamended_counterexample` |
| [`RiskModelInfinite.lean`](Papers/arxiv_2404_17404/RiskModelInfinite.lean) | Section 3 (Thm. 3.2) | `rpow_integrable_of_le`, `infiniteTimeRuin_of_prod_asymp`, `thm3_2_infiniteTimeRuin_cd`, `thm3_2_unamended_moment_counterexample`, `thm3_2_unamended_rho_ge_one_counterexample` |
| [`RiskModelUniform.lean`](Papers/arxiv_2404_17404/RiskModelUniform.lean) | Section 3 (Thms. 3.2, 3.B) | `uniform_in_horizon_of_prod_asymp`, `thm3_2_uniform_in_horizon`, `thm3_B_infiniteTimeRuin_sarmanov`, `thm3_B_unamended_rho_ge_one_counterexample` |

## Refinements

See `## Formalization Notes` for a complete catalog of mathematical omissions and typographical
corrections in `arXiv:2404.17404v2` (support boundary points, atomlessness hypotheses for copula
derivatives, equation typos, right-continuity and boundedness conditions in Proposition 2.5,
sign-changing kernel witness in Example 2.1, unweighted Sarmanov ruin theorems 3.A–3.B, and
unweighted moment / geometric convergence hypotheses in Theorems 3.1–3.2), together with every
machine-checked counterexample and amended theorem proved in this development.

## Formalization Notes

The notes below record discrepancies between the compiled text of Zhaolei Cui and Yuebao Wang, *"A
Breiman's theorem for conditional dependent random vector and its applications to risk theory"*
(`arXiv:2404.17404v2`, `main.tex`) and the exact statements required
for mathematical validity in the formalization, together with machine-checked counterexamples and
amended theorems proved under standard Lean axioms.

1. **Right-interval support $D_Y^+$ vs. topological support $D_Y$ (`main.tex`, lines 222, 309)**
   - *Statement in source*: Definition 2.1 quantifies uniformly over $y \in D_Y \cap (0, \infty)$,
     where $D_Y$ is the topological support of $Y$, in the conditional tail ratio
     $\mathbb{P}(X > x \mid y \le Y < y + t) / \overline{F}(x) \to s(y)$ as $t \downarrow 0$.
   - *Mathematical issue*: If $y \in D_Y \cap (0, \infty)$ is the right endpoint of the support or
     an isolated atom from the right, then $\mathbb{P}(y \le Y < y + t) = 0$ for small $t > 0$, so
     the conditional probability is undefined. For example, for $Y \sim \mathrm{Uniform}(1, 2)$,
     $2 \in D_Y \cap (0, \infty)$ satisfies $\mathbb{P}(2 \le Y < 2 + t) = 0$ for every $t > 0$.
   - *Formalization and counterexample*:
     `ProbabilityTheory.exists_rightPosSupport_ssubset_posSupport` proves that the right-interval
     support $D_Y^+ = \{y > 0 : \forall t > 0,\, P_Y([y, y + t)) > 0\}$
     (`ProbabilityTheory.rightPosSupport`) can be strictly smaller than $D_Y \cap (0, \infty)$,
     and `rem2_1_extend_off_support` (`Papers/arxiv-2404.17404/CondDepDefs.lean`) shows that any
     admissible modulating function on $D_Y^+$ extends by $1$ outside $D_Y^+$ without affecting
     moments or conditional dependence.

2. **Atomlessness of $Y$ and $\theta = -1$ uniform convergence in Propositions 2.2 and 2.3 (`main.tex`, lines 397–539)**
   - *Statement in source*: Propositions 2.2 (bivariate Frank copula) and 2.3 (bivariate
     Ali–Mikhail–Haq copula) state that $(X, Y)$ is conditionally dependent for any marginal
     distributions $F, G$ with $y > 0$, and assert that for AMH with $\theta = -1$ the convergence
     to $s(y) = 2 \overline{G}(y)$ is uniform in $y > 0$.
   - *Mathematical issue*: First, differentiating the joint survival function $\overline{H}(x, y)$
     with respect to $\overline{G}(y)$ via $\mathbb{P}(Y \in [y, y + t)) = \overline{G}(y) -
     \overline{G}(y + t)$ requires $Y$ to be continuous/atomless (`NullSingletonClass (P.map Y)`);
     if $Y \equiv 1$ is a point mass, $\overline{G}(1) - \overline{G}(1 + t) = 0$ while
     $\mathbb{P}(Y \in [1, 1 + t)) = 1$, and Eq. (2.8) fails outside $D_Y^+$. Second, for AMH with
     $\theta = -1$, $s(y) = 2 \overline{G}(y) \to 0$ as $y \to \infty$, so the relative error
     $|\lim_{t \downarrow 0} \mathbb{P}(X > x \mid y \le Y < y + t) / (\overline{F}(x) s(y)) - 1|$
     is $(1 - 3 \overline{G}(y)^2 - 2 \overline{F}(x) \overline{G}(y)^3) \overline{F}(x) /
     (2 \overline{G}(y) (1 + \overline{F}(x) \overline{G}(y))^2)$, which exceeds $1$ whenever
     $\overline{G}(y) = \overline{F}(x)/8$ with $\overline{F}(x) < 1/10$.
   - *Formalization and counterexample*: `prop2_2_frank_isCondDepWith`
     (`Papers/arxiv-2404.17404/CondDepFrank.lean`) and `prop2_3_amh_isCondDepWith`
     (`Papers/arxiv-2404.17404/CondDepAMH.lean`) include `[NullSingletonClass (P.map Y)]`;
     `prop2_3_amh_neg_one_not_isCondDep` (`Papers/arxiv-2404.17404/CondDepAMH.lean`) proves
     `¬ IsCondDep P X Y` for any atomless AMH vector with $\theta = -1$ and infinite right endpoint
     of $X$, while `prop2_3_amh_neg_one_uniform` proves uniform convergence on bounded intervals
     $(0, y_0] \cap D_Y^+$.

3. **Typographical denominator in Eq. (2.6) (`main.tex`, line 466)**
   - *Statement in source*: Stated in Definition 2.3 and used in Proposition 2.3, Eq. (2.6) writes
     $\mathbb{P}(X \le x, Y \le y) = F(x) G(y) / (1 - \theta \overline{F}(x) \overline{G}(x))$
     with $\overline{G}(x)$ instead of $\overline{G}(y)$.
   - *Mathematical issue*: The Ali–Mikhail–Haq copula is
     $C(u, v) = u v / (1 - \theta (1 - u)(1 - v))$, which evaluates on $(F(x), G(y))$ to
     $F(x) G(y) / (1 - \theta \overline{F}(x) \overline{G}(y))$; writing $\overline{G}(x)$ in
     place of $\overline{G}(y)$ is a typographical slip.
   - *Formalization*: Corrected to $\overline{G}(y)$ in `IsBivariateAMH` and
     `prop2_3_amh_condTailLim` (`Papers/arxiv-2404.17404/CondDepAMH.lean`).

4. **Uniform positive lower bound on $s(y) = 1 + \theta d_1 \phi_2(y)$ in Proposition 2.1 (`main.tex`, lines 349–358)**
   - *Statement in source*: Proposition 2.1 assumes only $s(y) = 1 + \theta d_1 \phi_2(y) > 0$
     pointwise for $y > 0$ and $\lim_{x \to \infty} \phi_1(x) = d_1$.
   - *Mathematical issue*: When $\phi_1(x)$ is not eventually equal to $d_1$, dividing the additive
     remainder $\theta (\bar{\phi}_1(x) - d_1) \phi_2(y)$ by $s(y) = 1 + \theta d_1 \phi_2(y)$ yields
     a relative error proportional to $(\bar{\phi}_1(x) - d_1) \phi_2(y) / s(y)$, which blows up as
     $y \to \infty$ whenever $\inf_{y \in D_Y^+} s(y) = 0$. Specifically, for $X \sim \mathrm{Pareto}(1, 2)$,
     $\phi_1(x) = 1 - 2 F(x) \to -1$, $Y = e^Z - 1$ ($Z \sim \mathrm{Exp}(1)$),
     $\phi_2(y) = \frac{1}{2} - \frac{1}{1 + y}$, and $\theta = 2$, we have
     $s(y) = \frac{2}{1 + y} > 0$, yet $\frac{\mathrm{condTailLim}(x, y)}{\overline{F}(x)} =
     \frac{2}{1 + y} + x^{-2} (1 - \frac{2}{1 + y})$, so no function $s'$ can achieve uniform
     relative convergence over $y > 0$. By contrast, if $\phi_1(x) = d_1$ eventually as
     $x \to \infty$, then $\bar{\phi}_1(x) = d_1$ for all large $x$ and uniform relative convergence
     holds identically ($0 \le \varepsilon$) without any positive lower bound on $s(y)$.
   - *Formalization and counterexample*: `prop2_1_sarmanov_isCondDepWith`
     (`Papers/arxiv-2404.17404/CondDepDefs.lean`) includes
     `∃ c > 0, ∀ y ∈ rightPosSupport (P.map Y), c ≤ 1 + θ * d₁ * φ₂ y`;
     `prop2_1_sarmanov_isCondDepWith_of_eventuallyEq` (`Papers/arxiv-2404.17404/CondDepDefs.lean`)
     proves `IsCondDepWith` without any positive lower bound when `φ₁ =ᶠ[atTop] fun _ ↦ d₁`; and
     `prop2_1_unamended_counterexample` (`Papers/arxiv-2404.17404/CondDepDefs.lean`) refutes
     unamended Proposition 2.1 by proving `¬ IsCondDep P Prod.fst Prod.snd` for the explicit proper
     bivariate Sarmanov law above.

5. **Shifted integration limits, bounded support of $\eta$, and right-continuity in Proposition 2.5 and Corollary 2.4 (`main.tex`, lines 569–605, 749–753)**
   - *Statement in source*: For $(\xi - \eta, \eta)$ with $(\xi, \eta)$ conditionally dependent with
     modulating function $s_0$ continuous on $(0, \infty)$, Proposition 2.5 asserts that
     $(\xi - \eta, \eta)$ is conditionally dependent with $s(y) = s_0(y) / \mathbb{E}[s_0(\eta)]$,
     writing inner thresholds $\xi > x$ and $\xi > x - t$ without bounding $D_\eta^+$ or assuming
     threshold regularity of `condTailLim P ξ η (·) y`.
   - *Mathematical issue*:
     1. On $\{y \le \eta < y + t\}$, $\{\xi - \eta > x\} = \{\xi > x + \eta\}$ lies between
        $\{\xi > x + y + t\}$ and $\{\xi > x + y\}$, shifting thresholds upward rather than downward.
        Uniform relative convergence $\sup_{y \in D_\eta^+} |\overline{F_\xi}(x + y)/\overline{F_\xi}(x) - 1| \to 0$
        for long-tailed $\xi$ fails when $D_\eta^+$ is unbounded: for independent
        $\xi, \eta \sim \mathrm{Pareto}(1, 1)$, setting $y = x + 1$ gives
        $\mathrm{condTailLim}_{\xi - \eta, \eta}(x, y) / \overline{F_{\xi - \eta}}(x) \to 1/2$ while
        for fixed $y = 1$ the ratio tends to $1$, violating `IsCondDep`.
     2. Even when $\eta \sim \mathrm{Uniform}(1, 2)$ is bounded and independent of $\xi$ ($s_0 \equiv 1$
        continuous), if $\xi$ has an atom (e.g., $\xi = 1$ w.p. $1/2$ and $\mathrm{Pareto}(2, 1)$
        w.p. $1/2$), then at finite thresholds such as $x = -1/2$, $y = 3/2$, the right-interval
        ratio $\mathbb{P}(\xi - \eta > x \mid y \le \eta < y + t)$ converges to $1/2 \ne
        \mathbb{P}(\xi > x + y) = 1$, and by placing atoms of $\xi$ on an oscillating dyadic shell
        around $x + y$, `HasCondTailLim P (ξ - η) η x y` fails to exist altogether! Requiring
        right-continuity of $z \mapsto \mathrm{condTailLim}(P, \xi, \eta, z, y)$ closes the squeeze
        as $t \downarrow 0$, while `ContinuousOn s₀ (Set.Ioi 0)` guarantees continuity of $s$.
   - *Formalization and counterexamples*: `hasCondTailLim_sub_of_rightContinuous`,
     `prop2_5_diff_isCondDepWith` (proving `IsCondDepWith` and `ContinuousOn s (Set.Ioi 0)` from
     right-continuity of `condTailLim P ξ η (·) y` and `ContinuousOn s₀ (Set.Ioi 0)`), and
     `prop2_5_diff_indep_isCondDepWith` (`Papers/arxiv-2404.17404/CondDepConstructions.lean`),
     together with `corol2_4_diff` (`Papers/arxiv-2404.17404/BreimanCDCorollaries.lean`), establish
     the amended results; `prop2_5_unbounded_counterexample` refutes unamended Proposition 2.5 for
     unbounded $\eta$, and `prop2_5_not_hasCondTailLim_counterexample` refutes existence of the
     finite-$x$ conditional tail limit without right-continuity.

6. **Normalizing constant, kernel sign condition, and Sarmanov witness in Example 2.1 and Remark 2.2(ii) (`main.tex`, lines 714–732)**
   - *Statement in source*: Example 2.1 sets $\phi_2(y) = (1 + y)^{-1} - (\theta d_1)^{-1}$ for
     $y > 0$, writes $\theta = (d_1 \mathbb{E}(1 + 1/Y))^{-1}$, claims "there is a positive function
     $\phi_1(x)$ satisfying $\mathbb{E}[\phi_1(X)] = 0$, $\lim_{x \to \infty} \phi_1(x) = d_1$, and
     $\phi_1(x) \ge -(\theta - 1/d_1)^{-1}$", and invokes Corollary 2.1 to deduce Theorem 2.1 when
     $\mathbb{E}[Y^\alpha] = \infty$.
   - *Mathematical issue*:
     1. Mean-zero normalization $\mathbb{E}[\phi_2(Y)] = 0$ requires
        $\theta = \bigl(d_1 \mathbb{E}[(1 + Y)^{-1}]\bigr)^{-1}$ rather than
        $(d_1 \mathbb{E}[1 + 1/Y])^{-1}$, and kernel nonnegativity $1 + \theta \phi_1(x) \phi_2(y) \ge 0$
        for all $y > 0$ requires $-1/\theta \le \phi_1(x) \le d_1$.
     2. No strictly positive function $\phi_1 > 0$ on a probability space can satisfy
        $\mathbb{E}[\phi_1(X)] = 0$ (any mean-zero kernel $\phi_1$ must change sign).
     3. Moreover, because $s(y) = \theta d_1 / (1 + y) \to 0$ as $y \to \infty$ has zero infimum on
        unbounded support, general Proposition 2.1 / Corollary 2.1 does not apply to arbitrary
        $\phi_1 \to d_1$; however, choosing a sign-changing mean-zero kernel $\phi_1(x)$ that is
        *eventually constant* equal to $d_1$ (e.g., $\phi_1(x) = -1/10$ for $x \le 11$ and $1$ for
        $x > 11$ under $X \sim \mathrm{Pareto}(1, 1)$) yields `IsCondDepWith` via
        `prop2_1_sarmanov_isCondDepWith_of_eventuallyEq` without needing $\inf s > 0$.
     4. As noted in Remark 2.2(ii) (`main.tex`, line 729), for general Sarmanov vectors Theorems 1.C,
        3.A, and 3.B hold directly from the Sarmanov representation without continuity of $\phi_2$
        or a positive lower bound on $s$.
   - *Formalization and counterexample*: In `Papers/arxiv-2404.17404/BreimanCDCorollaries.lean`,
     `ex2_1_no_pos_mean_zero_kernel` refutes the existence of $\phi_1 > 0$ a.s. with
     $\mathbb{E}[\phi_1(X)] = 0$; `ex2_1_moment_reduction_sarmanov` proves the corrected
     normalization and moment reduction; and `ex2_1_bivariate_sarmanov_witness_breiman_cd` constructs
     a complete proper bivariate Sarmanov law ($X \sim \mathrm{Pareto}(1, 1)$,
     $Y = e^Z / (1 + Z)$ with $Z \sim \mathrm{Exp}(1)$, $\alpha = 1$) satisfying all hypotheses of
     Theorem 2.1 Case (i) ($\mathbb{E}[Y^{3/2} s(Y)] < \infty$) while $\mathbb{E}[Y] = \infty$.
     Furthermore, `thm3_A_finiteTimeRuin_sarmanov` (`Papers/arxiv-2404.17404/RiskModelFinite.lean`)
     and `thm3_B_infiniteTimeRuin_sarmanov` (`Papers/arxiv-2404.17404/RiskModelUniform.lean`) are
     proved under the exact Yang–Wang (2013) / Theorem 1.C hypotheses without extra assumptions on
     $\phi_2$ or $s$.

7. **Unweighted moment hypothesis $\mathbb{E}[Y^{\alpha + \varepsilon}] < \infty$ / $\mathbb{E}[Y^\alpha] < \infty$ in Theorems 3.1 and 3.2, and $\mathbb{E}[Y^\alpha] < 1$ in Theorems 3.2 and 3.B (`main.tex`, lines 816–845, 968–978)**
   - *Statement in source*: Theorem 3.1 asserts Eq. (3.5) for every $n \ge 1$ "under the conditions
     of Theorem 2.1" (which assume only the $s$-weighted moments
     $\mathbb{E}[Y^{\alpha + \varepsilon} s(Y)] < \infty$ or $\mathbb{E}[Y^\alpha s(Y)] < \infty$),
     and Theorems 3.B and 3.2 assert Eq. (3.7) and uniformity of Eq. (3.5) across all $n \ge 1$
     without requiring $\mathbb{E}[Y^\alpha] < \infty$ (in Theorem 3.2) or $\mathbb{E}[Y^\alpha] < 1$
     (in Theorems 3.B and 3.2).
   - *Mathematical issue*:
     1. For $n = 1$, $\psi_1(x) = \mathbb{P}(X_0 Y_0 > x)$ indeed satisfies Eq. (3.5) under the raw
        hypotheses of Theorem 2.1. However, for every horizon $n \ge 2$, the discounted loss sum
        contains $X_1 Y_1 Y_0$, where $W = X_1 Y_1$ satisfies
        $\overline{F_W}(x) \sim \mathbb{E}[Y_0^\alpha s(Y_0)] \overline{F}(x)$ and is *independent*
        of $Y_0$. By Breiman's theorem for independent factors, $\mathbb{P}(W Y_0 > x) /
        \overline{F}(x)$ involves the *unweighted* moment $\mathbb{E}[Y_0^\alpha]$ and diverges to
        $+\infty$ whenever $\mathbb{E}[Y_0^\alpha] = \infty$ (as happens in the i.i.d. lift of our
        Example 2.1 Sarmanov witness!). Thus both Theorem 3.1 ($n \ge 2$) and Theorem 3.2 fail under
        Theorem 2.1's $s$-weighted moment condition alone; unweighted integrability
        $\mathbb{E}[Y^{\alpha + \varepsilon}] < \infty$ (Case i) or $\mathbb{E}[Y^\alpha] < \infty$
        (Case ii) is required (which then implies the $s$-weighted moments automatically via boundedness
        of $s$, Remark 2.2(i)).
     2. In Theorems 3.B and 3.2, when $\mathbb{E}[Y^\alpha] \ge 1$, the geometric series
        $\sum_{i=1}^\infty (\mathbb{E}[Y^\alpha])^{i-1}$ diverges, $(1 - \mathbb{E}[Y^\alpha])^{-1}$
        is undefined or negative, and for $X_k \sim \mathrm{Pareto}(1, 1)$ independent of $Y_k \equiv 2$
        ($\alpha = 1$, $\mathbb{E}[Y_0] = 2 \ge 1$) we have $\psi(x) = 1$ for every $x \in \mathbb{R}$
        and $\psi_n(x) = 1$ for $n \ge \lceil x \rceil + 1$, giving a counterexample to both Eq. (3.7) and uniformity
        of Eq. (3.5) across $n \ge 1$.
   - *Formalization and counterexamples*:
     - Horizon $n = 1$ under raw Theorem 2.1 hypotheses: `thm3_1_finiteTimeRuin_cd_one`
       (`Papers/arxiv-2404.17404/RiskModelFinite.lean`).
     - Amended theorems under unweighted moments (and `∫ ω, (Y 0 ω) ^ α ∂P < 1` for infinite
       horizon): `thm3_1_finiteTimeRuin_cd` (`Papers/arxiv-2404.17404/RiskModelFinite.lean`),
       `thm3_2_infiniteTimeRuin_cd` (`Papers/arxiv-2404.17404/RiskModelInfinite.lean`), and
       `thm3_2_uniform_in_horizon` & `thm3_B_infiniteTimeRuin_sarmanov`
       (`Papers/arxiv-2404.17404/RiskModelUniform.lean`).
     - Counterexamples refuting the $s$-weighted moment hypothesis alone ($\mathbb{E}[Y_0] = \infty$,
       $\psi_n(x)/\overline{F}(x) \to +\infty$ for all $n \ge 2$, and $\psi(x)/\overline{F}(x) \to +\infty$):
       `thm3_1_unamended_counterexample` (`Papers/arxiv-2404.17404/RiskModelFinite.lean`) and
       `thm3_2_unamended_moment_counterexample` (`Papers/arxiv-2404.17404/RiskModelInfinite.lean`).
     - Counterexamples refuting $\mathbb{E}[Y^\alpha] \ge 1$:
       `thm3_2_unamended_rho_ge_one_counterexample` (`Papers/arxiv-2404.17404/RiskModelInfinite.lean`)
       and `thm3_B_unamended_rho_ge_one_counterexample`
       (`Papers/arxiv-2404.17404/RiskModelUniform.lean`).

## Source & Attribution

- **Title**: A Breiman's theorem for conditional dependent random vector and its applications to risk theory
- **Authors / Creators**: Zhaolei Cui, Yuebao Wang
- **Source**: `arXiv:2404.17404v2` (<https://arxiv.org/abs/2404.17404>)
- **Copyright**: Copyright © 2024 Zhaolei Cui and Yuebao Wang
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Warranty Disclaimer**: As provided under Section 5 of the CC BY 4.0 license, the original work
  and this adapted formalization are provided "as-is" without warranties or conditions of any kind,
  either express or implied.
- **Adaptation / Modification Notice**: This directory and [`Papers/arxiv-2404.17404.lean`](Papers/arxiv_2404_17404/)
  constitute an AI-generated Lean 4 formalization and accompanying documentation adapted from the
  above preprint, translating its definitions, theorems, and proofs into machine-checked Lean 4
  declarations.
- **Non-Endorsement**: Neither the original authors nor arXiv endorse this formalization or any
  adaptations made herein.
