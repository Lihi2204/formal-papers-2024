# Formalization of *The Ross-Darboux-Stieltjes Integral* (`arXiv:2405.18341v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of David Cruz-Uribe, OFS and Jacob
Glidewell, *"The Ross-Darboux-Stieltjes Integral"* (`arXiv:2405.18341v1`, May 27, 2024), proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside
`namespace Papers.arxiv_2405_18341` and exported through `Papers/arxiv_2405_18341.lean`.

## Formalization Notes

The notes below record two statement discrepancies identified while formalizing David Cruz-Uribe, OFS
and Jacob Glidewell, *"The Ross-Darboux-Stieltjes Integral"*, `arXiv:2405.18341v1` (`ThesisAMSart.tex`,
May 27, 2024), together with minor proof/expository notes. For each statement discrepancy, the
formalization includes both a compiling counterexample satisfying all standing and local assumptions
of the paper and the corresponding sharp amended theorem.

---

### 1. Endpoint Condition in Left/Right-Continuous Integrator Normalization (Corollary 7.10)

- **Source location**: `arXiv:2405.18341v1`, `ThesisAMSart.tex`, Section 7, Corollary 7.10
  (lines 1363–1371; proof on lines 1373–1402).
- **Description**: Corollary 7.10 states that if $\alpha \in BV[a, b]$ has discontinuity set
  $\{x_i\}$, $\alpha$ is not discontinuous at $b$, and $\beta \in BV[a, b]$ satisfies
  $\alpha(x) = \beta(x)$ for all $x \neq x_i$ and $\beta(x_i) = \beta(x_i-)$ for every $i$, then
  $f \in RDS_\alpha[a, b] \iff f \in RDS_\beta[a, b]$ with equal integrals (and symmetrically when
  $\alpha$ is not discontinuous at $a$ and $\beta$ is right continuous). In the prose immediately
  preceding Corollary 7.10 (line 1361), the authors note that *"the values of $\alpha$ at its
  discontinuities in the interior of $[a, b]$ do not affect the integral"*, and in line 1375 of the
  proof write *"Since $S_R\alpha$ is reduced, we have that $a \notin \{x_i\}$"*. However, $\{x_i\}$
  is the full discontinuity set of $\alpha$ on $[a, b]$, rather than the saltus set of $S_R\alpha$:
  when $\alpha$ has a right-hand jump at the left endpoint $a$ ($\alpha(a+) \neq \alpha(a)$), $a$
  belongs to $\{x_i\}$ even though $c_i = \alpha(a) - \alpha(a-) = 0$, allowing a left-continuous
  function $\beta$ on $[a, b]$ (for which $\beta(a-) = \beta(a)$ automatically) to take $\beta(a) =
  \alpha(a+) \neq \alpha(a)$ and thereby alter $\mu_\alpha(\{a\}) = \alpha(a+) - \alpha(a)$ to
  $\mu_\beta(\{a\}) = 0$.
- **Counterexample (`Papers/arxiv_2405_18341/Integrability.lean`)**: On $[0, 1]$, take $\alpha =
  H_0$ ($\alpha(0) = 0$ and $\alpha(x) = 1$ for $x > 0$), $\beta \equiv 1$, and $f \equiv 1$. Then
  $\alpha, \beta \in BV[0, 1]$, $\alpha$ is continuous at $1$ (its sole discontinuity on $[0, 1]$ is
  $x_1 = 0$), $\alpha(x) = 1 = \beta(x)$ for all $x \in [0, 1] \setminus \{0\}$, and $\beta$ is
  constant (hence left continuous everywhere, with $\beta(0) = 1 = \beta(0-)$), yet
  \[
    \int_0^1 1 \, d\alpha = 1 \neq 0 = \int_0^1 1 \, d\beta.
  \]
  This is formalized in `Papers.arxiv_2405_18341.wlogLeftContinuity_counterexample`.
- **Amended statements (`Papers/arxiv_2405_18341/Integrability.lean`)**: Adding the endpoint
  agreement $\beta(a) = \alpha(a)$ in the left-continuous case (and symmetrically $\beta(b) =
  \alpha(b)$ in the right-continuous case — both of which hold automatically when $\alpha$ is
  modified only at interior discontinuities in $(a, b)$ or when $\alpha$ is continuous at both
  endpoints) makes $\alpha - \beta$ equal on $[a, b]$ to the difference of two reduced saltus
  functions and restores both the integrability equivalence and equality of integrals. See
  `Papers.arxiv_2405_18341.rdsIntegrableOn_iff_of_eqOn_compl_discontSet_left`,
  `Papers.arxiv_2405_18341.rdsIntegral_eq_of_eqOn_compl_discontSet_left`,
  `Papers.arxiv_2405_18341.rdsIntegrableOn_iff_of_eqOn_compl_discontSet_right`,
  `Papers.arxiv_2405_18341.rdsIntegral_eq_of_eqOn_compl_discontSet_right`, and the two-endpoint
  corollaries
  `Papers.arxiv_2405_18341.rdsIntegrableOn_iff_of_eqOn_compl_discontSet_left_endpoints`,
  `Papers.arxiv_2405_18341.rdsIntegral_eq_of_eqOn_compl_discontSet_left_endpoints`,
  `Papers.arxiv_2405_18341.rdsIntegrableOn_iff_of_eqOn_compl_discontSet_right_endpoints`, and
  `Papers.arxiv_2405_18341.rdsIntegral_eq_of_eqOn_compl_discontSet_right_endpoints`.

---

### 2. Introductory Preview vs. Section 7 Formulation of the RDS–Lebesgue Criterion (Theorem 1.5)

- **Source location**: `arXiv:2405.18341v1`, `ThesisAMSart.tex`, Section 1, Theorem 1.5
  (RDS-Lebesgue Criterion, lines 173–175), compared with Section 7, Definition 7.11
  (lines 1410–1415), Remark 7.12 (lines 1417–1419), and Theorem 7.13 (lines 1421–1423).
- **Description**: In the introductory overview, Theorem 1.5 abbreviates the criterion by stating
  that for $f \in B[a, b]$ and $\alpha \in BV[a, b]$, $f \in RDS_\alpha[a, b]$ if and only if the
  discontinuity set of $f$ in $[a, b]$ has $\alpha$-measure $0$. As Remark 7.12 later observes,
  Definition 7.11 defines $\alpha$-measure $0$ for $\alpha \in I[a, b]$ via open covers $\sum_i
  \mu_\alpha(I_i) < \varepsilon$ and therefore detects point masses $\mu_\alpha(\{x_0\}) > 0$; a
  common jump discontinuity of $f$ and $\alpha$ has positive $\alpha$-measure even though saltus
  integrators integrate every bounded function (Theorem 7.8). In Section 7, Theorem 7.13
  states and proves the exact criterion using the continuous saltus parts
  $G(P\alpha)$ and $G(N\alpha)$ of the positive and negative variations of $\alpha$.
- **Counterexample (`Papers/arxiv_2405_18341/LebesgueMeasure.lean`)**: On $[-1, 1]$, taking $f =
  \alpha = H_1 \in I[-1, 1] \subseteq BV[-1, 1]$ gives $H_1 \in RDS_{H_1}[-1, 1]$ (as a step
  function, matching Example 9.8), whereas the discontinuity set $\{0\}$ of $H_1$ on $[-1, 1]$ has
  $H_1$-measure $1 \neq 0$. This is formalized in
  `Papers.arxiv_2405_18341.heavisideFun_one_rdsIntegrableOn_not_hasAlphaMeasureZero`.
- **Formalized criterion (`Papers/arxiv_2405_18341/Integrability.lean`)**: Section 7's Theorem 7.13
  is formalized faithfully in
  `Papers.arxiv_2405_18341.rdsIntegrableOn_iff_hasAlphaMeasureZero_continuousPart` (and for
  monotone integrators in
  `Papers.arxiv_2405_18341.rdsIntegrableOn_iff_hasAlphaMeasureZero_continuousPart_of_monotoneOn`).

---

### Minor Proof and Typographical Notes (No Statement Changes)

- **Section 9, Example 9.8 (line 2017)**: The concluding line of the
  proof writes $H_1 \notin RS_\alpha[-1, 1]$ as a minor typographical slip for $H_1 \notin
  mRS_\alpha[-1, 1]$, matching the statement on line 2003
  (`Papers.arxiv_2405_18341.rdsIntegrableOn_and_not_mrsIntegrableOn_heavisideFun_one` in
  `Papers/arxiv_2405_18341/ModifiedRiemann.lean`).
- **Section 9, Theorem 9.11 (lines 2049–2050)**: In the forward implication
  $RDS_\alpha[a, b] \subseteq RPS_\alpha[a, b]$, setting $\mathcal{P}_\varepsilon = \mathcal{P}$
  directly need not force $v(x) \le r(x) \le u(x)$ on an open subcell $J_j$ of a refinement
  $\mathcal{Q}$ when the sample point $x_j^* \in \overline{J}_j$ is chosen to be an endpoint landing
  on a jump node of $u$ or $v$. Theorem 9.11 itself holds unchanged and is proved cleanly in
  `Papers/arxiv_2405_18341/RiemannVariants.lean`
  (`Papers.arxiv_2405_18341.rdsIntegrableOn_iff_rpsIntegrableOn` and
  `Papers.arxiv_2405_18341.rdsIntegral_eq_rpsIntegral`) via $\alpha$-mesh refinement.

## Source & Attribution

- **Title**: *The Ross-Darboux-Stieltjes Integral*
- **Authors**: David Cruz-Uribe, OFS and Jacob Glidewell (Department of Mathematics, University of
  Alabama)
- **Copyright**: Copyright © 2024 David Cruz-Uribe, OFS and Jacob Glidewell, retained under the
  Creative Commons Attribution 4.0 International license.
- **Source**: [https://arxiv.org/abs/2405.18341](https://arxiv.org/abs/2405.18341), formalized from
  version `arXiv:2405.18341v1` (dated May 27, 2024; posted May 28, 2024).
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (full legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: Pursuant to Section 5 of `CC BY 4.0`
  ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)),
  the licensed source work is provided "as-is" and "as-available", without warranties of any kind.
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2405_18341/`, the root
  export module `Papers/arxiv_2405_18341.lean`, and the accompanying `README.md`
  files are an AI-generated mathematical formalization adapted from `arXiv:2405.18341v1` by
  translating its definitions, theorems, examples, and proofs into Lean 4. No endorsement by, or
  affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, proposition, lemma, theorem, corollary, and counterexample across Sections 1–9 of
`arXiv:2405.18341v1` is formalized unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) on real intervals `[a, b] ⊆ ℝ` (`a < b`), using Mathlib's
canonical real-analysis and measure-theory types (`BoundedVariationOn`, `MonotoneOn`,
`ContinuousOn`, `StieltjesFunction.measure`, and `BoundedVariationOn.vectorMeasure`), with no custom
axioms, `sorry`s, or external megatheorems:

1. **Step-function and general Ross-Darboux-Stieltjes integration**: Ross `α`-lengths on open cells
   `(c, d)` (`α(d-) - α(c+)`) and singletons `{x}` (`α(x+) - α(x-)`), partition-invariant step
   integrals, upper and lower RDS integrals for monotone integrators, extension to general
   integrators of bounded variation via differences of monotone functions, decomposition invariance,
   canonical `Pα, Nα` reduction, and equivalence with Ross's original upper/lower-sum integral.
2. **Algebraic, order, and convergence theory**: linearity in both integrand and integrator,
   adjacent-interval additivity, monotonicity, lattice closure (`f⁺, f⁻, |f|, max, min`), total
   variation triangle bounds, uniform convergence in the integrand, and `BV`-norm convergence in the
   integrator.
3. **Saltus theory, Lebesgue criterion, and integration by parts**: countable saltus sets, reduced
   left- and right-continuous saltus functions, the canonical decomposition `f = Gf + S_L f + S_R f`
   for `f ∈ BV[a, b]`, integrability of all `BV` integrands, point-mass evaluation against reduced
   saltus integrators (including the Dirichlet function), left/right-continuous integrator
   normalizations (with a sharp endpoint condition documented in `## Formalization Notes`), the full
   RDS–Lebesgue criterion in terms of `G(Pα)`- and `G(Nα)`-measure zero, and generalized integration
   by parts with the balanced-jump correction term `A_{α,β}(t)`.
4. **Bounded Convergence Theorem and comparisons with classical and Lebesgue–Stieltjes integrals**:
   Luxemburg's continuous lower approximation and Dini's theorem for decreasing nonnegative lower
   RDS integrals, the full RDS Bounded Convergence Theorem for `α ∈ BV[a, b]`, the interior
   Darboux-Stieltjes Lebesgue criterion, necessary and sufficient jump-cancellation conditions for
   agreement of the RDS and interior DS integrals, separation from the mesh-based modified
   Riemann-Stieltjes (`mRS`) integral, equivalence with the Ross-Pollard-Stieltjes (`RPS`) and
   `α`-mesh Ross-Riemann-Stieltjes (`RRS`) integrals for monotone integrators, and agreement with
   the Borel Lebesgue-Stieltjes integral (both positive Stieltjes measures for `α ∈ I[a, b]` and
   signed vector measures for `α ∈ BV[a, b]`).

Two minor statement discrepancies in `arXiv:2405.18341v1` (the introductory preview of the
RDS–Lebesgue criterion in Section 1 vs. Theorem 7.13, and an endpoint jump condition in Corollary
7.10) are documented with compiling counterexamples and sharp amended theorems in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section(s) | Module | Key Formalized Contents |
|:--- |:--- |:--- |
| Sections 2–4, 6 | `Papers/arxiv_2405_18341/BoundedVariation.lean` | `heavisideFun`, `variationFun`, `posVariationFun`, `negVariationFun`, Jordan decomposition, `bvNorm`, `TendstoBVNorm` |
| Sections 2–3 | `Papers/arxiv_2405_18341/OneSidedLimits.lean` | `iccExtendFun`, `leftLimIcc`, `rightLimIcc`, shifted Heaviside limits, classical and Ross `α`-lengths (`alphaLengthIoo`, `alphaLengthSingleton`, `alphaLengthIcc`) |
| Section 2 | `Papers/arxiv_2405_18341/Partitions.lean` | `IntervalPartition`, `openCell`, `closedCell`, `pointSet`, `ofFinset`, `trivial`, `uniform`, `mesh` |
| Section 2 | `Papers/arxiv_2405_18341/PartitionRefinement.lean` | `IsRefinement`, `commonRefinement`, `insertPt`, `induction_insert`, `restrictLeft`, `restrictRight`, `append`, `mkStep` |
| Sections 2, 4, 7, 9 | `Papers/arxiv_2405_18341/StepFunctions.lean` | `IsStepOnPartition`, `IsStepFun`, `glueStepFun`, step brackets, `bestFitUpper`/`bestFitLower`, `IsRiemannStep`, `dirichletFun` |
| Section 7 | `Papers/arxiv_2405_18341/Saltus.lean` | `SaltusSet`, `saltusFun`, `IsReduced`, `IsReducedSaltusFun`, `partialSum`, `approxFun`, uniform and `BV`-norm convergence |
| Section 7 | `Papers/arxiv_2405_18341/SaltusLimits.lean` | Explicit series formulas, endpoint evaluations, monotonicity, and one-sided limits of saltus functions |
| Section 7 | `Papers/arxiv_2405_18341/SaltusDecomposition.lean` | `leftSaltus`, `rightSaltus`, `continuousPart`, `saltus_decomposition_eq`, `exists_reduced_saltus_decomposition`, monotone preservation |
| Section 3 | `Papers/arxiv_2405_18341/StepIntegral.lean` | `rdsStepIntegralWith`, `rdsStepIntegral`, partition invariance, Heaviside/constant formulas, linearity, additivity, monotonicity |
| Section 4 | `Papers/arxiv_2405_18341/StepAndRDS.lean` | `rdsLowerIntegral`, `rdsUpperIntegral`, `RDSIntegrableMono`, `RDSIntegrableOn`, `rdsIntegral`, RDS criterion, decomposition invariance, `Pα`/`Nα` characterization |
| Section 1 | `Papers/arxiv_2405_18341/ClassicalIntegrals.lean` | Classical Riemann-Stieltjes (`RSIntegrableOn`, `rsIntegral`), exterior DS (`ExtDSIntegrableOn`, `extDSIntegral`), Ross upper/lower sums (`RossDSIntegrableOn`, `rossDSIntegral`) |
| Sections 2–3 | `Papers/arxiv_2405_18341/DarbouxStep.lean` | Interior Darboux-Stieltjes step integral (`dsStepIntegralWith`, `dsStepIntegral`), partition invariance, Heaviside evaluation, variation bounds |
| Section 2 | `Papers/arxiv_2405_18341/DarbouxStieltjes.lean` | Interior Darboux-Stieltjes integral (`DSIntegrableOn`, `dsIntegral`), Jordan reduction, integrator linearity, `BV`-norm convergence, continuous integrands |
| Section 9 | `Papers/arxiv_2405_18341/DarbouxHeaviside.lean` | Interior Darboux-Stieltjes integrability and evaluation against shifted Heaviside integrators `H_0(x - x_0)` and `H_1(x - x_0)` |
| Sections 4–5 | `Papers/arxiv_2405_18341/Properties.lean` | Equivalence `RDS ↔ RossDS`, integrand/integrator linearity, interval additivity, monotonicity, lattice operations, variation bounds |
| Sections 4, 6–7 | `Papers/arxiv_2405_18341/ConvergenceAndSaltus.lean` | Uniform and `BV`-norm convergence theorems, continuous integrand/integrator agreements with `DS`, Heaviside and reduced saltus integrators, `Gα` reduction |
| Sections 1, 7, 9 | `Papers/arxiv_2405_18341/LebesgueMeasure.lean` | `stieltjesMeasureMono`, `stieltjesVectorMeasure`, `discontSet`, `HasAlphaMeasureZero`, `heavisideFun_one_rdsIntegrableOn_not_hasAlphaMeasureZero` |
| Sections 7, 9 | `Papers/arxiv_2405_18341/LebesgueEquivalence.lean` | `exists_monotone_step_approx`, `rdsIntegral_eq_setIntegral_stieltjesMeasureMono`, `rdsIntegral_eq_setIntegral_stieltjesVectorMeasure`, continuous monotone Lebesgue criterion |
| Section 7 | `Papers/arxiv_2405_18341/Integrability.lean` | `rdsIntegrableOn_of_boundedVariationOn`, endpoint normalization counterexample and sharp left/right-continuous normalizations, full `RDS`-Lebesgue criterion |
| Section 7 | `Papers/arxiv_2405_18341/IntegrationByParts.lean` | `ibpCorrection`, continuous/cross/saltus IBP lemmas, `rdsIntegral_integration_by_parts`, `ibp_nondegenerate_witness` |
| Sections 1, 8 | `Papers/arxiv_2405_18341/BoundedConvergence.lean` | `exists_continuousOn_le_and_rdsLowerIntegral_lt`, `tendsto_rdsLowerIntegral_zero_of_antitone`, `tendsto_rdsIntegral_of_dominated_bounded`, `bct_nondegenerate_witness` |
| Section 9 | `Papers/arxiv_2405_18341/DSComparison.lean` | Interior `DS` saltus evaluation, `dsIntegrableOn_iff_hasAlphaMeasureZero_and_oneSidedLimits`, `dsIntegrableOn_and_rdsIntegral_eq_dsIntegral_iff`, opposite-continuity and disjoint-discontinuity `RDS = DS` theorems |
| Section 9 | `Papers/arxiv_2405_18341/ModifiedRiemann.lean` | Modified Riemann-Stieltjes (`MRSIntegrableOn`, `mrsIntegral`), `not_mrsIntegrableOn_heavisideFun_one`, Ross-Pollard-Stieltjes (`RPSIntegrableOn`, `rpsIntegral`) |
| Section 9 | `Papers/arxiv_2405_18341/RiemannVariants.lean` | `alphaMesh`, `exists_alphaMesh_lt`, `RRSIntegrableOn`, `rrsIntegral`, `rdsIntegrableOn_iff_rpsIntegrableOn`, `rdsIntegrableOn_iff_rrsIntegrableOn` |
