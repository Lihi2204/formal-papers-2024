# BudgetIV: Optimal Partial Identification of Causal Effects with Mostly Invalid Instruments

## Formalization Notes

All items below concern compiled source statements in `AISTATS2025_final.tex` and its `\input`ted `IndividualSections/*.tex` files (`arXiv:2411.06913v1`). Each entry cites the exact source location, summarizes the mathematical discrepancy, and links to a compiling Lean counterexample and amended statement verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Completeness (`IsPComplete`) and Relaxed Association for Minimality (`Section 2.2`, `Definitions 2–3`, `Theorem 2`, `Appendix A.2`)

- **Source location**: `IndividualSections/2Problem_setup.tex` (`def:Completeness`, `def:minmality`, `thm:Optimal solution map`) and `IndividualSections/8Appendix.tex` (`app:Proof of Optimality`).
- **Note**:
  1. **Constraint satisfaction and full-distribution completeness (`IsPComplete`)**: Literal Definition 2 (`def:Completeness`) requires only that for every $q \in \mathcal{T}(c^*, s^*)$ there exist a model $m_q \in \mathcal{M}$ with $q(m_q) = q$ and $s(P_{m_q}) = s^*$, omitting both that $m_q$ must satisfy the background constraint $c^*(m_q) = 1$ (`IsConstraintComplete`) and that $m_q$ must match the entire observable law $P_{m_q} = P_{m^*}$ (`IsPComplete`, as implicitly used in Appendix A.2). Under literal Definition 2 (even with constraint satisfaction added), the trivial constant statistic $s'(P) = ()$ admits a sound and complete solution map that is not at least as informative as $s(P) = (\bm{\beta}_{\bm{\Phi}}, \bm{\beta}_{\bm{y}})$, giving a counterexample to Definition 3 / Theorem 2 without $P$-completeness.
  2. **Relaxed association for minimality**: Theorem 2 (`thm:Optimal solution map`) states minimality over all structural equation models $\mathcal{M}$ consistent with Eqs. (1)–(3) without assuming relaxed association (B1), $\bm{\beta}_{\bm{\Phi}} \neq \bm{0}$. When $\bm{\beta}_{\bm{\Phi}} = \bm{0}$, the affine residual $h(\bm{\theta}) = \bm{\beta}_{\bm{y}}$ does not depend on $\bm{\theta}$, so $s'(\bm{\beta}_{\bm{\Phi}}, \bm{\beta}_{\bm{y}}) = (\bm{\beta}_{\bm{\Phi}}, \mathbb{I}[\bm{\beta}_{\bm{\Phi}} \neq \bm{0}]\,\bm{\beta}_{\bm{y}})$ supports a sound and $P$-complete solution map while discarding $\bm{\beta}_{\bm{y}}$ whenever $\bm{\beta}_{\bm{\Phi}} = \bm{0}$.
- **Lean counterexamples & amended theorems**:
  - [`exists_trivial_unit_not_informative`](Papers/arxiv_2411_06913/ProblemSetup.lean): constructs two explicit two-point structural equation models sharing $s'(P) = ()$ with distinct causal parameters and distinct $\bm{\beta}_{\bm{y}}$, proving `IsSound`, `IsConstraintComplete`, and `IsComplete` for a `Unit`-valued map while giving a counterexample to `AtLeastAsInformative`.
  - [`exists_not_minimal_without_relaxedAssoc`](Papers/arxiv_2411_06913/ProblemSetup.lean): constructs explicit models $m_1, m_2$ with $\bm{\beta}_{\bm{\Phi}} = \bm{0}$ and $\bm{\beta}_{\bm{y}}(m_1) \neq \bm{\beta}_{\bm{y}}(m_2)$, proving `IsSound`, `IsPComplete`, and `¬ AtLeastAsInformative` for $s'$ over `Set.univ`.
  - [`solutionMap_isPComplete`](Papers/arxiv_2411_06913/ProblemSetup.lean), [`solutionMap_isPMinimal_of_relaxedAssoc`](Papers/arxiv_2411_06913/ProblemSetup.lean), and [`optimal_solutionMap`](Papers/arxiv_2411_06913/ProblemSetup.lean): prove soundness, $P$-completeness, completeness, and $P$-minimality once restricted to `{m | RelaxedAssoc m}`.

---

### 2. Restricted-Class Completeness Hypothesis and Logistic Section Interval (`Appendix B.1`, `Theorem 5`, `Corollary 5.1`, `Appendix B.1.1`)

- **Source location**: `IndividualSections/8Appendix.tex` (`thm:n and c condition for optimality`, `app coly: restricted outcome domain`, `app:counterexample codomain`, Eq. (6)).
- **Note**:
  1. **Nonzero-feature requirement for necessity of surjective sections**: Theorem 5 and Corollary 5.1 state that over a restricted SEM class $\mathcal{M}'$, $\mathcal{T}$ remains complete if and only if every section $g_y(\bm{z}, \cdot)$ is onto $\mathbb{R}$, and in particular fails to be complete whenever $\Omega_Y$ is bounded (or $\{0, 1\}$). When $\bm{\Phi}(\bm{x}) = \bm{0}$ everywhere on the support, however, $\bm{\theta}$ decouples completely from $Y = \bm{\theta} \cdot \bm{\Phi}(\bm{X}) + g_y(\bm{Z}, \bm{\epsilon}_y)$, so $\mathcal{T}$ remains both $P$-complete and complete even with binary outcomes $\Omega_Y = \{0, 1\}$ and non-surjective sections.
  2. **Sign in logistic-section interval bounds**: In `app:counterexample codomain`, solving $y = \theta\,\Phi(\bm{x}) + \frac{a}{1 + e^{-\epsilon_y}}$ for $a > 0$ and $\Phi(\bm{x}) > 0$ (where $\frac{1}{1 + e^{-\epsilon_y}} \in (0, 1)$, and noting the exponent sign in Eq. (6)) yields $\theta \in \left(\frac{y - a}{\Phi(\bm{x})}, \frac{y}{\Phi(\bm{x})}\right)$ rather than $\left[\frac{y}{\Phi(\bm{x})}, \frac{y + a}{\Phi(\bm{x})}\right]$.
- **Lean counterexample & amended theorems**:
  - [`exists_complete_bounded_outcome_of_zero_phi`](Papers/arxiv_2411_06913/ProblemSetup.lean): exhibits a restricted SEM class with $\bm{\Phi} = \bm{0}$, binary outcome domain $\Omega_Y = \{0, 1\}$, and two-valued section `gY z b = if b then 1 else 0` satisfying both `IsPComplete` and `IsComplete`.
  - [`not_isPComplete_of_missing_section_value`](Papers/arxiv_2411_06913/ProblemSetup.lean), [`not_isComplete_of_missing_section_value`](Papers/arxiv_2411_06913/ProblemSetup.lean), [`not_isPComplete_of_bounded_outcome`](Papers/arxiv_2411_06913/ProblemSetup.lean), and [`not_isPComplete_of_binary_outcome`](Papers/arxiv_2411_06913/ProblemSetup.lean): prove the repaired necessity statements under an observable atom with $\bm{\Phi}(\bm{x}_0) \neq \bm{0}$ (plus relaxed association and bounded $\Omega_{\bm{Z}}$ for `IsComplete`).
  - [`logistic_outcome_bounds`](Papers/arxiv_2411_06913/ProblemSetup.lean) and [`logistic_outcome_bounds_real`](Papers/arxiv_2411_06913/ProblemSetup.lean): prove `(y - a) / Φ x 0 < θ 0 ∧ θ 0 < y / Φ x 0` for $a > 0$ and $\Phi(\bm{x})_0 > 0$.

---

### 3. $L_0$-Norm Cardinality Bounds and Point-Identification Thresholds (`Section 3.2`, `Theorem 3`, `Corollaries 3.1–3.2`, `Appendix A.3`)

- **Source location**: `IndividualSections/3The_BudgetIV_algorithm.tex` (`thm:n-point identifiability`, Corollary 3.1, `coly:n-point identification scalar phi`) and `IndividualSections/8Appendix.tex` (`app: Proof of n point identifiability etc`).
- **Note**:
  1. **Inverted denominators ($d_{\bm{Z}} - b$ vs. $b$) and missing general-position / $b \geq d_{\bm{\Phi}}$ hypotheses**: By definition in Section 2.3, $\bm{\Gamma}(0, b)$ requires at least $b$ candidate instruments to be valid ($\lvert \{i : \gamma_{g_i} = 0\} \rvert \geq b$, so at most $d_{\bm{Z}} - b$ are invalid). In Theorem 3 and Corollary 3.2, the denominators invert $b$ and $d_{\bm{Z}} - b$, writing
     $$\frac{d_{\bm{Z}}!}{(d_{\bm{\Phi}}-1)!(d_{\bm{Z}}-d_{\bm{\Phi}}+1)!}\left\lfloor \frac{d_{\bm{Z}}-d_{\bm{\Phi}}+1}{d_{\bm{Z}}-b-d_{\bm{\Phi}}+1}\right\rfloor \quad \text{and} \quad \left\lfloor \frac{d_{\bm{Z}}}{d_{\bm{Z}}-b}\right\rfloor$$
     instead of the sharp bounds $\binom{d_{\bm{Z}}}{d_{\bm{\Phi}}-1}\lfloor \frac{d_{\bm{Z}}-d_{\bm{\Phi}}+1}{b-d_{\bm{\Phi}}+1}\rfloor \leq \binom{d_{\bm{Z}}}{d_{\bm{\Phi}}}$ and $\lfloor \frac{d_{\bm{Z}}}{b}\rfloor$. When $b < d_{\bm{Z}} - b$, the literal formulas underestimate the maximum number of solutions; when $b \geq d_{\bm{Z}} - d_{\bm{\Phi}} + 1$ (or $b = d_{\bm{Z}}$), their denominators vanish or become negative. Furthermore, for $d_{\bm{\Phi}} > 1$, strong association (B$1^*$) does not guarantee a finite solution set unless $b \geq d_{\bm{\Phi}}$ and every $d_{\bm{\Phi}}$ columns of $\bm{\beta}_{\bm{\Phi}}$ are linearly independent (`InGeneralPosition`).
  2. **Reversed scalar point-identification condition and over-broad multidimensional impossibility**: Corollary 3.2 writes $b < d_{\bm{Z}}/2$ instead of $b > d_{\bm{Z}}/2$ (`d_Z < 2 * b`) for scalar point identification. Corollary 3.1 states that no value of $b$ guarantees $t \leq 1$ when $d_{\bm{\Phi}} > 1$; in general position, point identification holds whenever $2b > d_{\bm{Z}} + d_{\bm{\Phi}} - 1$ (and under (B$1^*$) alone at $b = d_{\bm{Z}}$).
- **Lean counterexamples & amended theorems**:
  - [`exists_thm3_counterexample_sem`](Papers/arxiv_2411_06913/CardinalityBounds.lean): explicit product-Rademacher `StructuralEqModel` ($d_{\bm{Z}} = 6, d_{\bm{\Phi}} = 2, b = 2$) satisfying `StrongAssoc` and `RelaxedExog` whose $L_0$ solution set has cardinality `15` while the literal formula evaluates to `6`.
  - [`exists_cor32_counterexample_sem`](Papers/arxiv_2411_06913/CardinalityBounds.lean): explicit product-Rademacher `StructuralEqModel` ($d_{\bm{Z}} = 4, d_{\bm{\Phi}} = 1, b = 1 < 4/2$) whose $L_0$ solution set has cardinality `4` while the literal formula gives `1`.
  - [`exists_cor31_counterexample_sem`](Papers/arxiv_2411_06913/CardinalityBounds.lean): explicit product-Rademacher `StructuralEqModel` ($d_{\bm{Z}} = 4, d_{\bm{\Phi}} = 2, b = 3$) satisfying `StrongAssoc`, `InGeneralPosition`, and `RelaxedExog` whose $L_0$ solution set has cardinality `1`.
  - [`ncard_l0SolutionSet_le_choose`](Papers/arxiv_2411_06913/CardinalityBounds.lean), [`ncard_l0SolutionSet_le_line_bound`](Papers/arxiv_2411_06913/CardinalityBounds.lean), [`exists_ncard_l0SolutionSet_eq_choose`](Papers/arxiv_2411_06913/CardinalityBounds.lean), [`ncard_l0SolutionSet_scalar_le`](Papers/arxiv_2411_06913/CardinalityBounds.lean), [`exists_ncard_l0SolutionSet_scalar_eq`](Papers/arxiv_2411_06913/CardinalityBounds.lean), [`ncard_l0SolutionSet_scalar_le_one_of_two_mul_gt`](Papers/arxiv_2411_06913/CardinalityBounds.lean), [`ncard_l0SolutionSet_le_one_of_two_mul_gt`](Papers/arxiv_2411_06913/CardinalityBounds.lean), [`ncard_l0SolutionSet_full_le_one`](Papers/arxiv_2411_06913/CardinalityBounds.lean), and [`exists_two_mem_l0SolutionSet_of_two_mul_le`](Papers/arxiv_2411_06913/CardinalityBounds.lean): prove the repaired tight upper bounds and point-identification thresholds.

---

### 4. Missing Absolute Value in Algorithm 2 (`Appendix C`, `Algorithm 2`, `line 5`)

- **Source location**: `IndividualSections/8Appendix.tex` (`app:Algorithms`, `alg:lines in budget`, line 5).
- **Note**: In the zero-slope branch $(\beta_{\bm{\Phi}})_i = 0$ of Algorithm 2, line 5 checks $(\beta_y)_i \leq \tau_j$ rather than $\lvert (\beta_y)_i \rvert \leq \tau_j$. Because group membership $U_i \leq j$ requires $\lvert \gamma_{g_i} \rvert \leq \tau_j$ (Section 2.3), a negative reduced-form covariance $(\beta_y)_i < -\tau_j$ with $(\beta_{\bm{\Phi}})_i = 0$ satisfies $(\beta_y)_i \leq \tau_j$ despite having residual magnitude exceeding $\tau_j$, falsely decrementing the budget $b_j$.
- **Lean counterexample & amended theorem**:
  - [`exists_alg2_missing_abs_counterexample`](Papers/arxiv_2411_06913/BudgetConstraints.lean): exhibits a 2-instrument scalar instance with $(\beta_{\bm{\Phi}})_0 = 0$, $(\beta_y)_0 = -2$, and $\tau_0 = 1$ where $(\beta_y)_0 \leq \tau_0$ holds while $\lvert (\beta_y)_0 \rvert \leq \tau_0$ fails.
  - [`budgetIVScalar_sound_and_complete`](Papers/arxiv_2411_06913/CardinalityBounds.lean) and [`mem_budgetIVScalar_iff`](Papers/arxiv_2411_06913/BudgetConstraints.lean): verify soundness and completeness using the absolute-value condition $\lvert (\beta_y)_i \rvert \leq \tau_j$.

## Source & Attribution

- **Title**: *BudgetIV: Optimal Partial Identification of Causal Effects with Mostly Invalid Instruments*
- **Author(s)**: Jordan Penn, Lee M. Gunderson, Gecia Bravo-Hermsdorff, Ricardo Silva, David S. Watson
- **Copyright**: Copyright © 2025 Jordan Penn, Lee M. Gunderson, Gecia Bravo-Hermsdorff, Ricardo Silva, David S. Watson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.06913 (`arXiv:2411.06913v1`); AISTATS 2025 / arXiv `stat.ME`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete Lean 4 formalization of *BudgetIV: Optimal Partial Identification of Causal Effects with Mostly Invalid Instruments* (`arXiv:2411.06913v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s.

All formal mathematical definitions, structural assumptions, optimality theorems, star-domain and cuboid decompositions, combinatorial cardinality bounds, polytime unidentifiability and scalar solver characterizations, asymptotic confidence set guarantees under the No Measurement Error (NOME) assumption, and analytical structural equation model instantiations in `arXiv:2411.06913v1` are formalized across the modules below. Where formalization revealed missing hypotheses, reversed inequalities, inverted denominators, or sign discrepancies in the preprint, compiling counterexamples on canonical carriers and amended statements are documented in `## Formalization Notes`.

## Module Guide

| Module | Source sections | Core mathematical contents |
|:--- |:--- |:--- |
| [Papers/arxiv-2411.06913.lean](Papers/arxiv_2411_06913/) | Full paper (`arXiv:2411.06913v1`) | Top-level umbrella export |
| [ProblemSetup.lean](Papers/arxiv_2411_06913/ProblemSetup.lean) | Sec. 2, 2.1, 2.2; Appx. A.1, A.2, B.1 | Additive-separable nonlinear IV SEM (`StructuralEqModel`), `ate`, observable law `obsLaw`, cross-covariances `βΦOfLaw` and `βyOfLaw`, sensitivity vector `γg = β_y - θ · β_Φ`, classical IV identification (Theorem 1) and 2SLS recovery, `IsSound` / `IsPComplete` / `IsComplete` / `IsMinimal` optimality (Theorem 2), restricted SEM classes (Theorem 5, Corollary 5.1), logistic-section bounds, and Section 2 / Appendix B counterexamples |
| [BudgetConstraints.lean](Papers/arxiv_2411_06913/BudgetConstraints.lean) | Sec. 2.3, 3.1; Appx. C (Alg. 2), E | Star domains (`Convex.starKernel`, `Convex.IsStarConvex`), `BudgetSpec`, `l0BudgetSpec`, group assignment `groupIndex`, `budgetSet` star-convexity and non-convexity, maximal assignment decomposition `SigmaBMax` and convex cuboids `cuboid`, multinomial and nested-sum cardinalities for `SigmaBMax` and `SigmaB`, scalar critical-knot solver `budgetIVScalar`, and Algorithm 2 zero-slope counterexample |
| [CardinalityBounds.lean](Papers/arxiv_2411_06913/CardinalityBounds.lean) | Sec. 3.1, 3.2; Appx. A.3, B.2, C (Alg. 1) | Polytime unidentifiability test `decideUnidentifiable` and impossibility under strong association (Theorem 6), Algorithm 1 cuboid solution decomposition and group-index suprema (`alg1MaxGroupIndex`), scalar and multidimensional $L_0$ cardinality bounds under `InGeneralPosition` (Theorem 3, Corollaries 3.1 & 3.2), Vandermonde tightness witnesses, and product-Rademacher SEM counterexamples |
| [InferenceAndWitnesses.lean](Papers/arxiv_2411_06913/InferenceAndWitnesses.lean) | Sec. 4, 5; Appx. A.4, D | Bonferroni box confidence sets `confBox`, slack budget sets `slackBudgetSet`, NOME solution sets `confSolutionSet`, existential propagation equivalence, finite-sample and asymptotic $1 - \alpha$ coverage under NOME and Studentized Gaussian CLTs (Theorem 4), active i.i.d. Rademacher sample-mean witness, and analytical linear 2-IV (`linearTwoIVModel`) and nonlinear quadratic 6-IV (`nonlinearSixIVModel`) SEMs |
