# Identifying Heterogeneous Decision Rules From Choices When Menus Are Unobserved

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Larry G. Epstein and Kaushil Patel, *"Identifying Heterogeneous Decision Rules From Choices When Menus Are Unobserved"* (`arXiv:2405.09500v1`).

## Formalization Notes

### 1. Strict vs. Closed Total-Variation Neighborhood in Equation (2.6) and Theorem 2.1

- **Source location**: `arXiv:2405.09500v1`, Section 2.2, Equation (2.6) (lines 469–473), and Section 2.3, Theorem 2.1 (lines 546–591).
- **Note**: In Section 2.2 (Equation (2.6)), the variation neighborhood around a focal distribution $P_d \in \Delta(C_d)$ of radius $\varepsilon > 0$ is defined using a strict inequality:
  \[
    \mathcal{R}_d = \bigl\{ p_d \in \Delta(C_d): \delta_d(p_d, P_d) < \varepsilon \bigr\}.
  \]
  In Theorem 2.1, the paper states that $\mathcal{R}_d = \mathrm{core}(\nu_d)$ where
  \[
    \nu_d(K) = \begin{cases} \max\{P_d(K \cap C_d) - \varepsilon, 0\}, & C_d \not\subset K,\\ 1, & C_d \subset K, \end{cases}
  \]
  citing Huber and Strassen (1973) and Wasserman and Kadane (1990). However, as in those references, $\mathrm{core}(\nu_d)$ is compact and equals the **closed** total-variation neighborhood $\{p_d \in \Delta(C_d) : \delta_d(p_d, P_d) \le \varepsilon\}$. Whenever $\varepsilon > 0$ and $|C_d| \ge 2$ (with $\varepsilon$ smaller than the boundary radius), the strict neighborhood in Equation (2.6) is non-closed in $\Delta(C_d)$ and therefore cannot equal $\mathrm{core}(\nu)$ for any finite capacity $\nu$, nor does Theorem 2.1 hold with $< \varepsilon$ in place of $\le \varepsilon$.
- **Counterexample & Formalization**:
  - `Papers.arxiv_2405_09500.strictVariationNbhd_not_rationalizable_counterexample` (`Papers/arxiv_2405_09500/ErrataWitnesses.lean`) constructs an explicit two-state instance ($X = \{0, 1\}$, $\mathcal{A} = \{\{0\}, \{1\}\}$, focal distribution $P_0 = (1/2, 1/2)$, $\varepsilon = 1/4 > 0$, empirical distribution $\lambda = (3/4, 1/4)$, and prior $Q = (1)$) satisfying all standing assumptions of the paper: $\lambda$ satisfies the linear inequalities of Theorem 2.1 and is rationalized under the closed neighborhood `ProbabilityTheory.variationNbhdSet`, yet fails rationalizability under the literal strict neighborhood `Papers.arxiv_2405_09500.strictVariationNbhdSet`, and `strictVariationNbhdSet P₀ (1 / 4)` is not the core of any finite capacity.
  - `Papers.arxiv_2405_09500.rationalizes_variationNbhd_iff` (`Papers/arxiv_2405_09500/MainTheorem.lean`) formalizes Theorem 2.1 for the closed total-variation neighborhood `ProbabilityTheory.variationNbhdSet`.

## Source & Attribution

- **Title**: *Identifying Heterogeneous Decision Rules From Choices When Menus Are Unobserved*
- **Author(s)**: Larry G Epstein, Kaushil Patel
- **Copyright**: Copyright © 2024 Larry G Epstein, Kaushil Patel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.09500 (`arXiv:2405.09500v1`); arXiv econ.TH (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

Epstein and Patel study partial identification of a population distribution $Q \in \Delta(\mathcal{D})$ over decision rules $d \in \mathcal{D}$ from aggregate choice frequencies $\lambda \in \Delta(X)$ when individual menus $A \in \mathcal{A}$ are unobserved and the analyst models partial knowledge of each rule's choice distribution on $C_d = \{d(A) : A \in \mathcal{A}\}$ through a credal set $\mathcal{R}_d \subseteq \Delta(C_d)$. Whenever each $\mathcal{R}_d$ is the core of a convex capacity $\nu_d$ on $C_d$, Minkowski mixture-linearity of the core reduces rationalizability to a finite system of linear inequalities
\[
  \sum_{d \in \mathcal{D}} Q(d)\,\nu_d(K \cap C_d) \le \lambda(K) \qquad (\forall\, K \subseteq X).
\]
The paper specializes this characterization to complete ignorance, $\varepsilon$-contamination, total-variation neighborhoods, and interval beliefs, establishes equivalence with explicit menu-distribution rationalizability, illustrates strict shrinkage under menu homogeneity and removal of singleton menus, applies the framework to heterogeneous non-Bayesian updating rules $\psi^\kappa$ in log-likelihood ratio coordinates, and outlines extensions to unobserved effort and satisficing.

## Module Map

### Paper Modules (`namespace Papers.arxiv_2405_09500`)

- `Papers/arxiv_2405_09500.lean`: Top-level module exporting the formalization.
- `Papers/arxiv_2405_09500/Rationalization.lean`: Choice sets (`choiceSet`), zero-extensions (`extendProbDist`), induced choice distributions (`inducedChoiceDist`), rationalizability (`Rationalizes`), parametric credal sets, comparative statics in confidence and choice sets, complete-ignorance and $\varepsilon$-contamination data conditions, disjoint-choice-set point identification (Footnote 10), and non-convex lower-probability necessary bounds (Sections 2.1–2.3).
- `Papers/arxiv_2405_09500/MainTheorem.lean`: Sharp characterization theorem (`rationalizes_iff_forall_sum_mul_le`, Theorem 2.1), mixture-linearity remark without convexity (`rationalizes_iff_forall_sum_mul_le_of_capacityCore_finsetMix`), four parametric specializations, menu-rationalizability (`MenuRationalizes`, Equation (2.10)), and pushforward compatibility (Section 2.3 and Appendix).
- `Papers/arxiv_2405_09500/Examples.lean`: Choice functions on collections containing all singletons, preference-maximization examples with and without singleton menus (`ex1_rationalizes_iff`, `ex1_removed_rationalizes_iff`, `ex1_numerical_witness`, Example 1), and menu-homogeneity separation (`MenuHomogeneousRationalizes`, `ex2_heterogeneous_witness`, `ex2_not_menuHomogeneous`, `ex2_menuHomogeneous_unique`, Example 2).
- `Papers/arxiv_2405_09500/Updating.lean`: Log-likelihood ratio coordinates (`llrSet`, `shiftFinset`), Bayesian and $\kappa$-updating rules (`bayesianUpdate`, `kappaUpdate`), updating capacities (`updatingCapacity`) and core identification (`updatingCredalSet_eq_capacityCore`), average updating bias (`avgUpdatingBias`), characterization `updatingRationalizes_iff` (Equation (3.8)), representative-agent and Bayesian-average characterizations, forced underreaction/overreaction (`pos_avgUpdatingBias_of_lt`, `neg_avgUpdatingBias_of_lt`), and impossibility (`not_updatingRationalizes_of_lt_notMem_and_lt_mem`) (Section 3).
- `Papers/arxiv_2405_09500/ScopeIllustrations.lean`: Heterogeneous effort identification (`effortOutputSet`, `effort_rationalizes_ignorance_iff`) and satisficing with unobserved consideration orders (`satisficingChoice`, `satisficingChoiceSet_eq`, `satisficing_rationalizes_ignorance_iff`) (Section 4).
- `Papers/arxiv_2405_09500/ErrataWitnesses.lean`: Explicit finite counterexample separating the strict total-variation neighborhood (Equation (2.6)) from the closed variation-neighborhood core in Theorem 2.1.

### Reusable Capacity Theory Modules (`PaperLib/Probability/Capacity/`)

- `PaperLib/Probability/Capacity/Basic.lean`: Finite normalized capacities (`ProbabilityTheory.FiniteCapacity`), convex capacities (`ProbabilityTheory.IsConvexCapacity`), Dempster–Shafer belief functions (`ProbabilityTheory.IsBeliefFunction`), canonical operations (`ofProbDist`, `mix`, `finsetMix`, `unanimity`, `extend`, `map`, `comap`), and three-state separation examples (Appendix).
- `PaperLib/Probability/Capacity/Core.lean`: Credal core (`ProbabilityTheory.capacityCore`), compactness and convexity, Edmonds greedy marginal core vectors (`ProbabilityTheory.greedyCoreVec`), lower-envelope duality (`ProbabilityTheory.IsConvexCapacity.sInf_capacityCore_sum_eq`), exact Minkowski mixture-linearity (`ProbabilityTheory.IsConvexCapacity.capacityCore_finsetMix_eq`), pushforward compatibility (`ProbabilityTheory.IsConvexCapacity.capacityCore_map_eq`), and lower-probability converse characterization (Appendix).
- `PaperLib/Probability/Capacity/Ambiguity.lean`: Complete ignorance, $\varepsilon$-contamination, closed total-variation neighborhoods, and interval belief capacities and core identifications (Section 2.2, Theorem 2.1, and Appendix).

## Scope

All declarations and proofs in this formalization are checked under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no additional axioms. Theorem 2.1 for total-variation neighborhoods is formalized using the closed total-variation neighborhood $\delta_d(p_d, P_d) \le \varepsilon$, matching the core of the variation-neighborhood capacity; see `## Formalization Notes` for details on the strict inequality written in Equation (2.6).
