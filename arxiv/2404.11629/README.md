# Rules and Algorithms for Objective Construction of Fuzzy Sets (`arXiv:2404.11629v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Lei Zhou, *Rules and Algorithms for Objective Construction of Fuzzy Sets* (`arXiv:2404.11629v2`).

## Formalization Notes

Notes comparing the Lean 4 formalization against the compiled LaTeX source of Lei Zhou, *Rules and Algorithms for Objective Construction of Fuzzy Sets* (`arXiv:2404.11629v2`):

1. **Typographical index condition in the proof of Theorem 2** (Section 3, third display of the proof of Theorem 2):
   - In the third equation block of the proof of Theorem 2, the first case writes `if m = n` when simplifying $\mu_{\tilde{B}}(\{x\}^{(0)}) = \mu_{\tilde{B}}(x) = u$, whereas the parallel branches in the preceding two displays state the intended condition `if m + n = 0` (since $m$ and $n$ have opposite signs in that part of the proof).
   - **Formalization**: [`nestedBraceMem_add_eq_self_of_add_eq_zero`](Papers/arxiv_2404_11629/PowerSetCardinality.lean) states and proves the cancellation identity under the hypothesis `m + n = 0`.

2. **Skipped index $k = 0$ in the greedy algorithm step inequalities** (Section 3, proof of Theorem 3(b), Steps I–III):
   - In Step I, the auxiliary function $s_0(k) = u_k(w) + w - 1$ is defined for $k \ne 0$, and the threshold condition "$s_0(k) > 0$ if $k < n_0$" applies to nonzero integers $k \in \mathbb{Z} \setminus \{0\}$.
   - When $n_{j-1} = 1$ (which happens in Step I whenever $\log_2(w + 1) + w - 1 > 0$ and $2^w + w - 2 \le 0$, for example at $w = 0.49$ where $n_0 = 1$), the index $n_{j-1} - 1 = 0$ is excluded by $k \ne 0$, and $s_0(0) = 2w - 1$ is negative ($s_0(0) = -0.02 < 0$ at $w = 0.49$) even though the previous tested index $k = -1$ satisfies $s_0(-1) > 0$ and $s_1(2) > 0$ still holds.
   - **Formalization**: `greedyBinarySeq` and its step lemmas in [`CoreRepresentation.lean`](Papers/arxiv_2404_11629/CoreRepresentation.lean) restrict candidate indices explicitly to $k \ne 0$ across all stages.

3. **Decimal approximation in Section 4, Example 1** (Section 4, Example 1):
   - For $\tilde{A} = \frac{0.2}{x_1} + \frac{0.3}{x_2} + \frac{0.5}{x_3} + \frac{1}{x_4}$, the exact formula $\mu_{\tilde{B}}(\{\{x_2\}, \{x_3\}\}) = \bigl(2^{2^{0.3}-1}-1\bigr)\bigl(2^{2^{0.5}-1}-1\bigr)$ evaluates numerically to $\approx 0.0578$, whereas the preprint prints $\approx 0.0364$.
   - **Formalization**: [`example1_mem_Y₂`](Papers/arxiv_2404_11629/Examples.lean) proves the exact symbolic identity and [`example1_mem_Y₂_bounds`](Papers/arxiv_2404_11629/Examples.lean) establishes the verified enclosure $0.057 < \mu_{\tilde{B}}(\{\{x_2\}, \{x_3\}\}) < 0.059$.

## Source & Attribution

- **Title**: *Rules and Algorithms for Objective Construction of Fuzzy Sets*
- **Author(s)**: Lei Zhou
- **Copyright**: Copyright © 2024 Lei Zhou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.11629 (`arXiv:2404.11629v2`); arXiv math.GM (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, construction rules (Rules 1–6), ZFC fuzzy interpretations, main theorems (Theorems 1, 2, and 3), and numerical examples (Examples 1–4) of `arXiv:2404.11629v2`. Every declaration is proved unconditionally under standard Lean axioms.

## Module Overview

- **[`Defs.lean`](Papers/arxiv_2404_11629/Defs.lean)**:
  - Scalar cardinality `scalarCard` and `scalarCardLFuzzy` on canonical unit-interval fuzzy sets (`U → unitInterval` and `FuzzySet.LFuzzySet unitInterval U`).
  - Set-extensional hereditarily finite superstructure `Superstructure X` (quotiented by hereditary extensionality over `Finset (Superstructure X)`) with stage rank `superstructureRank` and `InSuperstructureStage`.
  - Recursive membership rules (Rules 1–4) `superstructureMem`, `constructFuzzySet`, and `powerSetFuzzySet`, together with the fuzzy ZFC pairing (`fuzzy_pairing_axiom`), power-set (`fuzzy_power_set_axiom`), union (`fuzzy_union_axiom`, `fuzzy_union_axiom_iff`, `superstructure_union_axiom`), Rule 4 product characterizations (`powerSetFuzzySet_eq_one_iff`, `superstructureMem_set_eq_one_iff`), and classical `{0, 1}` consistency theorems (`superstructureMem_eq_one_of_all_one`, `superstructureMem_set_eq_zero_of_mem_zero`).
  - Nested-brace exponential/logarithmic iteration `nestedBraceMem` (Rules 5–6), binary sequences `BinarySeq`, and the scalar-cardinality series `cardSeries`.
- **[`PowerSetCardinality.lean`](Papers/arxiv_2404_11629/PowerSetCardinality.lean)**:
  - **Theorem 1** (Section 2, eq. (12)): `sum_powerSetFuzzySet_powerset`, `scalarCard_powerSetFuzzySet` ($\mathrm{card}(\tilde{B}) = 2^{\mathrm{card}(\tilde{A})}$), and `scalarCardLFuzzy_powerSetFuzzySet`.
  - **Theorem 2**: Nested-brace interchangeability `nestedBraceMem_add` ($u_m(u_n(u)) = u_{m+n}(u)$), `nestedBraceMem_comm` ($u_m(u_n(u)) = u_n(u_m(u))$), and `unitInterval`-valued versions `nestedBraceMemI_add`, `nestedBraceMemI_comm`.
- **[`CoreRepresentation.lean`](Papers/arxiv_2404_11629/CoreRepresentation.lean)**:
  - Analytic properties of `nestedBraceMem` and `cardSeries` (positivity, strict monotonicity, continuity, geometric tail bounds, uniform convergence on `[0, 1)`, and divergence as $t \to 1^-$ for infinite sequences).
  - **Theorem 3(a)** (Section 3): `cardSeries_zero_one_mul_of_isFinite` and `existsUnique_cardSeries_eq_one` (existence and uniqueness of $t \in [0, 1]$ with convergent cardinality series summing to $1$ for any binary sequence $\mathbf{a}$).
  - **Theorem 3(b)** (Section 3): `expTwoSubOne_iter_two_add_sub_gt_zero`, `greedyBinarySeq`, `cardSeries_greedyBinarySeq`, and `exists_binarySeq_cardSeries_eq_one` (greedy inverse algorithm generating a binary sequence $\mathbf{a}$ with convergent cardinality series summing to $1$ at $t = w$ for every $w \in (0, 1]$).
- **[`Examples.lean`](Papers/arxiv_2404_11629/Examples.lean)**:
  - **Example 1**: `example1_mem_Y₁`, `example1_mem_Y₂`, `example1_mem_Y₃` and rational-power enclosures `example1_mem_Y₁_bounds`, `example1_mem_Y₂_bounds`, `example1_mem_Y₃_bounds`.
  - **Example 2**: `example2_scalarCard_A`, exact formulas for all 8 power-set subsets, and `example2_scalarCard_powerSet`.
  - **Example 3**: `example3_cardSeries_A`, `example3_cardSeries_B`, and root enclosures `example3_exists_root_A` ($u_a \in (0.322, 0.323)$) and `example3_exists_root_B` ($u_b \in (0.508, 0.509)$).
  - **Example 4**: Initial greedy sign-change verifications `example4_wa_initial_step` ($w_a = 0.3$) and `example4_wb_initial_step` ($w_b = 0.8$).

See `## Formalization Notes` for minor statement discrepancies and formalization notes against `arXiv:2404.11629v2`.
