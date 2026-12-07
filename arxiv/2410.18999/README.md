# On Generating $k$-Factorable Graphic Sequences with Connected (resp. No Connected) $k$-Factors

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Asish Mukhopadhyay, Daniel John, and Lucas Sarweh
- **Title**: *On generating $k$-factorable graphic sequences with connected (resp. no connected) $k$-factors*
- **arXiv**: `arXiv:2410.18999v1` (https://arxiv.org/abs/2410.18999)

## Scope

This directory formalizes the mathematical definitions, propositions, claims, examples, and
theorems of `arXiv:2410.18999v1` inside `namespace Papers.arxiv_2410_18999` on the canonical
`Mathlib` and `PaperLib` carriers `SimpleGraph (Fin n)`, `SimpleGraph.IsGraphical`,
`SimpleGraph.IsErdosGallaiPrefix`, and `SimpleGraph.IsKFactor`. All results are proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero megatheorems or
custom axioms. Section 6 (a user interface walkthrough for a web application visualizing
$k$-factors) and Section 7 (narrative conclusions) contain no additional mathematical theorems.

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Main Declarations |
|:--- |:--- |:--- |
| Section 1: Definitions 1 & 2, Erdős–Gallai necessity, class $K(a, b)$ (Eq. 1) | `Papers/arxiv_2410_18999/Defs.lean` | `IsRealization`, `isGraphical_iff_exists_isRealization`, `complementSeq`, `SatisfiesErdosGallai`, `IsGraphical.satisfiesErdosGallai`, `IsKFactorableSequence`, `IsSeqFactor`, `HasSeqFactorRealization`, `IsKFactorableSequence.le_and_isGraphical_sub`, `InClassK`, `zverovichLength` |
| Section 1: Theorem 1 (Erdős–Gallai 1960) | `Papers/arxiv_2410_18999/ErdosGallai.lean` | `isGraphical_of_satisfiesErdosGallai`, `erdos_gallai_iff` |
| Section 1: Theorem 3 (Zverovich–Zverovich 1992) | `Papers/arxiv_2410_18999/ErdosGallai.lean` | `satisfiesErdosGallai_of_inClassK`, `zverovich_zverovich_isGraphical` |
| Section 1: Conjecture 1 & Theorem 2 (Kundu 1973); Section 4: Chen / Seacrest edge-switching & worked example (Figs. 10–14); Section 5: Algorithm 4 step count & complexity bound | `Papers/arxiv_2410_18999/KunduKFactor.lean` | `superpositionMult`, `exists_superpositionMult_eq_zero`, `exists_superpositionMult_lt`, `exists_edgeSwitch_card_inf_lt`, `arePackable_sub_complementSeq`, `kundu_seqFactor_theorem`, `isKFactorableSequence_iff_isGraphical_sub`, `isRealization_and_isKFactor_sec4`, `ChenSwitchStep`, `ChenSwitchSteps`, `exists_chenSwitchSteps_disjoint_and_work_le`, `chenAlgorithmWork`, `chenAlgorithmWork_le_two_mul_sq` |
| Section 2 & Section 3.1: Component-merging switches, bicoherent two-component domination (Theorem 4: $C_1 \to C_2 \vee C_2 \to C_1$), and Rao–Rao (1972) Eq. (2) sufficiency | `Papers/arxiv_2410_18999/RaoRaoSwitches.lean`, `Papers/arxiv_2410_18999/RaoRaoConnected.lean` | `IsBicoherentOn`, `ComponentDominates`, `IsTwoComponentKFactor`, `natCard_connectedComponent_edgeSwitch_lt`, `exists_nonbipartite_bridgeless_block_of_bridge`, `rao_rao_two_component_domination`, `hasConnectedKFactor_of_satisfiesRaoInequalities`, `not_hasConnectedKFactor_one_fin4` |
| Section 2 & Subsection 2.1: Connected $k$-factors, Rao–Rao equivalence (Eq. 2), Definition 3 (packing), Algorithms 1–2, general `(3^{2m}, 2^r)` packing, Examples 1–2 & `dSix` (Figs. 1–4) | `Papers/arxiv_2410_18999/Defs.lean`, `Papers/arxiv_2410_18999/ConnectedKFactors.lean` | `HasConnectedKFactor`, `RaoInequalityAt`, `SatisfiesRaoInequalities`, `ArePackable`, `isKFactorableSequence_iff_arePackable`, `IsRealization.sum_prefix_le_rao_rhs`, `IsRealization.of_not_raoInequalityAt`, `HasConnectedKFactor.satisfiesRaoInequalities`, `hasConnectedKFactor_iff_satisfiesRaoInequalities`, `rao_rao_two_component_domination_of_not_rao`, `algorithm1_soundness`, `satisfiesRaoInequalities_of_inClassK_of_bound`, `satisfiesRaoInequalities_of_inClassK_of_zverovichLength`, `rat_bound_iff_gt_div_of_sub_lt_two`, `rat_div_lt_and_not_rat_bound_of_two_lt_sub`, `algo2LastEntry_bounds_and_even`, `algorithm2_soundness`, `threeTwoSeq`, `arePackable_and_hasConnectedKFactor_threeTwoSeq`, `hasConnectedKFactor_dSix`, `exists_disconnected_twoFactor_dSix`, `hasConnectedKFactor_ex2Seq`, `exists_disconnected_twoFactor_ex2Seq`, `hasConnectedKFactor_ex1Seq` |
| Section 3 & Subsections 3.1–3.3: Disconnected $k$-factors, Proposition 1, Claims ($k = 2, 3, s$), Algorithm 3, Examples (Figs. 5–9) | `Papers/arxiv_2410_18999/Defs.lean`, `Papers/arxiv_2410_18999/DisconnectedKFactors.lean` | `disconnectedSeq`, `not_raoInequalityAt_disconnectedSeq`, `exists_isRegularOfDegree_of_le_pred_of_even_mul`, `apexSaturatedGraph`, `isRealization_apexSaturatedGraph`, `reducedApexSaturatedGraph`, `isRealization_reducedApexSaturatedGraph`, `isGraphical_disconnectedSeq`, `isGraphical_disconnectedSeq_sub`, `claim_case_k_eq_two`, `claim1_case_k_eq_three`, `claim2_case_k_eq_s`, `algorithm3_range_and_soundness`, `disconnectedSeq_16_2_6_isKFactorable_and_no_connected`, `componentDominates_fig8Graph`, `disconnectedSeq_10_3_6_isKFactorable_and_no_connected`, `disconnectedSeq_10_3_5_isKFactorable_and_no_connected`, `isKFactorableSequence_ex1Seq` |

## Formalization Notes

1. **Theorem 2 typographical omission of subscripts on $k_i$ (`factorableDegreeSequences.tex`, lines 79–83, `arXiv:2410.18999v1`)**:
   - **Source statement**: In Section 1 (Theorem 2, lines 79–83), the second graphical sequence is written as $(d_1 - k, d_2 - k, \ldots, d_n - k)$ while the conclusion asserts the existence of a $(k_1, k_2, \ldots, k_n)$-factor with $k \le k_i \le k + 1$ for all $i$.
   - **Note**: In Kundu's theorem, the second graphical sequence is $(d_1 - k_1, d_2 - k_2, \ldots, d_n - k_n)$ (with $k_i \le d_i$ for each $i$).
   - **Formalized statement**: In `Papers/arxiv_2410_18999/KunduKFactor.lean`, `kundu_seqFactor_theorem` repairs this typographical slip by assuming `SimpleGraph.IsGraphical (fun i => d i - κ i)` together with `∀ i, κ i ≤ d i` (alongside `∀ i, k ≤ κ i ∧ κ i ≤ k + 1`), proving `HasSeqFactorRealization d κ` via Chen's superposition edge-switching reduction.

2. **Subsection 2.1 and Algorithm 2 length bound sign reversal when $a - b > 2$ (`factorableDegreeSequences.tex`, lines 171–180, `arXiv:2410.18999v1`)**:
   - **Source statement**: In Subsection 2.1 (line 171) and Algorithm 2 (lines 177–180), the sufficient inequality $\frac{n}{2}(a - b) < n - 2$ (equivalently $(2 + b - a) n > 4$) is rewritten as $n > \max\{4 / (2 + b - a), (a + b + 1)^2 / (4b)\}$ under the condition $a - b \ne 2$.
   - **Note**: When $a - b > 2$ ($b + 2 < a$), the denominator $2 + b - a$ is strictly negative, so dividing $(2 + b - a) n > 4$ by $2 + b - a$ reverses the inequality direction. For every $a, b, n$ with $b + 2 < a$ and $n > 0$, one has $4 / (2 + b - a) < 0 < n$, whereas $\frac{n}{2}(a - b) \ge n > n - 2$.
   - **Counterexample and amended statement**: In `Papers/arxiv_2410_18999/ConnectedKFactors.lean`, `rat_div_lt_and_not_rat_bound_of_two_lt_sub` proves that whenever $b + 2 < a$ and $0 < n$, $(4 : \mathbb{Q}) / (2 + b - a) < n$ holds while $((a - b) n) / 2 < n - 2$ fails. The sharp repaired equivalence under $a - b < 2$ ($a < b + 2$, as in the paper's Example 2 with $a = 6, b = 5$) is proved in `rat_bound_iff_gt_div_of_sub_lt_two`, and the direct sufficient condition $(a - b) n < 2(n - 2)$ is proved in `satisfiesRaoInequalities_of_inClassK_of_bound`.

## Source & Attribution

- **Title**: *On generating $k$-factorable graphic sequences with connected (resp.no connected) $k$-factors*
- **Author(s)**: Asish Mukhopadhyay, Daniel John, Lucas Sarweh
- **Copyright**: Copyright © 2024 Asish Mukhopadhyay, Daniel John, Lucas Sarweh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.18999 (`arXiv:2410.18999v1`); arXiv cs.DS (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
