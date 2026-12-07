# Formalization of *Structure of non-trivial intersecting families* (`arXiv:2412.07974`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Andrey Kupavskii, *Structure of non-trivial intersecting families*
(`arXiv:2412.07974`, *Proceedings of the American Mathematical Society*, 2025), verified with zero
`sorry` solely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Structure of non-trivial intersecting families*
- **Author(s)**: Andrey Kupavskii
- **Copyright**: Copyright (c) 2025 Andrey Kupavskii, retained under CC BY 4.0.
- **Source**: https://arxiv.org/abs/2412.07974 (`arXiv:2412.07974v1`); DOI:
  https://doi.org/10.1090/proc/17238 (*Proceedings of the American Mathematical Society*, 2025).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  https://creativecommons.org/licenses/by/4.0/ (legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: The source work is provided without warranties of any kind (see
  Section 5 of CC BY 4.0, https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: This Lean 4 package and accompanying documentation are an
  AI-generated formalization adapted from the source paper, translating its mathematical
  definitions, statements, and proofs into Lean 4 (`Mathlib` / `PaperLib`). No endorsement by or
  affiliation with the original author or copyright holder is implied.

## Module Architecture

- `Papers.arxiv_2412_07974.Defs`: 1-indexed intervals `finIcc` inside `Fin n`, `avoid` and `link`
  sections (`ℱ(\bar x)` and `ℱ(x)`), `commonInter`, `IsMinimalCommonInter`,
  `maxIntersectingWithAvoid`, `IsSubfamilyUpToIso`, shifted slices `slice`, and the Lemma 2.2
  families `familyT2` (`𝒯_2^s`), `maxCrossIntersecting`, and `familyF2` (`ℱ_2^s`).
- `Papers.arxiv_2412_07974.Families`: The extremal intersecting families `familyH` (`ℋ_u`),
  `familyJ` (`𝒥_i`), and `familyE` (`ℰ_l`), together with their cardinalities, diversities,
  strict/non-strict monotonicity relations, inclusions, and ground-set isomorphisms.
- `Papers.arxiv_2412_07974.Prelims`: Specializations of the Kupavskii–Zakharov diversity theorem
  and cross-intersecting sum bounds, Lemma 2.2 on minimal `2`-transversal families, and the bridge
  between `IsMinimalCommonInter` and `Finset.IsMinimalTransversalFamily 2`.
- `Papers.arxiv_2412_07974.ShiftingShadow`: Coordinate-sum potential, prefix-preserving and
  `0`-fixing shifting, slice shadow inclusion, Proposition 2.3 via Lovász's Kruskal–Katona theorem,
  shift-continuity of common intersections, and reverse-shift stability for `ℋ_3`.
- `Papers.arxiv_2412_07974.Switching`: Three-phase bipartite switching engine (`switching_engine`)
  and the comparison `#(familyH n k 3) ≤ #(maxIntersectingWithAvoid n k ℳ)` (strict for `k ≥ 5`).
- `Papers.arxiv_2412_07974.CaseFourEquality`: Complete high-diversity (`ℱ.diversity > n - 4`)
  extremal characterization for `k = 4, n ≥ 9` (`card_le_familyH_two_and_eq_iff_iso_of_diversity_gt`)
  and the `Fin 9` equality witness `thm1_4_k4_erratum_counterexample`.
- `Papers.arxiv_2412_07974.Classification`: Structural identities for `𝒥_1` and `ℰ_l` together
  with Parts 1 and 2 of the main structural classification (`thmclass2_part1`, `thmclass2_part2`).
- `Papers.arxiv_2412_07974.Main`: Sharpness of `t ≥ 3` (`card_familyJ_pred_lt_familyH_two`),
  Corollary 1.5 (`cormk_corollary_1_5`), deductions of the Han–Kohayakawa
  (`thmhk_han_kohayakawa`) and Kostochka–Mubayi (`thmko_kostochka_mubayi`) theorems, and concrete
  `k = 5` non-vacuity witnesses (`nonvacuity_k5_main_theorems`).

## Source Correspondence

| Source item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Equation (1.1) (`main.tex:60–61`) | `Papers.arxiv_2412_07974.familyH`, `Papers.arxiv_2412_07974.card_familyH`, `Papers.arxiv_2412_07974.card_familyH_three_eq_two` |
| Theorem 1.1, Equation (1.2) (`main.tex:69–70`) | `Papers.arxiv_2412_07974.thm1_kupavskii_zakharov`, `Papers.arxiv_2412_07974.thm1_kupavskii_zakharov_nat` |
| Families `𝒥_i` and Footnote 1 (`main.tex:74–76`) | `Papers.arxiv_2412_07974.familyJ`, `Papers.arxiv_2412_07974.diversity_familyJ`, `Papers.arxiv_2412_07974.card_familyJ_anti`, `Papers.arxiv_2412_07974.card_familyJ_one_gt_two`, `Papers.arxiv_2412_07974.card_familyJ_succ_lt`, `Papers.arxiv_2412_07974.card_familyJ_succ_eq`, `Papers.arxiv_2412_07974.familyJ_one_eq_familyH` |
| Theorem 1.2, Equation (1.3) (`main.tex:78–81`) | `Papers.arxiv_2412_07974.thmhk_han_kohayakawa` |
| Families `ℰ_l` and inclusions (`main.tex:85, 90, 140`) | `Papers.arxiv_2412_07974.familyE`, `Papers.arxiv_2412_07974.familyE_two_iso_familyJ_two`, `Papers.arxiv_2412_07974.familyE_subset_familyE_top`, `Papers.arxiv_2412_07974.link_familyE_eq_top`, `Papers.arxiv_2412_07974.familyE_top_eq_familyH` |
| Theorem 1.3 (`main.tex:87–88`) | `Papers.arxiv_2412_07974.thmko_kostochka_mubayi` |
| Minimal w.r.t. common intersection (`main.tex:97`) | `Papers.arxiv_2412_07974.IsMinimalCommonInter`, `Papers.arxiv_2412_07974.exists_subset_isMinimalCommonInter` |
| Theorem 1.4, Equations (1.4)–(1.5) (`main.tex:100–114`) | `Papers.arxiv_2412_07974.thmclass2_part1`, `Papers.arxiv_2412_07974.thmclass2_part2`, `Papers.arxiv_2412_07974.thm1_4_k4_erratum_counterexample` |
| Sharpness remark for `t ≥ 3` and Footnote 3 (`main.tex:116–118`) | `Papers.arxiv_2412_07974.card_familyJ_pred_lt_familyH_two` |
| Corollary 1.5 (`main.tex:120–125`) | `Papers.arxiv_2412_07974.cormk_corollary_1_5` |
| Corollary 2.1, Equations (2.1)–(2.2) (`main.tex:169–179`) | `Papers.arxiv_2412_07974.cor_crossIntersecting_le`, `Papers.arxiv_2412_07974.cor_crossIntersecting_sub_add`, `Papers.arxiv_2412_07974.cor_crossIntersecting_le_fin`, `Papers.arxiv_2412_07974.cor_crossIntersecting_sub_add_fin` |
| Lemma 2.2 (`main.tex:185–186`) | `Papers.arxiv_2412_07974.lem_minimal_transversal_two`, `Papers.arxiv_2412_07974.card_familyF2` |
| Shadow inequality, Equation (2.5) (`main.tex:225`) | `Papers.arxiv_2412_07974.shadow_slice_subset_slice_insert`, `Papers.arxiv_2412_07974.card_shadow_slice_le` |
| Proposition 2.3, Equation (2.6) (`main.tex:228–229`) | `Papers.arxiv_2412_07974.prop_slice_card_le` |

## Formalization Notes

### Additional Equality Family `ℋ_2` in Theorem 1.4 (`k = 4, t = 3`)

In Theorem 1.4 (`main.tex:107`), for `k = 4` and `t = 3` (`n ≥ 9`), the paper states that equality
`#ℱ = #ℱ'` holds if and only if `ℱ` is isomorphic to `ℰ_{n - 4}` or `𝒥_2`. In the proof
(`main.tex:218–219`), the Kupavskii–Zakharov diversity inequality at `u = 3` gives the non-strict
upper bound `#ℱ ≤ #(ℋ_3) = #(ℋ_2)` when `γ(ℱ) ≥ n - 4`, which reduces the inequality `#ℱ ≤ #ℱ'`
to the regime `γ(ℱ) ≤ n - 4` because `#ℱ' = #(𝒥_2) = #(ℋ_3) = #(ℋ_2)` for `k = 4, t = 3`.
However, in the equality case for `k = 4, t = 3`, the family `ℋ_2` itself satisfies every hypothesis
of Theorem 1.4 (for instance, `ℳ = {{2, 3, 4, 5}, {2, 3, 4, 6}} ⊆ ℋ_2(\bar 1)` is minimal with
common intersection `{2, 3, 4}` of size `3`, and `γ(ℋ_2) = |ℋ_2(\bar 1)| = (n - 3).choose 2`),
attains `#ℋ_2 = #ℱ'`, and is isomorphic to neither `ℰ_{n - 4}` (diversity `n - 4`) nor `𝒥_2`
(diversity `2`) since `(n - 3).choose 2 > n - 4 ≥ 5` for all `n ≥ 9`.

- **Verified counterexample (`n = 9, k = 4, t = 3`)**:
  `Papers.arxiv_2412_07974.thm1_4_k4_erratum_counterexample` (together with
  `Papers.arxiv_2412_07974.familyH_four_two_not_iso_familyE_or_familyJ` for all `n ≥ 9`) proves
  on `Fin 9` that `ℱ = familyH 9 4 2` (`#ℱ = 51`, `γ(ℱ) = 15`) satisfies all hypotheses of
  Theorem 1.4 with `#ℱ = #ℱ'` while not being isomorphic to `familyE 9 4 5` or `familyJ 9 4 2`.
- **Sharp classification**: `Papers.arxiv_2412_07974.card_le_familyH_two_and_eq_iff_iso_of_diversity_gt`
  proves that among `4`-uniform intersecting families on `Fin n` (`n ≥ 9`) with
  `ℱ.diversity > n - 4`, `ℋ_2` is the unique maximizer up to isomorphism. Combining this with the
  switching analysis for `ℱ.diversity ≤ n - 4`, `Papers.arxiv_2412_07974.thmclass2_part1` proves
  both that unconditional equality for `k = 4, t = 3` holds if and only if `ℱ` is isomorphic to one
  of `ℰ_{n - 4}`, `𝒥_2`, or `ℋ_2`, and that under `ℱ.diversity ≤ n - 4` equality holds if and only
  if `ℱ` is isomorphic to `ℰ_{n - 4}` or `𝒥_2`. No downstream statements are affected (all other
  equality and stability statements require `k ≥ 5`).

### Ground-Set Indexing Convention

Following Mathlib conventions, the ground set `[n] = {1, …, n}` is represented by `Fin n`, with
`0 : Fin n` representing `1 ∈ [n]` and `finIcc n a b` representing the 1-indexed interval
`{x : Fin n | a ≤ x.val + 1 ∧ x.val + 1 ≤ b}`. Because the extremal families `ℰ_l` in Theorem 1.3
and Corollary 1.5 are defined in `main.tex:85` up to ground-set isomorphism, inclusion `ℱ ⊆ ℰ_l` up
to relabeling of `[n]` is formalized via `Papers.arxiv_2412_07974.IsSubfamilyUpToIso`.
