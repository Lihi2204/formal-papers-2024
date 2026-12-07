# Fertility Numbers of Consecutive $S_3$ Pattern-Avoiding Stack-Sorting Maps (`arXiv:2408.05378v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jurgis Kemeklis, *Fertility Numbers of Consecutive $S_3$ Pattern-Avoiding Stack-Sorting maps*, `arXiv:2408.05378v2` (2024).

## Scope

- **Proved results (Sections 1–3)**: Every definition, concrete trace example, figure, summary-table entry, lemma, corollary, and theorem of `arXiv:2408.05378v2` — Lemmas 3.1–3.4, Theorem 3.5, Corollary 3.6, Theorems 3.7–3.10, the four small fertility witnesses ($f \in \{1, 2, 3, 4\}$), and the main theorem (Theorem 1.1) — is proved in `namespace Papers.arxiv_2408_05378` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems. Repaired compiled statement/diagram discrepancies (Figure 3's swapped $k > i$ vs. $k < i$ branch counts and omitted $l < j$ branch, Theorem 3.9's $\tau \in S_n$ / prefix proof note, and Theorem 3.8's illustrative preimage display typo) are documented with compiling counterexamples in `## Formalization Notes`.
- **Open conjecture (Section 4)**: Conjecture 4.1 (`future_directions.tex:3-5`), asserting that $\{1, \dots, 2^{n-3}\}$ lies in the fertility set of $\mathrm{SC}_\sigma$ on $S_n$ for $\sigma \in \{213, 231\}$ and $n \ge 3$, is an open conjecture defined as a `Prop` predicate `PatternPerm.KemeklisFertilityConjecture` in `PaperLib.Combinatorics.PermutationPattern.ConsecutiveStackSort`. In `Papers.arxiv_2408_05378.MainTheorem`, we prove equivalence with the set-inclusion formulation (`kemeklisFertilityConjecture_iff_subset`), conditional deduction from `(hK : PatternPerm.KemeklisFertilityConjecture)` (`conjecture4_1_interval_subset`), reduction to $\sigma = 213$ via complement symmetry (`kemeklisFertilityConjecture_iff_perm213`), unconditional verification for $n \in \{3, 4, 5\}$ (`conjecture4_1_verified_up_to_five`, `conjecture4_1_ssubset_up_to_five`), and sharpness of the upper endpoint $2^{n-3}$ at $n = 4$ (`conjecture4_1_upper_bound_sharp_fin4`) under standard Lean axioms.

## Module Map

- **Shared foundation (`PaperLib/Combinatorics/PermutationPattern/ConsecutiveStackSort.lean`)**:
  Consecutive pattern containment/avoidance (`List.ContainsConsecutivePattern`, `List.AvoidsConsecutivePattern`, `List.HasConsecutiveTop`), Defant–Zheng's consecutive-pattern-avoiding stack-sorting operator (`List.consecutiveStackSort`, `Equiv.Perm.consecutiveStackSort`, `PatternPerm.consecutiveStackSort`), consecutive fertilities (`Equiv.Perm.consecutiveFertility`), stack consecutive-avoidance invariant (`List.avoidsConsecutivePattern_stack_consecutiveStackSortAux`), coincidence with West's classical `stackSort` at `PatternPerm.perm21`, and `PatternPerm.KemeklisFertilityConjecture`.
- **`Papers/arxiv_2408_05378/Defs.lean`**:
  Section 2 operations (`permRev`, `permComp`, `permInd`, `permPos1`, `scMap`, `fertility`, `IsFertilityNumber`), `CRO` counter (`listCroCount`, `croCount`), stack-input combination (`stackCombination`), pop-indexed execution machine (`stateAfterPops`, `runState`), and all Section 2 / Figure 1–2 examples (`standardization_4829_example`, `rev_3412_example`, `comp_123_example`, `ind_51243_example`, `fig1_sc213_52413_example`, `cro_sc213_52413_example`, `fig2_combination_example`, `fertility_1243_perm213_example`).
- **`Papers/arxiv_2408_05378/PopMachine.lean`**:
  Execution-machine invariants (`stateAfterPops_add`, `exists_aux_eq_stateAfterPops`, `runState_stateAfterPops`, `outRev_stateAfterPops_eq_take`, `sublist_stackCombination_stateAfterPops`, `runState_of_croAux_eq_zero`, `croAux_stateAfterPops`, `exists_one_croPop_step`, `not_mem_below_next_pop`).
- **`Papers/arxiv_2408_05378/TraceSymmetry.lean`**:
  Lemma 3.1 (`lemma1_nth_pop_list`, `lemma1_nth_pop`), Lemma 3.2 (`lemma5_first_eq_last`), Lemma 3.3 (`lemma2_drop_listCroCount`, `lemma2_drop_croCount`), Lemma 3.4 (`croCount_permRev_eq_zero_iff`, `lemma3_cro_rev_eq_zero_iff`), Theorem 3.5 (`theorem1_scMap_permComp`), Corollary 3.6 (`cor1_fertility_permComp`), and Theorem 3.9 (`cro_permInd_lt_perm213`, `cro_permInd_lt_perm231`, `lemma4_targetPerm213_relative_order`, `lemma4_targetPerm231_relative_order`, plus proof-step counterexamples `lemma4_proof_prefix_counterexample`, `lemma4_proof_prefix_counterexample_forall`).
- **`Papers/arxiv_2408_05378/MonotonePatterns.lean`**:
  Theorem 3.7 (`theorem3_fertility_perm123`) and its $\sigma = 321$ complement (`fertility_targetPerm321`, `isFertilityNumber_perm123`, `isFertilityNumber_perm321`).
- **`Papers/arxiv_2408_05378/HookPatterns.lean`**:
  Theorem 3.8 (`theorem4_fertility_perm312`), Claims (1) and (2) (`eq1_permInd_le_m`, `eq2_strictAnti_prefix`), its $\sigma = 132$ complement (`fertility_targetPerm132`, `isFertilityNumber_perm312`, `isFertilityNumber_perm132`), and display-typo counterexample (`theorem4_preimage_list_typo_counterexample`).
- **`Papers/arxiv_2408_05378/ValleyPeakPatterns.lean`**:
  Theorem 3.10 (`theorem5_fertility_perm213`), repaired Figure 3 case classification (`fig3_targetPerm213_cases`) and branch-count counterexamples (`fig3_branch_counts_counterexample`, `fig3_branch_counts_forall`), $\sigma = 231$ complement (`fertility_targetPerm231`), and small fertility witnesses (`fertility_4321_perm213`, `fertility_1243_perm213`, `fertility_13524_perm213`, `fertility_1234_perm213`).
- **`Papers/arxiv_2408_05378/MainTheorem.lean`**:
  Theorem 1.1 (`first_plus_all_pos_fertility_S3`, `first_plus_patternPerm`), the six-row Section 3 summary chart (`section3_summary_chart`), and Section 4 Conjecture 4.1 (`fertilitySet`, `kemeklisFertilityConjecture_iff_subset`, `conjecture4_1_interval_subset`, `kemeklisFertilityConjecture_iff_perm213`, `conjecture4_1_verified_up_to_five`, `conjecture4_1_ssubset_up_to_five`, `conjecture4_1_upper_bound_sharp_fin4`).
- **`Papers/arxiv_2408_05378.lean`**:
  Top-level umbrella module re-exporting all modules of `Papers.arxiv_2408_05378`.

## Formalization Notes

1. **Figure 3 case tree (`proofs.tex:171-215`)**:
   For $n \ge 6$ and $\pi = 12\cdots(n-4)(n-2)(n-3)(n-1)n(n+1) \in S_{n+1}$, writing
   $i = \mathrm{ind}_\tau(n)$, $j = \mathrm{ind}_\tau(n - 1)$, $k = \mathrm{ind}_\tau(n - 2)$,
   and $l = \mathrm{ind}_\tau(n - 3)$, Figure 3 labels the branch $j > i \to l > i \to k > i$
   with $1$ preimage and $j > i \to l > i \to k < i \to l > j \to k < j$ with $n - 2$ preimages,
   omitting the $k < i \to l < j$ branch. Under the paper's own standing definitions and proof
   of Theorem 3.10 (`proofs.tex:156-168`), for every $n \ge 6$:
   - the branch $j > i \land l > i \land k > i$ contains $n - 3 \ge 3$ preimages
     (`preimage213Family n hn p` with `p.val < n - 3`), rather than $1$;
   - the branch $j > i \land l > i \land k < i \land l > j \land k < j$ contains only $1$ preimage
     (`preimage213Family n hn ⟨n - 3, _⟩`), rather than $n - 2$; and
   - the remaining $1$ preimage $(n+1)12\cdots(n-4)(n-2)n(n-3)(n-1)$ (`preimage213Special n hn`)
     satisfies $j > i \land l > i \land k < i \land l < j$ (lying on the omitted branch
     $k < i \to l < j$, with `0`-based indices `i = n - 2`, `j = n`, `k = n - 3`, `l = n - 1`).

   **Counterexample and repair**: Verified concretely at `n = 6` (`fig3_branch_counts_counterexample`,
   where the three branch sizes are `3`, `1`, and `1`) and universally for all `n ≥ 6`
   (`fig3_branch_counts_forall`) in `Papers/arxiv_2408_05378/ValleyPeakPatterns.lean`.
   `fig3_targetPerm213_cases` formalizes the exact preimage index classification.

2. **Theorem 3.9 index and proof-prefix discrepancy (`proofs.tex:138-143`)**:
   - The theorem statement writes $\tau \in S_n$ alongside the length-$(n+1)$ output
     $\pi = 12\cdots(n-4)(n-2)(n-3)(n-1)n(n+1)$ (standing context throughout Section 3 treats
     $\tau \in S_{n+1}$).
   - The proof (`proofs.tex:142`) writes $\pi_1 = 1, \pi_2 = 2, \dots, \pi_k = k$ and asserts
     that after $i - 2$ pops, $i - 1$ is the smallest and $i$ is the second smallest remaining
     number. This fails whenever $k \ge n - 3$ (`n ≥ 6`): at $n = 6$, $\tau = 7124635 \in S_7$
     has $\mathrm{SC}_{213}(\tau) = \pi = 1243567$ and $k = \mathrm{CRO}(\mathrm{SC}_{213}(\tau)) = 4$,
     with $\pi_3 = 4 \ne 3$ and $\pi_4 = 3 \ne 4$ (and after $1$ pop for $i = 3$, the second
     smallest remaining number is $3$, not $\pi_3 = 4$).

   **Counterexample and repair**: Verified concretely at `n = 6` (`lemma4_proof_prefix_counterexample`)
   and universally for all `n ≥ 6` (`lemma4_proof_prefix_counterexample_forall`) in
   `Papers/arxiv_2408_05378/TraceSymmetry.lean`. The conclusion of Theorem 3.9 remains true on
   $S_{n+1}$ and is proved directly via the general monotonicity theorem
   `cro_permInd_lt_perm213` in `lemma4_targetPerm213_relative_order`.

3. **Theorem 3.8 illustrative preimage list (`proofs.tex:132`)**:
   In the stacked display of the $n$ preimages of $\pi = 12\cdots(n-1)(n+1)n$ under
   $\mathrm{SC}_{312}$ (`proofs.tex:128-132`), the final row prints `n(n-2)...321(n-1)(n+1)`,
   which is not a preimage of $\pi$ (at $n = 4$, $\mathrm{SC}_{312}(42135) = 15324 \ne 12354$; the
   $m = n - 2$ and $m = n - 1$ preimages from `proofs.tex:123` are `n(n-2)...321(n+1)(n-1)`
   and `n(n-1)...21(n+1)`).

   **Counterexample and repair**: Verified at `n = 4` (`theorem4_preimage_list_typo_counterexample`)
   in `Papers/arxiv_2408_05378/HookPatterns.lean`; the theorem statement, proof formula (`proofs.tex:123`),
   and formalization `preimage312` are unaffected.

*(Minor typesetting note: Figure 1 frames 2–3 in `introduction.tex:31, 37` print input strings
`2431` and `431` rather than `2413` and `413` before frame 4 restores `413`; the resulting output
$\mathrm{SC}_{213}(52413) = 21345$ matches `fig1_sc213_52413_example`.)*

## Source & Attribution

- **Title**: *Fertility Numbers of Consecutive $S_3$ Pattern-Avoiding Stack-Sorting maps*
- **Author(s)**: Jurgis Kemeklis
- **Copyright**: Copyright © 2024 Jurgis Kemeklis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.05378 (`arXiv:2408.05378v2`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
