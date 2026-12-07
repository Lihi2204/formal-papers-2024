# The Camel-Banana Problem (`arXiv:2403.19667v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Michiel de Bondt's paper *The Camel-Banana Problem* (`arXiv:2403.19667v2`, originally published in *Nieuw Archief voor Wiskunde*, Vierde serie, Deel 14, No. 3, November 1996, pp. 415–426, with the revised February 10, 2024 proof of Lemma B).

## Formalization Notes

None. All active compiled definitions, formulas, lemmas, and theorems in `arXiv:2403.19667v2` (`cbt.tex`) hold as stated.

## Source & Attribution

- **Title**: *The Camel-Banana Problem*
- **Author(s)**: Michiel de Bondt
- **Copyright**: Copyright © 2024 Michiel de Bondt (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.19667 (`arXiv:2403.19667v2`); *Nieuw Archief voor Wiskunde*, Vierde serie, Deel 14, No. 3, November 1996, pp. 415–426
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All active compiled definitions, properties `(a)`–`(c)`, recurrences, closed-form identities, lemmas, constructive strict executions, theorems (**Theorem I**, **Theorem II**, **Lemma A**, **Lemma B**, and **Theorem III**), numerical evaluations (`N = 1, ..., 7` and `N = 73083734`), and the `N = 7` first-two-steps interchange (`uwcStrategy_seven_interchange`) in `arXiv:2403.19667v2` (`cbt.tex`) are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

- `Papers/arxiv_2403_19667.lean`: Public root module re-exporting the formalization.
- `Papers/arxiv_2403_19667/Defs.lean`: Physical desert itinerary transition rules (`CamelStage`, `initStage`, `Action`, `validStep`, `strictValidStep`, `ValidExec`, `StrictValidExec`), structural invariants (`StageInv`), non-increasing eating-position rearrangement (`sortedEatPos`), weighted partial sums (`weightedPartialSum`), and `[β, ∞)` walk variation/forward-distance identities (`walkVar`, `walkFwd`).
- `Papers/arxiv_2403_19667/UWCStrategy.lean`: Operational UWC-strategy transitions (`uwcStep`, `uwcConfig`), eating positions `e_k` (`uwcEatPos`), penetration distance `c(N)` (`uwcDist`), meal-time pair invariants `(b)` and `(c)`, `e_N = 0` (`uwcEatPos_last`), and recurrence `(1)` (`uwcEatPos_rec`).
- `Papers/arxiv_2403_19667/UWCProperties.lean`: Monotonicity `e_N ≤ ... ≤ e_1` (`uwcEatPos_antitone`), half-mile span property `(a)` (`uwcEatPos_pair_span`, `uwcConfig_sorted_and_span`), explicit example tables for `N = 3, ..., 7`, and affine weights `λ_{n,i}` (`uwcAffineCoeff`, `uwcAffineCoeff_sum_one`, `uwcDist_affine_repr`).
- `Papers/arxiv_2403_19667/ClosedForm.lean`: **Theorem I** (`uwcDist_odd_rec`, `uwcDist_even_rec`), monotonicity `uwcDist_mono`, closed-form formula `(2)` for `F(n, m)` (`uwcClosedF`), functional identities `(3)`–`(5)` (`uwcClosedF_scale`, `uwcClosedF_odd`, `uwcClosedF_even`), **Theorem II** (`uwcDist_eq_closedForm`: `c(n) = F(n, h(n))`), and `uwcDist_73083734`.
- `Papers/arxiv_2403_19667/WalkBounds.lean`: Piecewise-linear `[β, ∞)` walk-variation estimates (`walkVar_no_eat_le`, `walkVar_bound_of_fuel_one`) across half-mile pre-meal and post-meal intervals.
- `Papers/arxiv_2403_19667/LemmaAB.lean`: UWC weighted partial sums `s_n` (`uwcS`), **Lemma A** (`lemmaA_rec`, `lemmaA_upper`), **Lemma B** (`lemmaB_upper`, `lemmaB_rec`), and descending induction `s'_n ≤ s_n` (`weightedPartialSum_le_uwcS`).
- `Papers/arxiv_2403_19667/UWCExecution.lean`: Constructive strict UWC execution achieving `c(N)` (`uwcStrategy_achievable_strict`, `uwcStrategy_achievable`) and the `N = 7` first-two-steps interchange execution (`uwcStrategy_seven_interchange`).
- `Papers/arxiv_2403_19667/Optimality.lean`: **Theorem III** (`uwcStrategy_optimal`, `uwcStrategy_optimal_strict`), exact maximum penetration distance (`uwcStrategy_max_dist`, `uwcStrategy_max_dist_strict`), and `uwcStrategy_max_dist_73083734`.
