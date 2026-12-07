# Tight Streaming Lower Bounds for Deterministic Approximate Counting

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of **Tight Streaming Lower Bounds for Deterministic Approximate Counting** by Yichuan Wang (`arXiv:2406.12149`; *ACM Transactions on Algorithms*, 2026; DOI `10.1145/3821634`).

## Source & Attribution

- **Title**: *Tight Streaming Lower Bounds for Deterministic Approximate Counting*
- **Author(s)**: Yichuan Wang
- **Copyright**: Copyright © 2026 Yichuan Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.12149 (`arXiv:2406.12149v1`); DOI: https://doi.org/10.1145/3821634
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Conventions

All formalizable definitions, propositions, lemmas, theorems, and corollaries across Sections 1–7 of `main.tex` (`arXiv:2406.12149`) are proved unconditionally in Lean 4 under standard Lean axioms (`0` `sorry`s, `0` megatheorem axioms).

- **Computational models**: Deterministic read-once branching programs (`PaperLib.Computability.ROBP` in `PaperLib.Computability.Circuit.BranchingProgram`) and single-pass deterministic streaming algorithms (`Cslib.Streaming.Algorithm` in `CslibFrontier.Computability.Streaming.Basic`), connected by the width-preserving reductions `streamingToROBP` (for finite state spaces) and `streamingToROBPOfSpaceLE` (for `Cslib.Streaming.Algorithm.SpaceLE`).
- **Conditional and asymptotic statements**: The conditional quantile-sketch reduction of Gupta, Singhal, and Wu is proved directly from the `ROBPComputesQuantile` / `StreamComputesQuantile` specification and discharged unconditionally via the `k`-counter lower bound. Asymptotic `O`, `Ω`, `Θ`, and `≫` statements are formalized both with explicit universal constants and in existential constant form.
- **Open problems**: The two open problems (`\label{intro.open}` / `\label{open.k-par}` and `\label{open.heavyhitters}`) are formalized as `Prop` predicates (`Papers.arxiv_2406_12149.KParallelLinearBaseWidthConj` and `Papers.arxiv_2406_12149.HeavyHittersListOnlyConj`).
- **Minor source notation note**: In `main.tex`, `\label{thm.algo.small-err}` writes `\approxcount[n, \Delta]` on alphabet `[k]` where `k`-counter approximate counting `\approxcountc k[n, \Delta]` is used in the proof, and `\label{lem.k-par.growth}` cites `\Cref{prop.rect-k-counter}` where `\Cref{prop.rect-k-par}` is intended; both theorem statements hold as formalized.

## Section-to-Module Map

| Paper Section / Labels | Module | Key Declarations |
| :--- | :--- | :--- |
| Section 3, Section 7 defs, Open Problems | `Papers.arxiv_2406_12149.Defs` | `ComputesApproxCount`, `ComputesApproxCountK`, `ComputesApproxCountParallel`, `HeavyHittersRel`, `ROBPComputesQuantile`, `StreamComputesQuantile`, `minApproxCountError`, `minApproxCountKWidth`, `constMidpointROBP`, `exactKCounterROBP`, `KParallelLinearBaseWidthConj`, `HeavyHittersListOnlyConj` |
| Combinatorial simplex counts & binomial inequalities | `Papers.arxiv_2406_12149.SimplexCounting` | `simplexFinset`, `simplexFinset_card`, `sum_simplexFinset_min`, `sum_range_max_zero_choose_sub_eq`, `pow_div_factorial_le_ringChoose`, `smallErr_m_ge_k_of_small_w_bound`, `kPar_width_interpolation` |
| Sections 4.1 & 5.1 | `Papers.arxiv_2406_12149.RectangleLabeling` | `kCounterRect`, `kCounterRectSet`, `prop_rect_k_counter_step`, `prop_rect_k_counter_final`, `exists_rect_mem_kCounterRectSet`, `kParallelRect`, `kParallelRectSet`, `prop_rect_k_par_step`, `prop_rect_k_par_final` |
| Sections 1 & 4 | `Papers.arxiv_2406_12149.KCounterLowerBound` | `kCounterPhi`, `kCounterPhi_step_growth`, `kCounterPhi_final_le`, `kCounter_width_m_lower_bound`, `kCounter_smallWidth_error_lb`, `kCounter_width_lower_bound_standard`, `kCounter_space_lower_bound`, `kCounter_streaming_space_lower_bound`, `kCounter_streaming_spaceLE_lower_bound`, `intro_thm_main`, `intro_thm_robp_lb`, `kCounter_smallErr_width_lb` |
| Sections 1 & 5 | `Papers.arxiv_2406_12149.KParallelLowerBound` | `kParallelCube`, `kParallelPhi`, `kParallelPhi_step_growth`, `kParallelPhi_final_le`, `kParallel_width_explicit_lb`, `kParallel_width_lower_bound`, `intro_thm_k_par`, `kParallel_stream_space_lower_bound`, `kParallel_stream_spaceLE_lower_bound` |
| Section 6 | `Papers.arxiv_2406_12149.Algorithms` | `smallWidthROBP`, `exists_approxCount_smallWidth`, `roundCounts`, `smallErrKCounterROBP`, `exists_approxCountK_smallErr` |
| Sections 1 & 6 | `Papers.arxiv_2406_12149.TightBounds` | `tight_smallWidth_error`, `intro_thm_tight_small_w`, `tight_smallErr_width`, `intro_thm_tight_small_err` |
| Sections 1 & 7 | `Papers.arxiv_2406_12149.Implications` | `heavyHitters_robp_space_lower_bound`, `heavyHitters_stream_space_lower_bound`, `heavyHitters_stream_spaceLE_lower_bound`, `intro_thm_lb_heavyhitters`, `quantile_space_lower_bound_conditional`, `approxCountK_standard_error_space_lb`, `quantile_robp_space_lower_bound`, `quantile_stream_space_lower_bound`, `intro_thm_lb_quantile` |

## Umbrella Module

`Papers.arxiv_2406_12149` (`Papers/arxiv_2406_12149.lean`) re-exports the entire formalization.
