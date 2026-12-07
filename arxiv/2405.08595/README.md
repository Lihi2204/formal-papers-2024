# Online Busy Time Scheduling with Flexible Jobs

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Online busy time scheduling with flexible jobs* by Susanne Albers and G. Wessel van der Heijden (`arXiv:2405.08595`). Every compiled definition, algorithm, lemma, theorem, and corollary in `main.tex` is formalized in `namespace Papers.arxiv_2405_08595` and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero megatheorems.

## Source & Attribution

- **Title**: *Online busy time scheduling with flexible jobs*
- **Author(s)**: Susanne Albers, G. Wessel van der Heijden
- **Copyright**: Copyright © 2024 Susanne Albers, G. Wessel van der Heijden (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.08595 (`arXiv:2405.08595v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalized Results

All declarations live under `namespace Papers.arxiv_2405_08595` and are re-exported by `Papers.arxiv_2405_08595` (`Papers/arxiv_2405_08595.lean`).

| Source item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Scheduling model, span, busy time, competitive ratio (§1) | `Job`, `JobInstance`, `Schedule`, `IsFeasible`, `span`, `busyTime`, `optBusyTime`, `OnlineAlgorithm`, `OnlineAlgorithm.IsCompetitive` | `Defs.lean` |
| Lemma `lem:unbounded_uniform_lb_independent_set` (`main.tex:167`) | `exists_nonconsecutive_sum_ge_half` | `UnboundedUniformLB.lean` |
| Theorem `thm:unbounded_uniform_lb` (`main.tex:186`) | `unbounded_uniform_lower_bound` | `UnboundedUniformLB.lean` |
| Algorithm 1 `alg:unbounded_uniform_scheduler` (`main.tex:216`) | `unboundedUniformAlg`, `unboundedUniformAlgUniform` | `UnboundedUniform.lean` |
| Theorem `thm:unbounded_uniform` (`main.tex:231`) | `unbounded_uniform_tight`, `unboundedUniformAlg_two_competitive`, `unboundedUniformAlgUniform_two_competitive` | `UnboundedUniform.lean` |
| Corollary `col:unbounded_agreeable_lb` (`main.tex:257`) | `unbounded_agreeable_lower_bound` | `UnboundedUniformLB.lean` |
| Lemma `lem:unbounded_agreeable_ordered_jobs` (`main.tex:262`) | `exists_optimal_release_ordered` | `UnboundedAgreeable.lean` |
| Algorithm 2 `alg:unbounded_agreeable_scheduler` (`main.tex:278`) | `unboundedAgreeableAlg` | `UnboundedAgreeable.lean` |
| Lemma `lem:unbounded_agreeable_consecutive_flag_jobs` (`main.tex:307`) | `unboundedAgreeable_consecutive_flag_jobs` | `UnboundedAgreeable.lean` |
| Lemma `lem:unbounded_agreeable_alg_2_competitive` (`main.tex:321`) | `unboundedAgreeable_two_competitive` | `UnboundedAgreeable.lean` |
| Theorem `thm:unbounded_agreeable` (`main.tex:353`) | `unbounded_agreeable_tight` | `UnboundedAgreeable.lean` |
| Lemma `lem:bounded_uniform_lb` (`main.tex:373`) | `bounded_uniform_lower_bound` | `BoundedUniformLB.lean` |
| Algorithm 3 `alg:busy_time_uniform_scheduler` (`main.tex:416`) | `uniformSchedulerAlg`, `uniformSchedulerAlgUniform` | `BoundedUniformAlg.lean`, `BoundedUniform.lean` |
| Theorem `thm:bounded_uniform` (`main.tex:439`) | `bounded_uniform_two_competitive`, `uniformSchedulerAlg_two_competitive` | `BoundedUniform.lean` |
| Definition (Track, `main.tex:482`) | `IsTrack` | `Defs.lean` |
| Koehler–Khuller `Extend(2)` job fixing (`main.tex:479, 557`) | `extendTwoAlg`, `extendTwoAlg_five_competitive`, `fixInstance` | `ExtendTwo.lean` |
| Algorithm 4 `alg:online_greedy_tracking` (`main.tex:505`) | `onlineGreedyTrackingAlg`, `onlineGreedyTrackingGeneralAlg` | `OnlineGreedyTracking.lean`, `BoundedGeneral.lean` |
| Lemma `lem:bounded_general_OnlineGreedyTracking` (`main.tex:521`) | `onlineGreedyTracking_four_competitive` | `OnlineGreedyTracking.lean` |
| Theorem `thm:bounded_general_ub` (`main.tex:558`) | `bounded_general_nine_competitive` | `BoundedGeneral.lean` |
| Non-degenerate domain non-vacuity witnesses | `domain_nonvacuity_witness` | `BoundedGeneral.lean` |

## Module Overview

- `Papers/arxiv_2405_08595/Defs.lean`: Core scheduling model, Lebesgue-measure span and busy time, cell decomposition, connected interval components, load lower bound `totalLoad_le_mul_busyTime`, and uniform scaling invariance.
- `Papers/arxiv_2405_08595/UnboundedUniformLB.lean`: Matching `2`-competitiveness lower bound for unbounded parallelism with uniform jobs (and strictly agreeable deadlines), proved via the independent-set half-sum lemma.
- `Papers/arxiv_2405_08595/UnboundedUniform.lean`: `2`-competitive `0`-lookahead algorithm `UnboundedUniform(α)` and tight `2`-competitiveness for unbounded parallelism with uniform jobs.
- `Papers/arxiv_2405_08595/UnboundedAgreeable.lean`: Release-ordered optimal schedule lemma, `UnboundedAgreeable`, consecutive flag-job separation, and tight `2`-competitiveness for unbounded parallelism with agreeable deadlines.
- `Papers/arxiv_2405_08595/BoundedUniformLB.lean`: `√2`-competitiveness lower bound for bounded parallelism `g ≥ 2` and uniform jobs.
- `Papers/arxiv_2405_08595/BoundedUniformAlg.lean` & `BoundedUniform.lean`: `UniformScheduler` (`0`-lookahead), bundle-separation invariants, optimal unit-slice decomposition, and `2`-competitiveness for bounded parallelism `g ≥ 1` and uniform jobs.
- `Papers/arxiv_2405_08595/ExtendTwo.lean`: Self-contained proof of Koehler and Khuller's `5`-competitive `0`-lookahead algorithm `Extend(2)` for unbounded parallelism and arbitrary processing times, plus the rigid job-fixing reduction `fixInstance`.
- `Papers/arxiv_2405_08595/OnlineGreedyTrackingCore.lean`, `OnlineGreedyTrackingInv.lean`, & `OnlineGreedyTracking.lean`: Event-driven state machine, track-disjointness, No-Drop and pointwise multiplicity invariants, lookahead causality, and `4`-competitiveness of `OnlineGreedyTracking` with `p_max` lookahead for bounded parallelism `g ≥ 2`.
- `Papers/arxiv_2405_08595/BoundedGeneral.lean`: Composition of `Extend(2)` job fixing with `OnlineGreedyTracking` yielding the `9`-competitive `p_max`-lookahead algorithm for arbitrary flexible jobs, together with non-degenerate multi-job domain witnesses.

## Build & Verification

```bash
lake build
```
