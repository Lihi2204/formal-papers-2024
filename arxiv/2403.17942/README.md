# Formalization of *A Note On Lookahead In Real Life And Computing* (`arXiv:2403.17942`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A Note On Lookahead In Real Life And Computing*
- **Author(s)**: Burle Sharma, Rakesh Mohanty, Sucheta Panda
- **Copyright**: Copyright © 2024 Burle Sharma, Rakesh Mohanty, Sucheta Panda (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.17942 (`arXiv:2403.17942v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

`arXiv:2403.17942` is an expository survey and taxonomy note introducing offline, online, and semi-online algorithmic frameworks, competitive analysis, qualitative real-life applications, brief summaries of ten computing problems, and a taxonomy of lookahead models (weak, strong, static, dynamic, short, medium, and long). The source paper contains no numbered theorem or proof environments.

This Lean 4 formalization faithfully models every formal mathematical definition and problem framework stated in `main.tex` on canonical `Mathlib` and `CslibFrontier` carriers, and proves their core structural hierarchy, exact offline/online correspondence, weak-versus-strong separation, ski-rental optimality with lookahead, dynamic-lookahead list-update bounds, two-machine scheduling lookahead separation, and online graph-coloring buffer simulation under standard Lean axioms. Informal real-life vignettes (§2), purely qualitative timeframe categories (§4.5–§4.7), and prose problem descriptions without formal mathematical statements (§3.3–§3.4, §3.6–§3.7, §3.9–§3.10, §5) carry no formal mathematical claims and are left outside the Lean development.

## Module Structure

- `Papers/arxiv_2403_17942/Defs.lean`: weak and strong lookahead windows (`weakLookaheadWindow`, `strongLookaheadIndices`, `strongLookaheadLen`, `strongLookaheadWindow`), unified `LookaheadModel` and `LookaheadStrategy` over `Cslib.DataStructure.Online.Problem`, offline optimum `optCost`, and competitive analysis (`IsCompetitive`, `IsRealCompetitive`).
- `Papers/arxiv_2403_17942/Taxonomy.lean`: exact correspondence between pure online `Cslib.DataStructure.Online.DetStrategy` and `zeroLookahead`, `OPT(σ)` equivalence for competitive analysis, strategy lifting along recoverable lookahead models, and discrete characterization and strict separation of weak versus strong lookahead.
- `Papers/arxiv_2403_17942/ComputingApplications.lean`: list-update dynamic lookahead over `Cslib.DataStructure.ListUpdate`, general `(r, b)` ski rental with lookahead extending `Cslib.DataStructure.Online.SkiRental`, two-machine job scheduling with release times and lookahead, and online graph coloring with lookahead and buffer capacity over `SimpleGraph (Fin n)` and `SimpleGraph.chromaticNumber` with cross-size prefix causality.

## Upstream Carriers Reused

- `CslibFrontier.DataStructure.Online.Basic`: `Cslib.DataStructure.Online.Problem`, `DetStrategy`, `ValidSchedule`, `scheduleCost`, `DetStrategy.IsCompetitive`
- `CslibFrontier.DataStructure.ListUpdate.Basic` & `MoveToFront`: `Cslib.DataStructure.ListUpdate.problem`, `IsArrangement`, `mtf`, `mtf_isCompetitive`
- `CslibFrontier.DataStructure.Online.SkiRental`: `Cslib.DataStructure.Online.SkiRental.problem`, `breakEven`, `breakEven_isCompetitive_two`, `not_isCompetitive_one`
- `Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex`: `SimpleGraph`, `SimpleGraph.Coloring`, `SimpleGraph.Colorable`, `SimpleGraph.chromaticNumber`

## Source-to-Lean Correspondence

All declarations live in `namespace Papers.arxiv_2403_17942`. Entries marked *definition* formalize definitions explicitly stated in `main.tex`; entries marked *derived property / witness* prove structural consequences, comparisons, or non-degenerate non-vacuity witnesses directly from those definitions.

| Source section (`main.tex` lines) | Role | Lean declaration(s) |
| :--- | :--- | :--- |
| §1.2–§1.3 Offline / Online / Semi-Online (`main.tex:65-128`, Table 1) | Definition & derived hierarchy | `LookaheadModel`, `zeroLookahead`, `fullLookahead`, `LookaheadStrategy`, `ofDetStrategy`, `toDetStrategy`, `ofDetStrategy_isCompetitive_iff`, `toDetStrategy_isCompetitive_iff`, `LookaheadStrategy.optCost_le_cost`, `zeroLookahead_recoverable`, `recoverable_fullLookahead`, `LookaheadModel.Recoverable.exists_strategy_cost_eq` |
| §1.4 Competitive Analysis (`main.tex:129-135`) | Definition & derived equivalence | `HasValidSchedule`, `IsOfflineOptimal`, `optCost`, `exists_isOfflineOptimal`, `LookaheadStrategy.IsCompetitive`, `LookaheadStrategy.IsRealCompetitive`, `LookaheadStrategy.isCompetitiveFrom_iff_optCost`, `LookaheadStrategy.isRealCompetitiveFrom_iff_optCost` |
| §3.1 List Update & §4.4 Dynamic Lookahead (`main.tex:210-222, 304-306`) | Definition, derived bounds & witness | `dynamicLookaheadSize`, `dynamicLookahead`, `dynamicLookaheadSize_lt_card`, `dynamicLookahead_recoverableOn_static`, `dynamicLookahead_lift_static`, `dynamicLookahead_not_constant`, `mtf_zeroLookahead_isCompetitive`, `dynamicLookahead_fin3_witness` |
| §3.2 Ski Rental Problem (`main.tex:224-227`) | Definition, derived optimality & separation | `skiRentalStepCost`, `skiRentalProblem`, `skiRentalProblem_one_eq`, `skiRental_optCost_eq`, `skiRentalLookahead`, `skiRentalLookahead_cost_eq_opt`, `skiRentalLookahead_isCompetitive_one`, `skiRental_breakEven_zeroLookahead_isCompetitive`, `skiRental_lookahead_beats_online` |
| §3.5 Two-Machine Scheduling Problem (`main.tex:245-252`) | Definition, derived validity & witness | `SchedulingJob`, `TwoMachineAssignment`, `TwoMachineAssignment.completion`, `TwoMachineAssignment.totalCompletion`, `TwoMachineAssignment.Valid`, `twoMachine_totalCompletion_lower_bound`, `alternatingStart`, `sptAlternatingAssignment`, `sptAlternatingAssignment_valid`, `twoMachineScheduling_lookahead_wait_witness` |
| §3.8 Online Graph Coloring with Lookahead & Buffer (`main.tex:269-277`) | Definition, derived simulation & witness | `revealedGraph`, `RevealedPrefixAgree`, `OnlineColoringLookahead`, `OnlineColoringLookahead.causal_same`, `OnlineColoringLookahead.numColors`, `OnlineColoringLookahead.IsCompetitive`, `OnlineColoringLookahead.chromaticNumber_le_numColors`, `BufferedOnlineColoring`, `BufferedOnlineColoring.causal_same`, `buffered_simulates_lookahead`, `firstFitOnlineColoring`, `firstFitOnlineColoring_complete3_witness` |
| §4.1–§4.3 Weak, Strong & Static Lookahead (`main.tex:289-303`) | Definition, derived hierarchy & witness | `weakLookaheadWindow`, `strongLookaheadIndices`, `strongLookaheadLen`, `strongLookaheadWindow`, `weakLookahead`, `strongLookahead`, `strongLookaheadIndices_nonempty_iff`, `strongLookaheadLen_spec`, `min_le_strongLookaheadLen`, `weakLookaheadWindow_prefix_strongLookaheadWindow`, `weakLookahead_recoverable_strongLookahead`, `strongLookahead_recoverable_of_le`, `strongLookahead_strictly_longer_witness` |

## Formalization Notes

1. **Expository source structure**: Because `main.tex` is a survey note with no numbered theorem environments, this package formalizes the explicit mathematical models and definitions from §§1.2–1.4, 3.1, 3.2, 3.5, 3.8, and 4.1–4.4 and verifies their core structural properties (hierarchy lifting, weak-versus-strong separation, ski-rental optimality with lookahead, dynamic-lookahead bounds, two-machine scheduling alternation and wait-vs-execute separation, and buffer simulation of lookahead in online graph coloring) alongside concrete non-degenerate witnesses.
2. **Domain and end-of-sequence boundary in strong lookahead (§4.2, `main.tex:294, 298`)**: The paper defines $t' = \min \{ s > t \mid \mathrm{card}(\{\sigma(t), \sigma(t+1), \dots, \sigma(s)\}) = l + 1 \}$ for $l \ge 1$. For the degenerate boundary `l = 0`, `strongLookaheadLen` evaluates directly to `0` (matching zero lookahead). For $l \ge 1$, when the remaining suffix after position $t$ contains fewer than $l$ distinct items different from $\sigma(t)$, that index set is empty; following standard list-update lookahead semantics (Albers 1998), `strongLookaheadLen` defaults to the remaining suffix length `fut.length` (revealing all remaining requests), and `strongLookaheadLen_spec` establishes the exact minimal characterization whenever at least $l$ distinct new items appear in the suffix.
3. **List-update cost model alignment (§3.1, §4.4, `main.tex:213-216, 305`)**: `dynamicLookahead` is instantiated directly on `Cslib.DataStructure.ListUpdate.problem α`, where `IsArrangement s` models duplicate-free permutations of `α` and `s.idxOf r + 1` gives the 1-based access position `i`, so `dynamicLookaheadSize s r = s.idxOf r = i - 1`.
4. **Online graph coloring prefix causality and buffer indexing (§3.8, `main.tex:274-276`)**: Vertices arrive sequentially as `0, ..., n - 1` on `Fin n` (1-based steps `1, ..., n`). Both `OnlineColoringLookahead.causal` and `BufferedOnlineColoring.causal` enforce cross-size prefix causality via `RevealedPrefixAgree G₁ G₂ m` over arbitrary vertex counts `n₁, n₂`, preventing strategies from inspecting the total graph size `n` before the end of the input stream is visible. In `BufferedOnlineColoring b`, each vertex `v` is committed at a causal 1-based step `commitStep n G v ∈ [v.val + 1, n + 1]`—where `t ≤ n` commits during online step `t` and `n + 1` represents flushing remaining buffered vertices after the stream terminates—satisfying the paper's invariant that by the end of every online step `t ≤ n`, at least `t - b` vertices are colored (`buffer_bound`).
