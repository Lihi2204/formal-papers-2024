# How to Relax Instantly: Elastic Relaxation of Concurrent Data Structures (`arXiv:2403.13644`)

## Source & Attribution

- **Title**: *How to Relax Instantly: Elastic Relaxation of Concurrent Data Structures*
- **Author(s)**: Kåre von Geijer, Philippas Tsigas
- **Copyright**: Copyright © 2024 Kåre von Geijer, Philippas Tsigas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.13644 (`arXiv:2403.13644`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes the mathematical definitions, operational models, rank-error bounds, linearizability results, and bounded-window-shift progress properties from Kåre von Geijer and Philippas Tsigas, *"How to Relax Instantly: Elastic Relaxation of Concurrent Data Structures"* (`arXiv:2403.13644`). All theorems are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using `Cslib.LTS` for concurrent transition systems and `Cslib.Distributed.ConcurrentObjects` (`CslibFrontier`) for sequential specifications and linearizability.

## Formalized Results

Every compiled mathematical definition, lemma, theorem, and correctness property in `main.tex` is formalized in `namespace Papers.arxiv_2403_13644`:

| Source item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Static $k$-out-of-order stack & FIFO queue specifications (§1, `main.tex:169`; §4, `main.tex:289`) | `KOutOfOrderStackStep`, `kOutOfOrderStackSpec`, `kOutOfOrderStackSpec_mono`, `KOutOfOrderQueueStep`, `kOutOfOrderQueueSpec`, `kOutOfOrderQueueSpec_mono` | `RelaxationSpec` |
| Elastic out-of-order relaxation & static embedding (§3, `main.tex:265`) | `ElasticItem`, `ElasticState`, `ElasticOutOfOrderStackStep`, `ElasticOutOfOrderQueueStep`, `elasticOutOfOrderStackSpec`, `elasticOutOfOrderQueueSpec`, `static_mem_elasticOutOfOrderStackSpec`, `static_mem_elasticOutOfOrderQueueSpec` | `RelaxationSpec` |
| Linearizability bridge for complete sequential legal histories (§1, `main.tex:169`) | `isLinearizable_of_complete_sequential_legal` | `RelaxationSpec` |
| Definition of a *Lateral* (§3, `main.tex:271–273`) | `LateralNode`, `Lateral`, `Lateral.pairwise_disjoint`, `Lateral.existsUnique_node_of_mem_span`, `Lateral.coveredRows_eq_Ico` | `Lateral` |
| Lateral *consistency* & window updates (§3, `main.tex:275`) | `Lateral.IsConsistent`, `Lateral.appendWindow`, `Lateral.appendWindow_isConsistent`, `Lateral.widenNode`, `Lateral.widenNode_isConsistent`, `Lateral.exists_consistent_elastic_lateral_witness`, `Lateral.exists_inconsistent_lateral_witness` | `Lateral` |
| Static 2D stack operational model (`2Dc-Stack`, §2.1, `main.tex:250–256`; App. A, `main.tex:322–339`) | `TaggedStackItem`, `Static2DStackState`, `Static2DStackAction`, `Static2DStackTr`, `static2DStackLTS`, `Static2DStackReachable`, `Static2DStackInv`, `static2DStackInv_of_reachable` | `Static2DStack` |
| Lemma `\label{lemma:substack-onesided-bound}` (App. A, `main.tex:340–346`) | `OneSidedBound`, `substack_onesided_bound`, `exists_reachable_strict_low_slack`, `exists_reachable_strict_high_slack` | `Static2DStack`, `Static2DStackLinearizability` |
| Theorem `\label{thm:original_six}` — tighter proof bound (`main.tex:363`) & $2.5 \cdot \mathrm{depth} \cdot (\mathrm{width} - 1)$ specialization (`main.tex:289`) | `static2DStackTightBound`, `static2DStackTightBound_half_depth`, `static2DStack_rankError_le_tight`, `static2DStack_trace_legal_tight`, `static2DStack_trace_linearizable_tight` | `Static2DStack`, `Static2DStackLinearizability` |
| Theorem `\label{thm:original_six}` — stated bound (App. A, `main.tex:348–354`) | `static2DStackStatedBound`, `static2DStackTightBound_le_stated`, `static2DStack_rankError_le`, `static2DStack_trace_legal`, `static2DStack_trace_linearizable` | `Static2DStack`, `Static2DStackLinearizability` |
| Bounded window shifts without sub-stack progress for static 2D stack (§4, `main.tex:292`) | `static2DStack_shifts_without_op_le` | `Static2DStackLinearizability` |
| Elastic 2D FIFO queue with `Lateral`, consistency preservation & per-window rank-error bound (§1, `main.tex:189`; §3, `main.tex:265–275`) | `TaggedQueueItem`, `Elastic2DQueueState`, `Elastic2DQueueAction`, `Elastic2DQueueTr`, `elastic2DQueueLTS`, `Elastic2DQueueReachable`, `Elastic2DQueueInv`, `elastic2DQueue_lateral_consistent`, `elastic2DQueue_rankError_le`, `exists_elastic2DQueue_reconfig_witness` | `Elastic2DQueue` |
| Static / bounded 2D queue $\mathrm{depth} \cdot (\mathrm{width} - 1)$ bound & linearizability (§2.1, `main.tex:250–253`; §4, `main.tex:289`) | `QueueTraceBounded`, `elastic2DQueue_trace_legal_bounded`, `elastic2DQueue_trace_linearizable_bounded` | `Elastic2DQueue` |
| Bounded tail-window shifts without enqueue progress for elastic 2D queue (§4, `main.tex:292`) | `elastic2DQueue_tailShifts_without_enqueue_le` | `Elastic2DQueue` |

## Upstream Libraries Used

- `Cslib.Foundations.Semantics.LTS.Basic`: `Cslib.LTS`, `Cslib.LTS.MTr`, `Cslib.LTS.CanReach`, `Cslib.LTS.mtrInv_of_trInv`
- `CslibFrontier.Computability.Distributed.ConcurrentObjects.Linearizability.Basic`: `Cslib.Distributed.ConcurrentObjects.Event`, `Cslib.Distributed.ConcurrentObjects.History`, `Cslib.Distributed.ConcurrentObjects.SeqSpec`, `Cslib.Distributed.ConcurrentObjects.History.IsSequential`, `Cslib.Distributed.ConcurrentObjects.History.IsLegal`, `Cslib.Distributed.ConcurrentObjects.IsLinearizable`

## Module Structure

- `Papers/arxiv_2403_13644.lean`: root umbrella importing all five submodules.
- `Papers/arxiv_2403_13644/RelaxationSpec.lean`: static $k$-out-of-order and elastic out-of-order sequential specifications as canonical `SeqSpec` values, monotonicity, static-to-elastic embedding, and the linearizability bridge.
- `Papers/arxiv_2403_13644/Lateral.lean`: `LateralNode`, `Lateral`, disjointness and unique row-coverage theorems, consistency, append/widen preservation, and positive/negative witnesses.
- `Papers/arxiv_2403_13644/Static2DStack.lean`: operational `Cslib.LTS` model of the static 2D stack, inductive invariants, Lemma `\label{lemma:substack-onesided-bound}`, and Theorem `\label{thm:original_six}` (both tight and stated bounds, plus the $2.5 \cdot \mathrm{depth} \cdot (\mathrm{width} - 1)$ specialization).
- `Papers/arxiv_2403_13644/Static2DStackLinearizability.lean`: history legality and linearizability theorems for the static 2D stack, the bounded-shifts-without-progress theorem, and reachable witnesses strictly separating both branches of Lemma `\label{lemma:substack-onesided-bound}`.
- `Papers/arxiv_2403_13644/Elastic2DQueue.lean`: operational `Cslib.LTS` model of the elastic 2D FIFO queue with a `Lateral`, consistency preservation, per-window rank-error bound, bounded-trace linearizability ($\mathrm{depth} \cdot (\mathrm{width} - 1)$), bounded tail shifts without enqueue progress, and an elastic reconfiguration witness.

## Formalization Notes

- **Compiled source scope**: This formalization covers all mathematical definitions, invariants, bounds, and correctness claims present in the compiled source `main.tex` (`arXiv:2403.13644`). Section 5 (*Evaluation*) reports empirical C benchmarks and is not a deductive claim.
- **Theorem `\label{thm:original_six}` (`main.tex:348–365`) — tight vs. stated bound**: The theorem statement (`main.tex:352`) gives $k = (2\,\mathrm{depth} + 2\,\mathrm{shift} + \lfloor (\mathrm{depth} - 1) / \mathrm{shift} \rfloor \cdot \mathrm{shift})(\mathrm{width} - 1)$ (`static2DStackStatedBound`), whereas the proof (`main.tex:363`) establishes the tighter bound $(\mathrm{depth} + 2\,\mathrm{shift} + \lfloor (\mathrm{depth} - 1) / \mathrm{shift} \rfloor \cdot \mathrm{shift})(\mathrm{width} - 1)$ (`static2DStackTightBound`), which yields $2.5\,\mathrm{depth}(\mathrm{width} - 1)$ when $\mathrm{depth} = 2\,\mathrm{shift}$ (`main.tex:289`, formalized in `static2DStackTightBound_half_depth`). Both bounds hold unconditionally for all $\mathrm{width} \in \mathbb{N}$ and $\mathrm{depth}, \mathrm{shift} > 0$ (`static2DStack_rankError_le_tight` and `static2DStack_rankError_le`). In the formal proof of `rankError_le_tight_of_inv`, the grid-aligned lower bound $L = m \cdot \mathrm{shift}$ from Lemma `\label{lemma:substack-onesided-bound}` gives $W_{\mathrm{pop}\,x}^{\max} - L = \mathrm{depth} + (q - m)\,\mathrm{shift}$ directly, bypassing the informal intermediate remark at `main.tex:363` that $W_{\mathrm{pop}\,x}^{\max} - \mathrm{row}_x$ itself is a multiple of $\mathrm{shift}$.
- **Bounded window shifts without sub-stack progress (`main.tex:292`)**: For the static 2D stack (`static2DStack_shifts_without_op_le`), the hypothesis $0 < \mathrm{shift} < \mathrm{depth}$ (satisfied by the standard $\mathrm{shift} = \mathrm{depth} / 2$ configuration whenever $\mathrm{depth} \ge 2$) together with $0 < \mathrm{width}$ guarantees at most $3$ consecutive window shifts from any reachable state without an intervening `push` or `pop`. For the elastic 2D queue (`elastic2DQueue_tailShifts_without_enqueue_le`), any reachable state with active tail `widthBound > 0` admits at most $1$ tail-window shift without an intervening `enqueue`.
