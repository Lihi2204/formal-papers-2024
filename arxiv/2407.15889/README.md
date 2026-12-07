# Formalization of `arXiv:2407.15889`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of David Ji, Michael Li, and Daniel Wang, *"Periods and atomic firing sequences of parallel chip-firing games on directed graphs"* (`arXiv:2407.15889`), covering all compiled definitions, constructions, lemmas, propositions, theorems, corollaries, concrete examples, and open conjectures from `sn-article.tex`.

**Axiom scope**: Complete and `sorry`-free under **standard Lean axioms** only (`propext`, `Classical.choice`, `Quot.sound`). Zero external `megatheorem` axioms are used; all open conjectures from the paper are stated explicitly as named `Prop` predicates (`ConjTourney`, `ConjBipartite`, `LimCToInftyConjecture`) and never assumed as axioms.

## Formalization Notes

- **Firing threshold**: While `sn-article.tex:236` writes "exceeds its out-degree", the paper consistently means `c(v) ≥ deg⁺(v)` (as seen e.g. in Lemma 3.4, Example 3.11, and Section 4), matching `D.outDegree v ≤ c v`.
- **Periodic-phase convention**: Section 2 (`sn-article.tex:273`) shifts round indexing to start at the least preperiod `t₀`; accordingly, `c_t(v)` in the main sections corresponds to `D.parallelPeriodicOrbit c₀ t v = D.parallelOrbit c₀ (D.parallelPreperiod c₀ + t) v`.
- **Non-degenerate sizes**: `usefulTournament n` requires `3 ≤ n` (`n = 2` has bidirectional arcs) and `usefulBipartite a` requires `2 ≤ a` (`a = 1` has bidirectional arcs; line 669 writes `1 ≤ i < n` where `n = 2a`); `directedCycle n` is an orientation of `SimpleGraph.cycleGraph n` for `3 ≤ n` and a loopless strongly connected digraph for `2 ≤ n`.
- **Figure 6 (`periodic1`) TikZ arrow style**: In `sn-article.tex:1090, 1113–1131`, the cycle edges carry `<-` options in TikZ, whereas the prose construction (`sn-article.tex:1068`) and all chip-count labels (`sn-article.tex:1140–1327`) follow the orientation `v → v_{ℓ-1}^j → ⋯ → v_1^j → v`, which `atomicGraph` implements.
- **Conjectures**: `ConjTourney` and `ConjBipartite` include explicit `BddAbove` hypotheses on `achievablePeriodsComplete` / `achievablePeriodsBipartite` so `tauComplete` / `tauBipartite` (`sSup`) is well-guarded against totalized `ℕ`-supremum defaults.

Formalized source: David Ji, Michael Li, Daniel Wang, *Periods and atomic firing sequences of parallel chip-firing games on directed graphs*, `arXiv:2407.15889` (`sn-article.tex`, dated 2025-04-08).

None.

All compiled mathematical definitions, lemmas, propositions, theorems, corollaries, and worked examples in `sn-article.tex` are mathematically sound and have been formalized without modification to their mathematical claims. Minor formalization conventions and typographic clarifications in the source prose (such as `c(v) ≥ deg⁺(v)` vs. "exceeds", the periodic-phase `t₀` shift convention, and TikZ arrow styling in Figure 6) are noted in `Papers/arxiv_2407_15889/README.md`.

## Source & Attribution

- **Title**: *Periods and atomic firing sequences of parallel chip-firing games on directed graphs*
- **Author(s)**: David Ji, Michael Li, Daniel Wang
- **Copyright**: Copyright © 2025 David Ji, Michael Li, Daniel Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.15889 (`arXiv:2407.15889v3`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- **Shared Foundations (`PaperLib`)**:
  - `PaperLib/Combinatorics/ChipFiring/Parallel.lean`: paper-independent theory of parallel chip-firing on finite directed and simple graphs (`Digraph.parallelStep`, `Digraph.parallelOrbit`, chip conservation, pigeonhole eventual periodicity, `Digraph.parallelPreperiod`, `Digraph.parallelPeriod`, `Digraph.parallelPeriodicOrbit`, `Digraph.parallelFire`, `Digraph.parallelFireCount`, `Digraph.convergentPeriod`, isomorphism invariance, Prisner's non-sink inactivity and acyclic period-`1` theorems, `SimpleGraph` specialization, and Jiang's constant-firing-count criterion).
- **Paper Modules (`Papers/arxiv_2407_15889/`, all in `namespace Papers.arxiv_2407_15889`)**:
  - `Papers/arxiv_2407_15889.lean`: umbrella export module.
  - `Papers/arxiv_2407_15889/Prelims.lean`: forever-passivity, non-sink inactivity, strong connectivity firing positivity, acyclic/path/tree period-`1` corollaries, undirected constant-firing-count wrappers, and sink-component restriction lemmas.
  - `Papers/arxiv_2407_15889/Cycles.lean`: `directedCycle n` (`2 ≤ n`), high-chip stabilization (`T = 1`), and divisor period characterization (`T ∣ n`).
  - `Papers/arxiv_2407_15889/Tournaments.lean`: non-existence of period `2` on `K_n` (`n ≤ 4`), Conjecture 3.8, `usefulTournament n`, firing maximality at `v₃`, the `Ω((n - 1)!)` convergent period lower bound via row-echelon elimination, and Example 3.11 (`K_4`, `T = 4`).
  - `Papers/arxiv_2407_15889/CompleteBipartite.lean`: Conjecture 3.13, `usefulBipartite a`, firing maximality at `v₄`, the `Ω(a!)` convergent period lower bound on `K_{a,a}`, and extension to unequal complete bipartite graphs `K_{a,b}` (`a ≤ b`).
  - `Papers/arxiv_2407_15889/AtomicBasic.lean`: infinite/prefix/atomic binary firing sequences, string periodicity, exclusion of all-zero strings of length `≥ 2`, realizability for lengths `1` and `2`, directed-cycle realization of non-periodic strings, Example 4.4 (`11000`), and string invariants (`countOnes`, `lastOneIndex`, `trailingZeros`) with Example 4.5.
  - `Papers/arxiv_2407_15889/AtomicMain.lean`: motor-and-waterfall digraph `atomicGraph s` and configuration `atomicInit s`, round-by-round periodic-orbit verification, Theorem 4.6 realizing every binary string containing `1`, the full strongly-connected characterization for nonempty strings, and Example 4.7 (`1010`).
  - `Papers/arxiv_2407_15889/UndirectedTwoAndConjectures.lean`: Conjecture 5.1 (`LimCToInftyConjecture`) and Appendix A Lemma A1 constructing period-`2` configurations on finite connected simple graphs (`|V| ≥ 2`).

## Source Correspondence

| Source Claim (`sn-article.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Section 2 (`\label{prelim}`, lines 236–275) | `Digraph.parallelStep`, `Digraph.parallelOrbit`, `Digraph.parallelPreperiod`, `Digraph.parallelPeriod`, `Digraph.parallelPeriodicOrbit`, `Digraph.parallelFire`, `Digraph.parallelFireCount`, `Papers.arxiv_2407_15889.isForeverPassive` |
| Proposition 2.2 (`\label{nonsink}`, lines 329–332) | `Digraph.parallelFireCount_eq_zero_of_not_isSink`, `Papers.arxiv_2407_15889.nonsink_forever_passive` |
| Lemma 2.3 (`\label{lost}`, lines 336–343) | `Papers.arxiv_2407_15889.stronglyConnected_no_forever_passive`, `stronglyConnected_fireCount_pos_of_one_lt_period`, `stronglyConnected_forall_fireCount_pos_of_sum_gt` |
| Proposition 3.1 (`\label{acyclic}`, lines 351–354) | `Digraph.IsAcyclic.parallelPeriod_eq_one`, `Papers.arxiv_2407_15889.acyclic_period_one` |
| Corollary 3.2 (`\label{path_par}`, lines 358–361) | `Papers.arxiv_2407_15889.directedPath`, `directedPath_period_one`, `orientedPath_period_one` |
| Corollary 3.3 (`\label{non-path_par}`, lines 363–366) | `Papers.arxiv_2407_15889.IsNonPathTree`, `tree_orientation_period_one`, `nonPathTree_orientation_period_one` |
| Lemma 3.4 (`\label{c=1}`, lines 371–378) | `Papers.arxiv_2407_15889.directedCycle`, `cycle_period_one_of_one_lt` |
| Theorem 3.5 (`\label{cycles}`, lines 382–393) | `Papers.arxiv_2407_15889.cycle_period_iff_dvd` |
| Lemma 3.6 (`\label{constance}`, lines 399–402) | `SimpleGraph.Connected.parallelPeriodicOrbit_eq_iff_const_fireCountWindow`, `Papers.arxiv_2407_15889.undirected_period_iff_const_fireCount` |
| Lemma 3.7 (`\label{tnot2}`, lines 406–419) | `Papers.arxiv_2407_15889.not_period_two_complete_le_four` |
| Conjecture 3.8 (`\label{conj_tourney}`, lines 423–426) | `Papers.arxiv_2407_15889.achievablePeriodsComplete`, `tauComplete`, `ConjTourney` |
| Lemma 3.9 (`\label{vertex3}`, lines 467–474) | `Papers.arxiv_2407_15889.usefulTournament`, `vertex3_max_fire` |
| Theorem 3.10 (`\label{tournaments}`, lines 478–548) | `Papers.arxiv_2407_15889.tourneyOrigMatrix`, `tourneyEchelonMatrix`, `tourneySol`, `tourneyPeriodSeq`, `usefulTournament_convergentPeriod_ge`, `usefulTournament_factorial_le_convergentPeriod`, `usefulTournament_convergentPeriod_isOmega` |
| Example 3.11 & Figure 4 (`\label{example_tournament}`, lines 550–652) | `Papers.arxiv_2407_15889.exampleTournamentK4` |
| Conjecture 3.13 (`\label{conj_bipartite}`, lines 661–664) | `Papers.arxiv_2407_15889.achievablePeriodsBipartite`, `tauBipartite`, `ConjBipartite` |
| Lemma 3.14 (`\label{vertex4}`, lines 717–724) | `Papers.arxiv_2407_15889.usefulBipartite`, `vertex4_max_fire` |
| Theorem 3.15 (`\label{bipartites}`, lines 728–810) | `Papers.arxiv_2407_15889.bipOrigMatrix`, `bipEchelonMatrix`, `bipSol`, `bipPeriodSeq`, `usefulBipartite_convergentPeriod_ge`, `usefulBipartite_factorial_le_convergentPeriod`, `usefulBipartite_convergentPeriod_isOmega` |
| Corollary 3.17 (`\label{aneqb}`, lines 816–828) | `Papers.arxiv_2407_15889.IsUsefulBipartiteUnequal`, `exists_isUsefulBipartiteUnequal`, `usefulBipartiteUnequal_factorial_le_convergentPeriod`, `usefulBipartiteUnequal_convergentPeriod_isOmega` |
| Lemma 4.1 (`\label{notall0s}`, lines 836–843) | `Papers.arxiv_2407_15889.not_atomicFiringSeq_allZeros_ge_two` |
| Lemma 4.2 & Figure 5 (`\label{length1or2}`, lines 847–905) | `Papers.arxiv_2407_15889.exists_atomicFiringSeq_len_one_or_two` |
| Lemma 4.3 (`\label{non-periodic}`, lines 909–918) | `Papers.arxiv_2407_15889.exists_firingSeqPrefix_cycle` |
| Example 4.4 (`\label{non-periodicexample}`, lines 920–1047) | `Papers.arxiv_2407_15889.exampleNonPeriodic11000` |
| Example 4.5 (lines 1052–1056) | `Papers.arxiv_2407_15889.countOnes`, `lastOneIndex`, `trailingZeros`, `exampleInvariants_1010_111000` |
| Theorem 4.6 (`\label{main_atomic}`, lines 1060–1079) | `Papers.arxiv_2407_15889.atomicGraph`, `atomicInit`, `exists_atomicFiringSeq_of_contains_one`, `hasAtomicFiringSeq_iff_of_ne_nil` |
| Example 4.7 & Figure 6 (`\label{atomicexample}`, lines 1081–1331) | `Papers.arxiv_2407_15889.exampleAtomic1010` |
| Conjecture 5.1 (`\label{limctoinfty}`, lines 1338–1341) | `Papers.arxiv_2407_15889.LimCToInftyConjecture` |
| Appendix A Lemma A1 (`\label{talways2}`, lines 1361–1374) | `Papers.arxiv_2407_15889.exists_undirected_period_two` |
