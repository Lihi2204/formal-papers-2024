# Static Analysis of Logic Programs via Boolean Networks (`arXiv:2407.09015v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of *Static Analysis of Logic Programs via
Boolean Networks* by Van-Giang Trinh and Belaid Benhamou (`arXiv:2407.09015v1`), proved entirely
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and
zero megatheorem axioms. Three statements in Section 3.2 (Propositions 5 and 6 and Theorem 14)
require the additional hypothesis that the program has no facts (`LogicProgram.NoFacts`), and
Theorem 9 Part 2 includes the non-emptiness guard `P.atoms.Nonempty`; see
[Formalization Notes](#formalization-notes) for compiling counterexamples, sharp repairs, and
clarifications.

## Source & Attribution

- **Title**: *Static Analysis of Logic Programs via Boolean Networks*
- **Author(s)**: Van-Giang Trinh, Belaid Benhamou
- **Copyright**: Copyright © 2024 Van-Giang Trinh, Belaid Benhamou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.09015 (`arXiv:2407.09015v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture & Upstream Libraries

All paper declarations live in `namespace Papers.arxiv_2407_09015` across the concrete module
leaves under `Papers/arxiv_2407_09015/`. The formalization builds on:

- **Mathlib**: `Mathlib.Combinatorics.Digraph.Basic` (for `SignedDigraph`),
  `Mathlib.Order.FixedPoints` (`OrderHom.lfp` for the least Herbrand model of positive programs),
  and standard finite-set/cardinality libraries (`Finset`, `Set.ncard`).
- **Cslib / CslibFrontier**: `CslibFrontier.Computability.WordRAM.ListOutput`
  (`Cslib.WordRAM.UniformComputableListInPolyTime`, `Cslib.WordRAM.Code`,
  `Cslib.WordRAM.ExecWithin.loop_count`, `Cslib.PolynomiallyBounded`) for the polynomial-time
  algorithm of Theorem 14.

| Module | Contents |
| :--- | :--- |
| `SignedDigraph.lean` | Signed digraphs, walks, simple cycles, SCCs, Lemma 8, Harary balance 2-coloring |
| `SignedCycleGraph.lean` | Canonical structure and sign invariance of single directed cycle graphs |
| `BooleanNetwork.lean` | Boolean networks, influence graphs, and first-principles proofs of Robert (1980), Remy–Ruet–Thieffry (2003), Aracena (2004, 2008), and Richard (2019) |
| `LogicProgram.lean` | Normal logic programs, reduct, stable/supported/Clark models, `dg(P)`, Theorem 1 (Fages), Definition 1 (`bnEncoding`), Theorems 2 and 3 |
| `CyclesAndStableModels.lean` | Propositions 4, 5, 6, 10, Lemma 7, Theorems 9 and 14 (structural part), and `NoFacts` counterexamples |
| `FixpointSemantics.lean` | Dung–Kanchanasut least fixpoint `lfpProgram`, Dung–Kanchanasut (1989) Thm. 4, Fages (1994) Lem. 5.3, Lemma 11, Theorems 12 and 13 |
| `PolyTimeTwoModels.lean` | 15-register Word-RAM program (`O(size²)` time) and correctness for Theorem 14 |
| `Examples.lean` | Formalizations of Examples 1–3 (Figs. 1–2) and joint non-vacuity witnesses |

## Theorem Correspondence

All Lean identifiers below are in `namespace Papers.arxiv_2407_09015`.

| Source Item (`main.tex`) | Lean Declaration(s) | Status |
| :--- | :--- | :--- |
| Theorem 1 (`theo:fages`, L215) | `LogicProgram.theorem_fages` | Faithful |
| Definition 1 (`definition:BN-encoding`, L223) | `LogicProgram.bnEncoding`, `LogicProgram.stateToInterp`, `LogicProgram.interpToState` | Faithful |
| Theorem 2 (`theorem:ig_dg`, L234) | `LogicProgram.theorem_ig_dg` | Faithful |
| Theorem 3 (`theorem:supported-fixed-point`, L261) | `LogicProgram.theorem_supported_fixed_point`, `LogicProgram.bijOn_stateToInterp_fixedPoints` | Faithful |
| Example 1 (`example:stable-supported`, L280, Fig. 1) | `example1LP`, `example1_ig_lt_dg`, `example1_supportedModels`, `example1_stableModels` | Faithful |
| Proposition 4 (`proposition:acyclic-program`, L328) | `LogicProgram.proposition_acyclic_program` | Faithful |
| Proposition 5 (`proposition:positive-cycle`, L346) | `LogicProgram.proposition_positive_cycle_of_hasNegArc`, `LogicProgram.proposition_positive_cycle_card_two`, `LogicProgram.proposition_positive_cycle_of_noNegArc`, `LogicProgram.proposition_positive_cycle_unique_empty_of_noFacts` | Repaired with `NoFacts` (see notes) |
| Proposition 6 (`proposition:negative-cycle`, L368) | `LogicProgram.proposition_negative_cycle` | Repaired with `NoFacts` (see notes) |
| Example 2 (`example:pos-neg-cycle`, L383, Fig. 2) | `example2P1`, `example2P1_hypotheses`, `example2P1_stableModels`, `example2P2`, `example2P2_hypotheses`, `example2P2_stableModels` | Faithful |
| Lemma 7 (`lemma:distinct-stable-model-positive-cycle`, L428) | `LogicProgram.lemma_distinct_stable_model_positive_cycle` | Faithful |
| Lemma 8 (`lemma:sign-definite-graph-scc`, L441) | `SignedDigraph.lemma_sign_definite_graph_scc` | Faithful |
| Theorem 9 (`theorem:no-positive-cycle`, L460) | `LogicProgram.theorem_no_positive_cycle_at_most_one`, `LogicProgram.theorem_no_positive_cycle_no_stable_model` | Faithful (Part 2 includes `P.atoms.Nonempty`; see notes) |
| Proposition 10 (`proposition:ubound-pfvs`, L496) | `LogicProgram.proposition_ubound_pfvs` | Faithful |
| Lemma 11 (`lemma:fixpoint-neg`, L526) | `LogicProgram.lfpProgram`, `LogicProgram.lemma_fixpoint_neg` | Faithful |
| Theorem 12 (`theorem:neg-model-existence`, L538) | `LogicProgram.theorem_neg_model_existence` | Faithful |
| Theorem 13 (`theorem:locally-stratified-lp`, L563) | `LogicProgram.IsLocallyStratified`, `LogicProgram.theorem_locally_stratified_lp` | Faithful |
| Theorem 14 (`theorem:one-scc-two-stable-models`, L596) | `LogicProgram.theorem_one_scc_two_stable_models`, `theorem_one_scc_two_stable_models_polytime`, `uniformComputableListInPolyTime_parityColorList` | Repaired with `NoFacts` (see notes) |
| Example 3 (`example:two-stable-models`, L627) | `example3FlatLP`, `example3LP`, `example3_hypotheses`, `example3_stableModels`, `example3_polytime_output` | Faithful |

## Formalization Notes

In Theorem 9 (`theorem:no-positive-cycle`, `main.tex:464`, `arXiv:2407.09015v1`), the authors
explicitly include the hypothesis that `P` has no fact (`LogicProgram.NoFacts`) so that every
local Boolean function `f_v` of the encoded Boolean network is non-constant whenever vertex `v`
has in-degree at least `1` in `dg(P)`. Three other results in Section 3.2 rely on the same
deduction in their proofs (`main.tex:355`, `main.tex:376`, `main.tex:610–611`), where a fact
`a ←` makes `f_a ≡ 1` constant even when `a` has incoming arcs in `dg(P)`, and therefore require
`LogicProgram.NoFacts` as an additional hypothesis. In addition, Theorem 9 Part 2 requires the
standard non-emptiness convention `P.atoms.Nonempty`:

1. **Proposition 5 (`proposition:positive-cycle`, `main.tex:346–352`, `arXiv:2407.09015v1`)**:
   The stated negative-arc branch concludes that `P` has two stable models whenever `dg(P)` is a
   positive cycle containing at least one negative arc. Without `P.NoFacts`, the 2-atom program
   `LogicProgram.posCycleFactCounterexample` (`{0 ← ~1, 1 ← ~0, 0 ←}` over `Fin 2`) has a positive 2-cycle
   dependence graph with two negative arcs, yet has only one stable model `{0}`
   (`LogicProgram.proposition_positive_cycle_counterexample_with_fact`). Adding `P.NoFacts` yields
   the sharp result (`LogicProgram.proposition_positive_cycle_of_hasNegArc`,
   `LogicProgram.proposition_positive_cycle_card_two`), and likewise yields the unique empty
   stable model in the no-negative-arc remark (`main.tex:366`,
   `LogicProgram.proposition_positive_cycle_unique_empty_of_noFacts`); uniqueness of the stable
   model in the no-negative-arc branch (`LogicProgram.proposition_positive_cycle_of_noNegArc`)
   holds even without `NoFacts`.

2. **Proposition 6 (`proposition:negative-cycle`, `main.tex:368–373`, `arXiv:2407.09015v1`)**:
   The statement concludes that `P` has no stable model whenever `dg(P)` is a negative cycle.
   Without `P.NoFacts`, the 2-atom program `LogicProgram.negCycleFactCounterexample`
   (`{0 ← ~1, 1 ← 0, 0 ←}` over `Fin 2`) has a negative 2-cycle dependence graph yet admits the
   stable model `{0, 1}` (`LogicProgram.proposition_negative_cycle_counterexample_with_fact`).
   Adding `P.NoFacts` gives the sharp theorem (`LogicProgram.proposition_negative_cycle`).

3. **Theorem 9, Part 2 (`theorem:no-positive-cycle`, `main.tex:460–465`, `arXiv:2407.09015v1`)**:
   In `LogicProgram.theorem_no_positive_cycle_no_stable_model`, we include the explicit
   non-emptiness guard `P.atoms.Nonempty` (implicitly assumed in the paper when taking a source
   strongly connected component `G*` of `dg(P)`). Without this guard, the empty program `P = ∅`
   vacuously has no positive cycle, has no facts (`P.NoFacts`), and has every atom in a rule head
   (`P.EveryAtomInHead`), yet admits `∅` as a stable model.

4. **Theorem 14 (`theorem:one-scc-two-stable-models`, `main.tex:596–602`, `arXiv:2407.09015v1`)**:
   The statement concludes that `P` has two complementary stable models computable in polynomial
   time whenever `dg(P)` is strongly connected, has at least one arc, has no negative cycle, and
   `dg⁺(P)` has no cycle. Without `P.NoFacts`, the same program `LogicProgram.posCycleFactCounterexample`
   satisfies all four graph hypotheses yet has unique stable model `{0}`, hence no pair of
   distinct stable models (`LogicProgram.theorem_one_scc_two_stable_models_counterexample_with_fact`).
   Adding `P.NoFacts` yields both the structural result
   (`LogicProgram.theorem_one_scc_two_stable_models`) and the polynomial-time Word-RAM algorithm
   (`theorem_one_scc_two_stable_models_polytime`).

5. **Convention refinements (`SignedDigraph.IsSignDefinite` and `FlatLP.size`)**:
   In `SignedDigraph.lean`, `SignedDigraph.IsSignDefinite` forbids opposite-sign parallel arcs
   between every ordered pair `(u, v)` including self-loops `u = v`, strengthening Lemma 8
   (`SignedDigraph.lemma_sign_definite_graph_scc`, `main.tex:441–444`) and matching its usage
   in Theorem 9 (`main.tex:481`) and Theorem 14 (`main.tex:608`). In `PolyTimeTwoModels.lean`,
   `FlatLP.size` is defined as `(encodeFlatLP L).length + L.numAtoms` so that the input size bound
   accounts for `L.numAtoms` even if unused atom indices are present.
