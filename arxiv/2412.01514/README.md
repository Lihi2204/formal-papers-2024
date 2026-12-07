# An End Degree for Digraphs (`arXiv:2412.01514v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Matthias Hamann and Karl Heuer, *"An end degree for digraphs"*
(`arXiv:2412.01514v2`, `End-degree_arx_v2.tex`), covering every compiled definition, lemma,
proposition, theorem, example, and open problem statement in the paper under standard Lean axioms.

## Source & Attribution

- **Title**: *An End Degree for Digraphs*
- **Author(s)**: Matthias Hamann, Karl Heuer
- **Copyright**: Copyright © 2026 Matthias Hamann, Karl Heuer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.01514 (`arXiv:2412.01514v2`); DOI: https://doi.org/10.1002/jgt.70084; Journal of Graph Theory
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview of Formalized Results

All paper-specific declarations live inside `namespace Papers.arxiv_2412_01514` and are
re-exported through `Papers.arxiv_2412_01514`. Paper-independent digraph end-theory,
arborescence, and directed star-comb foundations live in `PaperLib.Combinatorics.Digraph.{Ends,OrientedTree,StarComb}`.

| Source Label (`End-degree_arx_v2.tex`) | Lean Declaration(s) | Module |
|---|---|---|
| Theorem 1.1 (`thm:main`, L223–230) | `Papers.arxiv_2412_01514.thm_main` | `ExhaustingSequences.lean` |
| Lemma 2.1 (`lem:StarComb`, L279–296) | `Papers.arxiv_2412_01514.lem_starComb`, `lem_starComb_in` (recalled from `Digraph.exists_outComb_or_subdividedOutStar`) | `StarComb.lean`, `PaperLib.Combinatorics.Digraph.StarComb` |
| Theorem 3.1 (`thm:endDeg`, L305–349) | `Papers.arxiv_2412_01514.endDeg_rays`, `endDeg_antiRays`, `inDegree_attained`, `outDegree_attained` | `EndDegree.lean` |
| Theorem 4.1 (`thm:InfRaysInfAntiRays`, L359–591) | `Papers.arxiv_2412_01514.CounterexampleVertex`, `counterexampleDigraph`, `thm_infRaysInfAntiRays` | `Counterexample.lean` |
| Problem 4.2 (`prob:ubiquity:rays+anti`, L595–597) | `Papers.arxiv_2412_01514.JointRaysAntiRaysUbiquityProblem` | `Counterexample.lean` |
| Problem 4.3 (`prob:GKR1.3`, L604–606) | `Papers.arxiv_2412_01514.DoubleRayUbiquityProblem` | `Counterexample.lean` |
| Proposition 4.4 (`prop:rays+anti=double`, L608–623) | `Papers.arxiv_2412_01514.prop_rays_anti_eq_double`, `exists_infinite_disjoint_doubleRays_of_doubleRayUbiquity` | `DoubleRayGlueing.lean` |
| Proposition 5.1 (`prop:exhaust_sequence_exist`, L638–658) | `Papers.arxiv_2412_01514.IsExhaustingSequence`, `prop_exhaust_sequence_exist` | `EndSequenceLemmas.lean` |
| Section 5 definitions (`sec:endsequence`, L660–688) | `SeparatesEnds`, `SeparatesSetFromEnds`, `strictlyDominatedRayEnds`, `dominatingVertices`, `combinedInDegree`, `exhaustingLimitInf` | `EndSequenceLemmas.lean` |
| Example 5.2 (`ex:combDegree`, L693–757) | `Papers.arxiv_2412_01514.exampleCombDegreeDigraph`, `exampleCombDegreeEnd`, `ex_combDegree` | `ExampleCombDegree.lean` |
| Lemma 5.3 (`lem:weakExh`, L761–791) | `Papers.arxiv_2412_01514.lem_weakExh`, `lem_weakExh_with_rays` | `WeakExhausting.lean` |
| Lemma 5.4 (`lem:sequence`, L796–843) | `Papers.arxiv_2412_01514.lem_sequence` | `SequenceSeparation.lean` |
| Theorem 5.5 (`thm:exhausting`, L847–984; Claims 1–2) | `Papers.arxiv_2412_01514.deltaInDegree`, `thm_exhausting`, `exists_tail_reachable_rays`, `exists_separator_step_of_weakExh` | `ExhaustingSequencesDelta.lean`, `ExhaustingSequencesUpper*.lean`, `ExhaustingSequences.lean` |
| Theorem 6.1 (`thm:EdgeDegree`, L993–999) | `Papers.arxiv_2412_01514.thm_edgeDegree_rays`, `thm_edgeDegree_antiRays`, `arcInDegree_attained`, `arcOutDegree_attained` | `EdgeDegree.lean` |
| Theorem 6.2 (`thm:ExEdgeDisj`, L1005–1021) | `Papers.arxiv_2412_01514.splitDigraph`, `thm_exEdgeDisj` | `EdgeDisjointCounterexample.lean` |

### Module Layout

- `Papers/arxiv-2412.01514.lean` — Top-level umbrella re-exporting all submodules.
- `Papers/arxiv-2412.01514/StarComb.lean` — Paper-scoped recall of Lemma 2.1 (`lem:StarComb`).
- `Papers/arxiv-2412.01514/EndDegree.lean` — Theorem 3.1 (`thm:endDeg`) and attainment of end in-/out-degree.
- `Papers/arxiv-2412.01514/Counterexample.lean` — Theorem 4.1 (`thm:InfRaysInfAntiRays`) and Problems 4.2 (`prob:ubiquity:rays+anti`), 4.3 (`prob:GKR1.3`).
- `Papers/arxiv-2412.01514/DoubleRayGlueing.lean` — Proposition 4.4 (`prop:rays+anti=double`) and double-ray ubiquity corollary.
- `Papers/arxiv-2412.01514/EndSequenceLemmas.lean` — Exhausting sequences, Proposition 5.1 (`prop:exhaust_sequence_exist`), separation predicates, `ω⁻`, `dom(ω)`, `Δ⁻(ω)`, and `K(ω)`.
- `Papers/arxiv-2412.01514/ExampleCombDegree.lean` — Example 5.2 (`ex:combDegree`, `fig:example_end-deg`).
- `Papers/arxiv-2412.01514/WeakExhaustingHelpers.lean`, `WeakExhaustingCut.lean`, `DominatingEquivalence.lean`, `WeakExhausting.lean` — Proof of Lemma 5.3 (`lem:weakExh`).
- `Papers/arxiv-2412.01514/SequenceSeparation.lean` — Proof of Lemma 5.4 (`lem:sequence`).
- `Papers/arxiv-2412.01514/ExhaustingSequencesDelta.lean`, `ExhaustingSequencesUpperHelpers.lean`, `ExhaustingSequencesUpperStep.lean`, `ExhaustingSequencesUpper.lean`, `ExhaustingSequences.lean` — Proof of Theorems 5.5 (`thm:exhausting`) and 1.1 (`thm:main`), plus joint non-vacuity witness `nonvacuity_section5_hypotheses`.
- `Papers/arxiv-2412.01514/EdgeDegree.lean` — Proof of Theorem 6.1 (`thm:EdgeDegree`) and attainment of edge-in-/out-degree.
- `Papers/arxiv-2412.01514/EdgeDisjointCounterexample.lean` — Proof of Theorem 6.2 (`thm:ExEdgeDisj`).

### Reusable `PaperLib` Modules

- `PaperLib/Combinatorics/Digraph/Ends.lean` — Digraphs, subdigraphs, rays, anti-rays, double rays, dipaths, infinite fans, ray domination, ends, in-/out-degrees, edge-in-/out-degrees, and directed Menger's theorem.
- `PaperLib/Combinatorics/Digraph/OrientedTree.lean` — Out-/in-arborescences, out-/in-combs, and subdivided infinite out-/in-stars.
- `PaperLib/Combinatorics/Digraph/StarComb.lean` — Directed Star-Comb Lemma (out- and in-versions).

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `Papers.arxiv_2412_01514.DoubleRayUbiquityProblem` (`Digraph.GutKrillReichDoubleRayUbiquityConjecture`, Problem 4.3 (`prob:GKR1.3`), Gut–Krill–Reich 2024 Problem 1.3) is passed as an explicit `Prop` hypothesis to the conditional corollary `Papers.arxiv_2412_01514.exists_infinite_disjoint_doubleRays_of_doubleRayUbiquity`.

## Formalization Notes

None.
