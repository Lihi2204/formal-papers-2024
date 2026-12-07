# The Polymatroid Representation of a Greedoid, and Associated Galois Connections (`arXiv:2411.15363`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Robert P. Streit** and **Vijay K. Garg**, *The Polymatroid Representation of a Greedoid, and Associated Galois Connections* (`arXiv:2411.15363`).

## Scope & Verification Summary

- **Axioms**: Every theorem, lemma, proposition, corollary, example, and counterexample is verified with zero `sorry`s strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external `megatheorem` axioms.
- **Standing convention**: Following the paper's standing assumption (`main.tex:508`), loop-free statements (`mr:gc`, `prop:unique-max`, `prop:gr-is-rep`, `mr:strong-pm-greedoid`, `cor:strong-pm`, and the distributive supermatroid proposition) take normality (`G.IsNormal`, no loops) explicitly; Main Result 1 (`mr:lp-greedy=>pm-greedoid`), the Forking Lemmas, and the Appendix A–D results hold without requiring normality.
- **Errata**: Two minor discrepancies in compiled statements (`prop:amplified-forking` and condition (4) of `mr:strong-pm-greedoid`) are documented in [Formalization Notes](#formalization-notes) with formal counterexamples and sharp repairs, and all downstream results are proved in full.

## Module Map

### Shared Library Foundations (`PaperLib/Combinatorics/Greedoid/`)

| Module | Contents |
|---|---|
| `PaperLib/Combinatorics/Greedoid/Language.lean` | Language-based greedoids (`Greedoid.LanguageGreedoid`), feasible supports, rank & basis rank, continuations, loops/normality, rank & kernel closure, partial alphabets, contraction minors, flat equivalence, interval & local poset properties |
| `PaperLib/Combinatorics/Greedoid/FlatLattice.lean` | Flat quotient `G.Flat`, graded partial order & bounded order, flat continuations/supports/minors/quotients, lattice of flats `hI.flatLattice` for interval greedoids, upper semimodularity (`IsUpperModularLattice`), order isomorphism with flat supports, and cover-preserving order-embedding join preservation (Wild 1993) |

### Paper Modules (`Papers/arxiv_2411_15363/`)

| Module | Contents |
|---|---|
| `Papers/arxiv_2411_15363.lean` | Umbrella module exporting all paper modules |
| `Papers/arxiv_2411_15363/Defs.lean` | Polymatroid span `polymatroidSpan` and closed-set lattice `PolymatroidCloseds`, Davey–Priestley adjoint criterion (`lem:gc-join`), aligned representations, optimism & strong optimism, greedy words & strong exchange, greedy representation `ρ̈`, greatest representation `ρ^∨`, strong polymatroid greedoids, distributive supermatroids |
| `Papers/arxiv_2411_15363/AlignmentOptimism.lean` | Appendix C (`prop:int`, `lem:std`, `prop:representation->local-poset`), integral representations are aligned (`lem:pa-rank`, `prop:int->aligned`), optimism from aligned representations (`thm:pm->optimism`), `lem:inner-forking`, `lem:forking`, repaired `prop:amplified-forking` + literal counterexample, and `prop:strong-opt` / strong optimism |
| `Papers/arxiv_2411_15363/GreedyTheory.lean` | Korte–Lovász linear greedy characterization (`thm:greedy`), strong exchange implies optimism (Appendix A, `prop:strong-exchange=>optimism`), contraction-minor closure of strong exchange & greediness (Appendix D), and contraction-minor basis rank (`prop:bf`, `cor:bf-eq`) |
| `Papers/arxiv_2411_15363/GreedyRep.lean` | `prop:greedy-aligned-rep`, `lem:opt-min-floor`, `lem:floor-psi-min-lattice`, `lem:big-stick` (parts 1–4), `prop:gr-monotonicity`, floor-step lemma (`main.tex:2059`), `lem:key-lemma`, and **Main Result 1** (`mr:lp-greedy=>pm-greedoid` / `thm:lp-greedy=>pm-greedoid`) |
| `Papers/arxiv_2411_15363/GaloisStrong.lean` | **Main Result 2** (`mr:gc`), `prop:unique-max`, `prop:gr-is-rep`, **Main Result 3** (`mr:strong-pm-greedoid`), `cor:strong-pm`, and optimistic distributive supermatroids (`main.tex:2536`) |
| `Papers/arxiv_2411_15363/Examples.lean` | Undirected branching greedoids & vertex-coverage representations (`ex:undirected-branching-greedoid`, `ex:ubg-rep`) over `SimpleGraph`, Figure 2 non-degenerate witness (`fig2Graph`, `fig2Greedoid`), Figure 6 5-cycle counterexample (`cycle5Graph`, `cycle5Greedoid`), and the counterexample for literal condition (4) of Main Result 3 |
| `Papers/arxiv_2411_15363/CounterexampleBase.lean` | Graphic matroid rank `graphRank` on the 9-vertex Appendix B graph, truncated polymatroid rank `cexF'`, cycle/triangle rank bounds, and integral-polymatroid greedoid construction |
| `Papers/arxiv_2411_15363/Counterexample.lean` | Appendix B construction (`counterexampleGreedoid`), Claims 1–3 (greedoid, local poset, optimistic), and Proposition (`exists_optimistic_localPoset_no_alignedRep`) |

## Paper-to-Lean Correspondence

All paper declarations live in `namespace Papers.arxiv_2411_15363`.

| Paper Reference | Lean Declaration | Module |
|---|---|---|
| Main Result 1 (`mr:lp-greedy=>pm-greedoid`, `thm:lp-greedy=>pm-greedoid`) | `exists_isAlignedRep_of_isLocalPoset_of_greedyOptimal`, `isAlignedRep_greedyRep` | `GreedyRep.lean` |
| Main Result 2 (`mr:gc`) | `isAligned_iff_galoisConnection`, `isAligned_galoisConnection` | `GaloisStrong.lean` |
| Main Result 3 (`mr:strong-pm-greedoid`) | `strongPolymatroidGreedoid_tfae` (+ `mainResult3_cond4_literal_counterexample`) | `GaloisStrong.lean`, `Examples.lean` |
| Lemma `lem:gc-join` | `galoisConnection_lower_iff_map_sup`, `galoisConnection_upper_iff_map_inf` | `Defs.lean` |
| Examples `ex:undirected-branching-greedoid`, `ex:ubg-rep` | `undirectedBranchingGreedoid`, `ubgCoverageRank_isIntegralRep`, `ubgCoverageRank_isAlignedRep` | `Examples.lean` |
| Prop. `prop:representation->local-poset` & App. C (`prop:int`, `lem:std`) | `isLocalPoset_of_isPolymatroidRep`, `isInterval_of_isPolymatroidRep`, `card_le_rho_of_subset_feasible`, `rho_eq_card_iff_feasible` | `AlignmentOptimism.lean` |
| Lemma `lem:pa-rank`, Prop. `prop:int->aligned` | `integralRep_eq_rank_of_isPartialAlphabet`, `isAligned_of_isIntegralRep`, `isAlignedRep_of_isIntegralRep` | `AlignmentOptimism.lean` |
| Theorem `thm:pm->optimism` | `isOptimistic_of_isAlignedRep` | `AlignmentOptimism.lean` |
| Lemmas `lem:inner-forking`, `lem:forking` | `inner_forking`, `forking_lemma` | `AlignmentOptimism.lean` |
| Prop. `prop:amplified-forking` | `amplified_forking_lemma` (+ `amplified_forking_literal_counterexample`) | `AlignmentOptimism.lean` |
| Prop. `prop:strong-opt` | `exists_suffix_mem_of_notMem_flatKappa`, `isStronglyOptimistic_of_isInterval_of_isOptimistic` | `AlignmentOptimism.lean` |
| Theorem `thm:greedy` | `greedyOptimal_iff_basisRank_matroid_and_closed`, `greedyOptimal_iff_hasStrongExchange` | `GreedyTheory.lean` |
| Prop. `prop:greedy-aligned-rep` | `greedyRep_toFinset`, `mem_cont_iff_marginalReturn_greedyRep_eq_one`, `marginalReturn_greedyRep_eq_zero_or_ge_one` | `GreedyRep.lean` |
| Prop. `prop:bf`, Cor. `cor:bf-eq` | `minorBasisRank_eq_contract_basisRank`, `minorBasisRank_cast_eq_contractSetFn`, `flatRank_add_minorBasisRank`, `minorBasisRank_eq_sub_flatRank` | `GreedyTheory.lean` |
| Lemmas `lem:opt-min-floor`, `lem:floor-psi-min-lattice` | `floor_greedyRep_eq_basisRank`, `flatRank_add_minorBasisRank_submodular`, `floor_psiFn_min_closed_inf_sup` | `GreedyRep.lean` |
| Lemma `lem:big-stick` (1–4) | `greedyRep_optimal_unique`, `greedyRepOptFlat_mono`, `disjoint_flatCont_greedyRepOptFlat`, `exists_quot_cons_of_greedyRepOptFlat_lt` | `GreedyRep.lean` |
| Prop. `prop:gr-monotonicity` | `monotone_greedyRep` | `GreedyRep.lean` |
| Lemma (`main.tex:2059`) | `flatRank_add_minorBasisRank_insert_eq_succ_of_lt` | `GreedyRep.lean` |
| Lemma `lem:key-lemma` | `flatRank_sub_le_of_subset` | `GreedyRep.lean` |
| Prop. `prop:unique-max` | `greatestRep_isAlignedRep_of_isStrong`, `le_greatestRep_of_isAlignedRep`, `unique_max_alignedRep` | `GaloisStrong.lean` |
| Prop. `prop:gr-is-rep` | `isPolymatroidRep_greatestRep`, `isIntegralRep_greatestRep` | `GaloisStrong.lean` |
| Cor. `cor:strong-pm` | `isStrongPolymatroidGreedoid_iff` | `GaloisStrong.lean` |
| Prop. (Distributive Supermatroids, `main.tex:2536`) | `isInterval_of_isDistributiveSupermatroid`, `flatSupportsClosedUnderInter_of_isDistributiveSupermatroid`, `isStrongPolymatroidGreedoid_of_isDistributiveSupermatroid` | `GaloisStrong.lean` |
| Figure 2 & Figure 6 Examples | `fig2Greedoid_isStrongPolymatroidGreedoid`, `fig2Greedoid_greedyOptimal`, `cycle5Greedoid_not_flatSupportsClosedUnderInter`, `cycle5Greedoid_not_isStrong` | `Examples.lean` |
| App. A Prop. `prop:strong-exchange=>optimism` | `isOptimistic_of_hasStrongExchange`, `isOptimistic_of_greedyOptimal` | `GreedyTheory.lean` |
| App. B Claims 1–3 & Prop. | `counterexampleGreedoid`, `counterexampleGreedoid_isLocalPoset`, `counterexampleGreedoid_isOptimistic`, `counterexampleGreedoid_not_isAlignedRep`, `exists_optimistic_localPoset_no_alignedRep` | `Counterexample.lean` |
| App. D Prop. (`main.tex:3010`) | `hasStrongExchange_flatMinor`, `greedyOptimal_flatMinor` | `GreedyTheory.lean` |

## Source & Attribution

- **Title**: *The Polymatroid Representation of a Greedoid, and Associated Galois Connections*
- **Author(s)**: Robert P. Streit, Vijay K. Garg
- **Copyright**: Copyright © 2026 Robert P. Streit, Vijay K. Garg (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.15363 (`arXiv:2411.15363v4`); arXiv math.CO
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

This file records two minor discrepancies identified in the compiled LaTeX source of Robert P. Streit and Vijay K. Garg, *The Polymatroid Representation of a Greedoid, and Associated Galois Connections* (`arXiv:2411.15363`). Both are repairable without affecting any downstream theorem; formal counterexamples to the literal statements and proofs of the repaired statements are verified under standard Lean axioms.

### 1. Quotient Denominator in the Amplified Forking Lemma (`prop:amplified-forking`)

- **Location**: `main.tex:1278–1281` (`\begin{proposition}[Amplified Forking Lemma]\label{prop:amplified-forking}`).
- **Discrepancy**: The compiled proposition states that for any interval greedoid $\Lambda$, any two flats $F, F'$, and any $\alpha \in F / (F \sqcap F')$, there exists a subword $\alpha'$ of $\alpha$ with $\alpha' \in (F \sqcup F') / F$. When $F \sqsubset F'$ and $\alpha = \varepsilon$ (the empty word), the only subword of $\alpha$ is $\varepsilon$, which has length $0$, whereas every word in $(F \sqcup F') / F = F' / F$ has length $r(F') - r(F) > 0$.
- **Formal counterexample**: `Papers.arxiv_2411_15363.amplified_forking_literal_counterexample` (`Papers/arxiv_2411_15363/AlignmentOptimism.lean`) constructs the 1-element free greedoid on `Fin 1` with $F = \bot$, $F' = \top$, and $s = []$, proving that $s \in F / (F \sqcap F')$ while no sublist of $s$ belongs to $(F \sqcup F') / F$.
- **Repair**: Replace $(F \sqcup F') / F$ by $(F \sqcup F') / F'$. This matches the paper's own proof (`main.tex:1282–1303`) and every downstream application (Lemma `lem:big-stick`, `main.tex:1901, 1917, 1941`), and is formalized as `Papers.arxiv_2411_15363.amplified_forking_lemma` (`Papers/arxiv_2411_15363/AlignmentOptimism.lean`).

### 2. Polymatroid Hypothesis in Condition (4) of Main Result 3 (`mr:strong-pm-greedoid`)

- **Location**: `main.tex:143–153` (`\begin{mresult}\label{mr:strong-pm-greedoid}`, item 4) and proof `main.tex:2486–2493`.
- **Discrepancy**: Condition (4) states $\mathscr{L}(\Lambda) \cong \mathscr{L}(\accentset{\vee}{\rho})$ ("the $\accentset{\vee}{\rho}$-closed sets are isomorphic to the flats of $\Lambda$"), and the proof of $(4) \implies (5)$ infers that the flat supports form a Moore family (closed under intersection) because $\mathscr{L}(\accentset{\vee}{\rho})$ is a Moore family. However, $\mathscr{L}(\rho)$ is guaranteed to be a Moore family (the closed sets of a closure operator) only when $\rho$ is a polymatroid rank function (`IsPolymatroidFn ρ`). If one interprets $\mathscr{L}(\accentset{\vee}{\rho})$ literally as the poset `RawSpanFixed (greatestRep G)` of fixed points of the raw span map $\sigma_{\accentset{\vee}{\rho}}(X) = \{y \in \Sigma \mid \accentset{\vee}{\rho}(X \cup \{y\}) = \accentset{\vee}{\rho}(X)\}$ without requiring $\accentset{\vee}{\rho}$ to be submodular, then $\mathscr{L}(\Lambda) \cong \mathrm{RawSpanFixed}(\accentset{\vee}{\rho})$ holds for **every** normal interval greedoid (`Papers.arxiv_2411_15363.flatOrderIsoRawSpanFixed_greatestRep`), regardless of whether flat supports are closed under intersection.
- **Formal counterexample**: `Papers.arxiv_2411_15363.mainResult3_cond4_literal_counterexample` (`Papers/arxiv_2411_15363/Examples.lean`), using the 5-cycle undirected branching greedoid `cycle5Greedoid` from Figure 6 (`main.tex:2507–2519`), proves that `cycle5Greedoid` is normal, interval, and optimistic with `Nonempty (cycle5Greedoid.Flat ≃o RawSpanFixed (greatestRep cycle5Greedoid))`, while `¬ FlatSupportsClosedUnderInter cycle5Greedoid`, `¬ IsStrongPolymatroidGreedoid cycle5Greedoid`, and `¬ IsPolymatroidFn (greatestRep cycle5Greedoid)` (`cycle5Greedoid_greatestRep_not_submodular`, exhibiting $3 + 3 < 4 + 3$).
- **Repair**: Condition (4) requires that $\accentset{\vee}{\rho}$ be a polymatroid rank function (`hρ : IsPolymatroidFn (greatestRep G)`) and `Nonempty (G.Flat ≃o PolymatroidCloseds (greatestRep G) hρ)`. Under this formulation, all five conditions of Main Result 3 are equivalent (`Papers.arxiv_2411_15363.strongPolymatroidGreedoid_tfae`, `Papers/arxiv_2411_15363/GaloisStrong.lean`).
