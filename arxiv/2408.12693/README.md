# On graphs with chromatic number and maximum degree both equal to nine (`arXiv:2408.12693v1`)

Formalization in Lean 4 (`v4.36.0`) of Rachel Galindo and Jessica McDonald, *"On graphs with chromatic number and maximum degree both equal to nine"* (`arXiv:2408.12693v1`, submitted `2024-08-22`), built on `Mathlib` and `PaperLib`'s reusable graph-theoretic infrastructure (`SimpleGraph.BorodinKostochkaConjecture`, `SimpleGraph.IsVertexCritical`, `SimpleGraph.averageDegree`, and `SimpleGraph.MozhanPartition`).

## Source & Attribution

- **Title**: *On graphs with chromatic number and maximum degree both equal to nine*
- **Author(s)**: Rachel Galindo, Jessica McDonald
- **Copyright**: Copyright © 2024 Rachel Galindo, Jessica McDonald (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.12693 (`arXiv:2408.12693v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** Conjecture `\label{BK}` (`SimpleGraph.BorodinKostochkaConjecture`, defined in `PaperLib.Combinatorics.SimpleGraph.BorodinKostochka`) and Conjecture `\label{CR conjecture}` (`SimpleGraph.CranstonRabernConjecture`, defined in `PaperLib.Combinatorics.SimpleGraph.MozhanPartition.Basic`) are standard `Prop` predicates; their equivalence to the literal clique statement (`borodinKostochkaConjecture_iff_forall_clique`) and reductions to nonexistence of finite `9`-vertex-critical graphs with `Δ = 9` are proved unconditionally in [`InfiniteFamilyAndConjectures.lean`](Papers/arxiv_2408_12693/InfiniteFamilyAndConjectures.lean).

## Formalization Notes

1. **Corollary `\label{fullcor}` (`main.tex:166-170`, `arXiv:2408.12693v1`)**:
   - Before Corollary `\label{fullcor}`, the text states that $R_4, R_5, R_7\text{–}R_9$ all contain $S$ and concludes that Theorem `\label{fullstrong}` yields Corollary `\label{fullcor}` under the hypotheses that $G$ is vertex-critical with $\chi = \Delta = 9$ and contains none of $F, R_1, S$.
   - While `R₈` and `R₉` do imply `S` (proved as `containsS_of_containsR8` and `containsS_of_containsR9` in [`ForbiddenSubstructures.lean`](Papers/arxiv_2408_12693/ForbiddenSubstructures.lean)), `R₄`, `R₅`, and `R₇` do not enforce the required degrees simultaneously on the triangles `{v₆, v₃, v₄}`, `{v₆, v₃, v₅}`, `{v₆, v₇, v₈}` of `S`. In [`ForbiddenSubstructures.lean`](Papers/arxiv_2408_12693/ForbiddenSubstructures.lean), `not_forall_containsS_of_containsR4`, `not_forall_containsS_of_containsR5`, and `not_forall_containsS_of_containsR7` construct explicit `27`-vertex simple graphs (`graph4Full` and `graph57Full`) with `χ(G) = Δ(G) = 9` containing `R₄`, `R₅`, and `R₇`, respectively, while satisfying `¬ ContainsS G`. (Whether a `9`-vertex-critical counterexample exists is equivalent to the open question of whether any `9`-vertex-critical graph with `Δ = 9` exists; the subgraph-containment derivation from Theorem `\label{fullstrong}` does not apply to `R₄, R₅, R₇`.)
   - Accordingly, [`Algorithm1AndTheorem1.lean`](Papers/arxiv_2408_12693/Algorithm1AndTheorem1.lean) formalizes the sharp repaired corollary `theorem_fullcor_repaired`, retaining `¬ ContainsR4 G`, `¬ ContainsR5 G`, and `¬ ContainsR7 G` explicitly while discharging `¬ ContainsR8 G` and `¬ ContainsR9 G` from `¬ ContainsS G`.
2. **Case 1 of Theorem `\label{fullstrong}` (`main.tex:337-385`, `arXiv:2408.12693v1`, Claim `\label{claim for conclusion adjacencies}`)**:
   - At lines 382 and 384, the proof invokes Lemma `\label{shared neighbourhoods}` assuming the fourth vertex `m ∈ V(Y_a^*)` is low, whereas Case 1 only guarantees lowness for swapped vertices (`a`, `b`, `v_i`, `b'`).
   - The statement of Theorem `\label{fullstrong}` (`theorem_fullstrong` in [`Algorithm1AndTheorem1.lean`](Papers/arxiv_2408_12693/Algorithm1AndTheorem1.lean)) holds as written: `theorem_fullstrong_case1` interchanges the roles of `m` and `b'` (placing `{v_i, b, b'}` in the `K₃` and `m` in the `E₆` when `a` swaps before `b`, and symmetrically `{v_i, b, a'}` when `b` swaps before `a`), applying `shared_neighborhoods233` solely to guaranteed low vertices.

## Module Overview

All declarations live strictly inside `namespace Papers.arxiv_2408_12693` and are exported via [`Papers/arxiv_2408_12693.lean`](Papers/arxiv_2408_12693/).

| Module | Contents & Main Theorems |
| :--- | :--- |
| [`ForbiddenSubstructures.lean`](Papers/arxiv_2408_12693/ForbiddenSubstructures.lean) | Induced odd-cycle predicate (`OnInducedOddCycle`), forbidden configurations (`F`, `R₁`–`R₁₀`, `Q`, `S`), edge-deleted subgraph containment (`k3JoinE6Minus`), implications (`R₂, R₅ → R₆`, `R₁, R₃, R₁₀ → Q`, `R₈, R₉ → S`), and `27`-vertex graphs with `χ = Δ = 9` disproving `R₄, R₅, R₇ → S` (`not_forall_containsS_of_containsR4`, `not_forall_containsS_of_containsR5`, `not_forall_containsS_of_containsR7`). |
| [`Partition233.lean`](Papers/arxiv_2408_12693/Partition233.lean) | Specialization of `SimpleGraph.MozhanPartition` to `t233 = ![2, 3, 3]` (`Partition233`, `ProperPartition233`), `χ = Δ = 9` low/high degree dichotomy (`8` vs `9`), active component classification (`K₄` or odd cycle), shared neighborhoods, and `(2, 3, 3)` swapping wrappers. |
| [`SwapSequence.lean`](Papers/arxiv_2408_12693/SwapSequence.lean) | Clique-part symmetry involution (`swapIdx`, `swapCliqueParts`), Claim `\label{special vertex is low}` (`exists_proper_partition233_of_not_containsF`), low-neighbor forcing from `R₁–R₁₀`, and non-repeating `SwapTrace` termination (`exists_maximal_swapTrace`). |
| [`Algorithm1AndTheorem1.lean`](Papers/arxiv_2408_12693/Algorithm1AndTheorem1.lean) | Algorithm 1 (`IsAlgo1Trace`, `Algo1Stops`, `exists_algo1_termination`), Cases 1 and 2 (`theorem_fullstrong_case1`, `theorem_fullstrong_case2`), Theorem `\label{fullstrong}` (`theorem_fullstrong`), and repaired Corollary `\label{fullcor}` (`theorem_fullcor_repaired`). |
| [`Algorithm2AndTheorem2.lean`](Papers/arxiv_2408_12693/Algorithm2AndTheorem2.lean) | Algorithm 2 (`IsAlgo2Trace`, `Algo2Stops`, `exists_algo2_termination`), Theorem `\label{minus4strong}` (`theorem_minus4strong`), and Corollary `\label{minus4cor}` (`theorem_minus4cor`). |
| [`Algorithm3AndTheorem3.lean`](Papers/arxiv_2408_12693/Algorithm3AndTheorem3.lean) | Algorithm 3 (`IsAlgo3Trace`, `Algo3Stops`, `exists_algo3_termination`), elimination of stopping condition `(1b)` (`algo3_not_stop_1b`), Case 2 (`algo3_case2`), Theorem `\label{minus6strong}` (`theorem_minus6strong`), and Corollary `\label{minus6cor2}` (`theorem_minus6cor2`). |
| [`HStar.lean`](Papers/arxiv_2408_12693/HStar.lean) | Explicit `97`-vertex building block `HStar`, degree counts (`15` of degree `8`, `82` of degree `9`), `Δ(HStar) = 9`, `429` edges, average degree `858 / 97 > 8.75`, `χ(HStar) = 9`, non-vertex-criticality, and `2`-coloring classification (`hstar_no_high_triangle_and_K4`). |
| [`HStarFamily.lean`](Papers/arxiv_2408_12693/HStarFamily.lean) | Tree-gluing schemes `HStarGluing` (`card_freePorts`), `GluedH`, and `InInfiniteFamilyH`, preserving `χ = Δ = 9`, `858 / 97 > 8.75` average degree, non-vertex-criticality, and cut-vertex retention of `χ = 9` for multi-copy graphs (`InInfiniteFamilyH.exists_cutVertex_compl_chromaticNumber_eq_nine`). |
| [`InfiniteFamilyAndConjectures.lean`](Papers/arxiv_2408_12693/InfiniteFamilyAndConjectures.lean) | `borodinKostochkaConjecture_iff_no_nine_vertexCritical`, `borodinKostochkaConjecture_iff_forall_clique`, `cranstonRabernConjecture_of_no_nine_vertexCritical`, `c5BlowupK3` (`Δ = 8` necessity example), complete `R₁–R₁₀, Q, S, F`-freeness of `GluedH` (`GluedH.not_containsR1`–`R10`, `GluedH.not_containsQ`, `GluedH.not_containsS`, `GluedH.not_containsF`), `inInfiniteFamilyH_properties`, and `exists_inInfiniteFamilyH_of_card_ge`. |

Supporting reusable definitions and theorems promoted to `PaperLib` (proved under standard Lean axioms):

- `PaperLib.Combinatorics.SimpleGraph.MozhanPartition.Basic`: `k3JoinE6`, `CranstonRabernConjecture`, `MozhanPartition`, `IsOptimal`, `IsProper`, and `exists_optimal_mozhanPartition`.
- `PaperLib.Combinatorics.SimpleGraph.MozhanPartition.Swapping`: `MozhanPartition.main_mozhan_lemma` and `MozhanPartition.swapping_is_optimal` / `swapping_is_proper`.
- `PaperLib.Combinatorics.SimpleGraph.MozhanPartition.Neighborhoods`: `MozhanPartition.shared_neighborhoods` and concrete witness graphs (`K₉`, `K₈`, `C₅ ∨ K₆`).
