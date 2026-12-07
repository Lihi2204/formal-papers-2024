# Hyperspaces of the Double Arrow (`arXiv:2404.13741v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Sebastián Barría**, *"Hyperspaces of the double arrow"*
(`arXiv:2404.13741v1`), verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

### 1. Section 5: Right-Slice Argument in Claim 5.2 and Proof of Proposition 5.1 (Repairable Discrepancy)

- **Source location**: `main.tex:343–366` (Proposition 5.1, Claim 5.2, `arXiv:2404.13741v1`).
- **Note**:
  1. **Unjustified first-coordinate uniqueness in `Claim 5.2` (`main.tex:348–361`)**: Proposition 5.1 (`main.tex:344`) assumes that $\pi_1|_C$ is surjective and every $\pi_2$-fiber over $X$ is a singleton ($\forall x \in X,\ (\exists a \in C,\ \pi_1(a) = x) \wedge (\exists! b \in C,\ \pi_2(b) = x)$), without assuming uniqueness of $\pi_1$-fibers. However, the proof fixes $(s, x) \in C$, defines **right slices** $U_n[s] := \{y \in X : (s, y) \in U_n\}$, asserts $\bigcap_{n \in \omega} \overline{U_n[s]} = \{x\}$ at line 360 (implicitly assuming $(s, z) \in C \implies z = x$), and deduces **Claim 5.2** (`main.tex:355–357`): for every open neighborhood $V$ of $x$, $\exists n \in \omega,\ x \in U_n[s] \subset V$.
  2. **Unlinked rectangular subcover (`main.tex:363`)**: Line 363 selects a finite subcover $\mathcal{B}_n$ of $\{B_{t,n} : t \in X\}$ from open rectangles $B_{s,n} \times B_{t,n} \subset U_n$ and concludes $x \in B_{z,n} \subset U_n[s]$ from $x \in B_{z,n}$ alone, without ensuring $s$ lies in the first factor paired with $B_{z,n}$.
- **Counterexample (standard Lean axioms)**: Under Proposition 5.1's exact hypotheses, both $\bigcap_{n \in \omega} \overline{U_n[s]} = \{x\}$ and right-slice Claim 5.2 fail in general. Take $X = \mathbb{N} \to \mathrm{Bool}$ (compact Hausdorff Cantor space), the shift map $\sigma(y)(k) = y(k + 1)$, and its graph $C = \{(\sigma(y), y) : y \in X\} \subseteq X \times X$. Here $C$ is closed in metrizable $X^2$ (hence $G_\delta$), $C \simeq_t X$, $\pi_1|_C$ is surjective, and $\pi_2|_C$ is bijective; yet for $s = x = \mathrm{const}\,\mathrm{false}$, $V = \{z : z(0) = \mathrm{false}\}$, and $y = \mathrm{true} :: \mathrm{const}\,\mathrm{false}$, $(s, y) \in C \subseteq U_n$ holds for every open approximation $(U_n)$ of $C$ while $y \notin V$ and $y \ne x$. Formalized in `Papers.arxiv_2404_13741.shiftGraph_refutes_claim52_sliceRight` and `Papers.arxiv_2404_13741.not_claim52_sliceRight_of_prop51` (`Papers/arxiv-2404.13741/Metrization.lean`).
- **Adjusted formulation (all downstream results proved verbatim)**: Proposition 5.1 (`metrizableSpace_of_isGδ_homeomorph_prod`) and Corollary 5.3 (`metrizableSpace_of_isGδ_diagonal`) hold unconditionally under their stated hypotheses by swapping to **left slices** $U_n'[a_2] := \{z \in X : (z, a_2) \in U_n\}$ (`exists_sliceLeft_subset_of_isOpen`), where $\pi_2$-fiber uniqueness enforces $\bigcap_{n \in \mathbb{N}} \overline{U_n'[a_2]} = \{s\}$, and covering the compact graph $C$ itself by finitely many open rectangles $A_{n,i} \times B_{n,i} \subseteq U_n$ (`exists_finset_open_prod_cover_of_isCompact`) so that $\bigcup_{n,i} \{A_{n,i}\}$ forms a countable base (`secondCountableTopology_of_isGδ_homeomorph_prod`). The original right-slice lemma `exists_sliceRight_subset_of_isOpen` is also formalized with the explicit additional hypothesis `(huniq : ∀ z : X, (s, z) ∈ C → z = x)`, yielding the symmetric metrization theorem `metrizableSpace_of_isGδ_homeomorph_prod_symm`.

## Source & Attribution

- **Title**: *Hyperspaces of the double arrow*
- **Author(s)**: Sebastián Barría
- **Copyright**: Copyright © 2024 Sebastián Barría (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.13741 (`arXiv:2404.13741v1`); arXiv math.GN (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes)
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

All definitions, lemmas, propositions, corollaries, claims, and theorems in `arXiv:2404.13741v1`
are formalized inside `namespace Papers.arxiv_2404_13741` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), using the shared canonical carriers below. See
`## Formalization Notes` for a repairable discrepancy in Section 5's proof of Proposition 5.1 (where literal
right-slice **Claim 5.2** is refuted under Proposition 5.1's hypotheses by
`shiftGraph_refutes_claim52_sliceRight` / `not_claim52_sliceRight_of_prop51`, while Proposition 5.1
and Corollary 5.3 are proved verbatim via the sharp left-slice repair
`exists_sliceLeft_subset_of_isOpen` and compact rectangular cover
`exists_finset_open_prod_cover_of_isCompact`):

- `TopologicalSpace.SplitInterval` (`PaperLib.Topology.Cardinal.SplitInterval`) for
  Alexandroff's split interval, with the double arrow space
  $\mathbb{A} = ({]}0, 1] \times \{0\}) \cup ([0, 1{[} \times \{1\})$ realized as its clopen
  subinterval $[\langle 0, 1 \rangle, \langle 1, 0 \rangle]$ (`DoubleArrow`).
- `TopologicalSpace.SorgenfreyLine` (`PaperLib.Topology.Order.SorgenfreyLine`) for the
  Sorgenfrey line $\mathbb{S}$ and its half-open unit interval $[0, 1[ \subseteq \mathbb{S}$
  (`SorgenfreyUnitInterval`).
- `TopologicalSpace.NonemptyCloseds`, `TopologicalSpace.NonemptyCloseds.VietorisSubspace`,
  `TopologicalSpace.FiniteSubsets`, and `TopologicalSpace.CoordSetQuotient`
  (`PaperLib.Topology.Hyperspace.VietorisCloseds`, `PaperLib.Topology.Hyperspace.Ganea`) for
  the Vietoris hyperspace $\mathrm{Exp}(X)$ and its subspaces $\mathcal{S}_c(X)$,
  $\mathcal{C}_m(X)$, and $\mathcal{F}_m(X)$.
- `TopologicalSpace.IsTopologicallyHomogeneous`
  (`PaperLib.Topology.Homeomorph.Homogeneous`) for topological homogeneity.
- `TopologicalSpace.MetrizableSpace` and `IsGδ` (`Mathlib.Topology.Metrizable.Urysohn`,
  `Mathlib.Topology.GDelta.Basic`).

## Module Map & Result Inventory

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv-2404.13741/Defs.lean` | Sections 1–4 | `IsNontrivialConvSeqTo`, `IsNontrivialConvSeq`, `nontrivialConvSeqs`, `NontrivialConvSeqHyperspace`, `NontrivialConvSeqHyperspace.ofTendsto`, `NontrivialConvSeqHyperspace.mapHomeomorph`, `IsClosedIntervalUnion`, `closedIntervalUnions`, `ClosedIntervalUnionHyperspace`, `OrderedTuple`, `OrderedPair`, `OrderedTupleRangeQuotient`, `OrderedTupleIntervalQuotient`, `DoubleArrow`, `DoubleArrow.not_metrizableSpace`, `SorgenfreyUnitInterval` |
| `Papers/arxiv-2404.13741/ConvergentSequences.lean` | Section 1 (Theorem 1.4), Section 2 | `DoubleArrow.isTopologicallyHomogeneous`, `SorgenfreyLine.isTopologicallyHomogeneous`, `SorgenfreyUnitInterval.isTopologicallyHomogeneous`, `sorgenfreyLineHomeomorphUnitInterval`, Proposition 2.1 (`exists_homeomorph_doubleArrow_image_eq`), Proposition 2.2 (`exists_homeomorph_sorgenfreyUnitInterval_image_eq`, `exists_homeomorph_sorgenfreyLine_image_eq`), Theorem 1.4 (`isTopologicallyHomogeneous_nontrivialConvSeqHyperspace_doubleArrow`), Proposition 2.3 (`isTopologicallyHomogeneous_nontrivialConvSeqHyperspace_sorgenfreyUnitInterval`, `isTopologicallyHomogeneous_nontrivialConvSeqHyperspace_sorgenfreyLine`) |
| `Papers/arxiv-2404.13741/SorgenfreyIntervals.lean` | Section 3 | Proposition 3.1 (`sorgenfreyLineOrderedPairHomeomorphC1`, `sorgenfreyUnitIntervalOrderedPairHomeomorphC1`), `sorgenfreyUnitIntervalOrderedPairHomeomorphProd`, Corollary 3.2 (`isTopologicallyHomogeneous_closedIntervalUnionHyperspace_sorgenfreyUnitInterval_one`, `isTopologicallyHomogeneous_closedIntervalUnionHyperspace_sorgenfreyLine_one`) |
| `Papers/arxiv-2404.13741/IntervalQuotients.lean` | Section 4 (lines 217–263) | Proposition 4.1 (`orderedTupleRangeQuotientHomeomorphFiniteSubsets`), Proposition 4.2 (`OrderedTuple.continuous_toClosedIntervalUnion`), Corollary 4.3 (`orderedTupleIntervalQuotientHomeomorphCm`), Remark 4.4 (`orderedTupleTwoHomeomorphIntervalQuotientOne`, `finiteSubsetsTwoHomeomorphC1`) |
| `Papers/arxiv-2404.13741/DoubleArrowStructure.lean` | Section 4 (lines 264–284) | `DoubleArrow.flipHomeomorph`, `DoubleArrow.clopenInterval`, `DoubleArrow.clopenIntervalHomeomorph`, Proposition 4.5 (`DoubleArrow.exists_clopenInterval_const_or_strictMonoOn_of_monotone`, `DoubleArrow.exists_clopenInterval_const_or_strictMonoOn`), Proposition 4.6 (`DoubleArrow.nonempty_homeomorph_pi_of_isClopen`), Lemma 4.7 (`nonempty_intervalQuotient_homeomorph_pi_of_isTopologicallyHomogeneous_cm`, `nonempty_homeomorph_pi_of_isTopologicallyHomogeneous_cm`) |
| `Papers/arxiv-2404.13741/DoubleArrowNonHomogeneous.lean` | Section 1 (Theorem 1.3), Section 4 (lines 285–337) | `not_isGδ_diagonalIntervalQuotientRange`, `exists_two_strictMonoOn_coords_of_homeomorph`, Claim 4.8 (`DoubleArrow.exists_countable_coord_eq_of_strictMonoOn_pair`), Claim 4.9 (`preimage_mk_image_tupleSomeLeLower`, `preimage_mk_image_tupleAllGeUpper`), Claim 4.10 (`infinite_nhds_update_iff_infinite_nhds`, `accPt_image_update_iff_accPt_image`), `not_nonempty_intervalQuotient_homeomorph_pi`, Theorem 1.3 (`not_isTopologicallyHomogeneous_closedIntervalUnionHyperspace_doubleArrow`) |
| `Papers/arxiv-2404.13741/Metrization.lean` | Section 5 | Right-slice Claim 5.2 with explicit `huniq` (`exists_sliceRight_subset_of_isOpen`), Cantor-shift refutation (`shiftGraph_refutes_claim52_sliceRight`, `not_claim52_sliceRight_of_prop51`), sharp left-slice repair (`exists_sliceLeft_subset_of_isOpen`, `exists_finset_open_prod_cover_of_isCompact`), Proposition 5.1 (`metrizableSpace_of_isGδ_homeomorph_prod`, `metrizableSpace_of_isGδ_homeomorph_prod_symm`), Corollary 5.3 (`metrizableSpace_of_isGδ_diagonal`) |
