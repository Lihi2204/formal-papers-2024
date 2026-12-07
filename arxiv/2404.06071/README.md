# Subfitness in Distributive (Semi)lattices (`arXiv:2404.06071`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Subfitness in distributive (semi)lattices* by Guram Bezhanishvili, James Madden, M. Andrew Moshier, Marcus Tressl, and Joanne Walters-Wayland (`subfit.tex`).

## Source & Attribution

- **Title**: *Subfitness in distributive (semi)lattices*
- **Author(s)**: Guram Bezhanishvili, James Madden, M. Andrew Moshier, Marcus Tressl, Joanne Walters-Wayland
- **Copyright**: Copyright © 2025 Guram Bezhanishvili, James Madden, M. Andrew Moshier, Marcus Tressl, Joanne Walters-Wayland (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.06071 (`arXiv:2404.06071v2`); DOI: https://doi.org/10.1007/s00233-025-10506-5; *Semigroup Forum* (Springer)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, theorems, corollaries, examples, and counterexamples in `subfit.tex` (Sections 1–5) are formalized and proved in Lean 4 under standard Lean axioms.

## Module Architecture

### Paper Modules (`Papers.arxiv_2404_06071`)

- [`Papers/arxiv_2404_06071/DirectedLattices.lean`](Papers/arxiv_2404_06071/DirectedLattices.lean):
  - **Section 1** (`subfit.tex:279–350`): Pierce semigroup subfitness (`Semigroup.IsSubfitWith`), join- and meet-subfit elements (`Order.IsJoinSubfitElem`, `Order.IsMeetSubfitElem`), locally closed characterization of join-subfit topologies (`TopologicalSpace.Opens.isJoinSubfit_iff_forall_isLocallyClosed`), decomposition $T_1 \iff T_D \wedge \text{join-subfit}$ (`TopologicalSpace.t1Space_iff_isTDSpace_and_isJoinSubfit_opens`), Simmons's radical-ideal frame characterization of Jacobson rings (`Ideal.RadicalIdeal.isJoinSubfit_iff_isJacobsonRing`), and maximal-spectrum functoriality for finitely generated algebras over Jacobson rings (`Ideal.RadicalIdeal.isJoinSubfit_and_comap_maximalSpectrum_of_finiteType`).
  - **Section 2** (Theorem 2.1, Corollary 2.4): constructive unit-join reduction (`Order.isJoinSubfit_of_sup_eq_top`), idealness of join-subfit elements in any bounded distributive lattice (`Order.isIdeal_setOf_isJoinSubfitElem_of_boundedOrder`) and in any frame (`Order.Frame.isIdeal_setOf_isJoinSubfitElem`).
- [`Papers/arxiv_2404_06071/SemilatticeCounterexample.lean`](Papers/arxiv_2404_06071/SemilatticeCounterexample.lean):
  - **Section 3** (Claims 1–6): construction of the bounded distributive meet-semilattice $A \subseteq \mathcal{P}(\mathbb{N})$ (`Order.SubfitCounterexample.MeetSemilatticeA`), proof that ${\uparrow}a$ and ${\uparrow}b$ are meet-subfit (`isMeetSubfitElem_elemA`, `isMeetSubfitElem_elemB`) while $a \wedge b = \varnothing$ is not (`not_isMeetSubfit_meetSemilatticeA`), and order-dual negative solution to Madden's BLAST 2022 question (`Order.exists_bounded_isDistribSup_not_isIdeal_isJoinSubfitElem`).
- [`Papers/arxiv_2404_06071/DistributiveEnvelope.lean`](Papers/arxiv_2404_06071/DistributiveEnvelope.lean):
  - **Section 4** (Proposition 4.1, Theorem 4.2, Remark 4.3): subfit-preserving bounded join-semilattice extensions (`BoundedSubsemilatticeSup.isJoinSubfit_iff_of_finset_isGLB`), invariance of join-subfitness under passing to the distributive lattice envelope generated inside the Bruns–Lakser injective hull (`Order.isJoinSubfit_iff_closure_range_eta`, `SemilatSupCat.isJoinSubfit_iff_closure_range_of_isEssentialMono`), and non-commutation with principal downsets on Section 3's counterexample (`isEmpty_distribEnvelope_Iic_dualElemA_orderIso`).
- [`Papers/arxiv_2404_06071/SemialgebraicLojasiewicz.lean`](Papers/arxiv_2404_06071/SemialgebraicLojasiewicz.lean):
  - **Section 5** (`subfit.tex:979–987`): ring $R$ of continuous semialgebraic functions on $\mathbb{R}^n$ (`ContinuousMap.semialgebraicSubring`, `ContinuousMap.semialgebraicEuclideanSubring`), sum-of-squares principal radical reduction $(f_1, \dots, f_k) \rightsquigarrow (f_1^2 + \dots + f_k^2)$ via $f_i^3 / \sum_j f_j^2$ (`ContinuousMap.radical_span_range_eq_radical_span_sum_sq`), global Łojasiewicz divisibility (`ContinuousMap.exists_pos_pow_eq_mul_of_setOf_eq_zero_subset`), and maximal evaluation ideals (`ContinuousMap.exists_semialgebraicPointPrime_of_mem_notMem`).
- [`Papers/arxiv_2404_06071/TopologicalSubfit.lean`](Papers/arxiv_2404_06071/TopologicalSubfit.lean):
  - **Section 5** (Remark 5.1, Proposition 5.2, Corollary 5.3): compactly based spaces (`TopologicalSpace.IsCompactlyBasedSpace`), closed points and compactness (`TopologicalSpace.compactSpace_iff_compactSpace_closedPoints_and_forall_isClosed`), patch topology (`TopologicalSpace.patchTopology`, `TopologicalSpace.patchTopology_eq_constructibleTopology`), patch-density characterization of join-subfitness of $\mathring{\mathcal{K}}(X)$ (`TopologicalSpace.isJoinSubfit_compactOpens_iff_dense_closedPoints`), and regular-openness characterization of meet-subfitness for spectral spaces (`TopologicalSpace.isMeetSubfit_compactOpens_iff_forall_isRegularOpen_via_inverse`, `TopologicalSpace.isMeetSubfit_compactOpens_iff_forall_isRegularOpen`).
- [`Papers/arxiv_2404_06071/TopologicalPerspective.lean`](Papers/arxiv_2404_06071/TopologicalPerspective.lean):
  - **Section 5** (`subfit.tex:962–1023`): Yosida-frame equivalence (`TopologicalSpace.isJoinSubfit_compactOpens_iff_isYosidaFrame_opens`), prime spectrum of $C(T, \mathbb{R})$ (`PrimeSpectrum.isJoinSubfit_compactOpens_continuousMap_iff_isPSpace`, `PrimeSpectrum.isJoinSubfit_compactOpens_continuousMap_iff_isVonNeumannRegular`), prime spectrum of continuous semialgebraic functions (`ContinuousMap.isJoinSubfit_compactOpens_primeSpectrum_semialgebraic`), and topological proof of Theorem 2.1 via property `(*)` (`TopologicalSpace.dense_patchTopology_closedPoints_sup`, `Order.isIdeal_setOf_isJoinSubfitElem_of_boundedOrder_via_gratzerStone`).
- [`Papers/arxiv_2404_06071/TopologicalCounterexampleAux.lean`](Papers/arxiv_2404_06071/TopologicalCounterexampleAux.lean) & [`Papers/arxiv_2404_06071/TopologicalCounterexample.lean`](Papers/arxiv_2404_06071/TopologicalCounterexample.lean):
  - **Section 5** (`subfit.tex:1027–1081`): auxiliary spectral space $Y$ (`Topology.SubfitCounterexample.AuxPointY`), compactly based subspace $X = Y \setminus \{\omega\}$ (`Topology.SubfitCounterexample.CounterexampleSpaceX`), order isomorphism $\mathring{\mathcal{K}}(X) \cong A^{\mathrm{op}}$ (`compactOpensOrderIsoJoinSemilatticeDual`), patch-density obstruction $\{z\} = (P \cup \{z\}) \setminus (P \cup \{x\})$ (`not_dense_patchTopology_closedPoints`), and compact open cover $X = V \cup W$ by two join-subfit pieces (`Topology.exists_compact_t0_prespectral_not_isJoinSubfit_compactOpens_cover`).

### Supporting Library Modules (`PaperLib.Order.Semilattice`)

- [`PaperLib/Order/Semilattice/Subfit.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Order/Semilattice/Subfit.lean): Pierce semigroup subfitness (`Semigroup.IsSubfitWith`), join- and meet-subfitness in bounded semilattices (`Order.IsJoinSubfit`, `Order.IsMeetSubfit`), join- and meet-subfit elements (`Order.IsJoinSubfitElem`, `Order.IsMeetSubfitElem`), ideal subfitness (`Order.IsIdeallySubfit`), and Yosida frames (`Order.IsYosidaFrame`).
- [`PaperLib/Order/Semilattice/Distributive.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Order/Semilattice/Distributive.lean): Riesz distributive semilattices (`Order.IsDistribSup`, `Order.IsDistribInf`), prime filters, and Grätzer–Stone topological representation (`Order.GratzerStoneSpace`, `Order.gratzerStoneCompactOpensIso`).
- [`PaperLib/Order/Semilattice/InjectiveHull.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Order/Semilattice/InjectiveHull.lean): admissible infima (`Order.IsAdmissibleInf`), weak join-distributivity (`Order.IsWeaklyDistribSup`), Bruns–Lakser injective hull of join-semilattices (`Order.SupInjectiveHull`), and distributive lattice envelope (`Order.DistribEnvelope`).
