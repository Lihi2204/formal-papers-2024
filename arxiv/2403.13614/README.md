# Graph Products of Residually Finite Monoids Are Residually Finite

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Graph products of residually finite monoids are residually finite* by Jung Won Cho, Victoria Gould, Nik Ruškuc, and Dandan Yang (`arXiv:2403.13614`).

## Source & Attribution

- **Title**: *Graph products of residually finite monoids are residually finite*
- **Author(s)**: Jung Won Cho, Victoria Gould, Nik Ruškuc, and Dandan Yang
- **Copyright**: Copyright © 2024 Jung Won Cho, Victoria Gould, Nik Ruškuc, Dandan Yang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.13614 (`arXiv:2403.13614v2`); DOI: https://doi.org/10.1016/j.jalgebra.2024.07.057; Journal of Algebra
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, propositions, theorems, and corollaries of Sections 1–5 of `main.tex` (`arXiv:2403.13614`), verified unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- Graph products of monoids (`SimpleGraph.MonoidGraphProduct`), their presentations, free-product and restricted-direct-product specializations, functoriality, induced-subgraph retractions, and reduced-word normal forms are formalized on canonical shared carriers in `PaperLib.GroupTheory.Semigroup.GraphProduct`.
- Graph products of semigroups (`SimpleGraph.SemigroupGraphProduct`), indexed free products of semigroups (`Semigroup.CoprodI`), the Dandan–Gould canonical embedding into the graph product of `WithOne`-adjoined vertex monoids, and preservation/reflection of residual finiteness under `WithOne` are formalized in `PaperLib.GroupTheory.Semigroup.SemigroupGraphProduct`.
- Foata normal forms, block length, block-length behavior under right multiplication by vertex generators, the bounded-block-length transformation representation for finite graph products of finite monoids, and the main residual finiteness equivalences for graph products of monoids and semigroups are formalized in `Papers/arxiv_2403_13614/`.

## Section-to-Module Mapping

| Paper Section | Source Items | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Section 2.1–2.3 | Definitions 2.1, 2.5–2.6, 2.8; Remark 2.2; Lemmas 2.3–2.4; Theorem 2.7 | `Papers/arxiv_2403_13614/Prelims.lean` | `graphProduct_presentationEquiv`, `graphProduct_botEquivCoprodI`, `graphProduct_topEquivRestrictedProd`, `TraceMonoid`, `RightAngledArtinGroup`, `existsUnique_graphProduct_map`, `graphProduct_retract_induced`, `IsReducedForm`, `exists_isReducedForm`, `isReducedForm_shuffleEquiv_iff` |
| Section 2.4 | Definition 2.9, Definition 2.10, Remark 2.11, Definition 2.12, Theorem 2.13, $\ell^l_\Gamma$, $\ell^r_\Gamma$ | `Papers/arxiv_2403_13614/FoataNormalForm.lean` | `IsCompleteBlock`, `IsLFNF`, `IsRFNF`, `exists_isLFNF`, `isLFNF_unique`, `exists_isRFNF`, `isRFNF_unique`, `leftBlockLength`, `rightBlockLength` |
| Section 3 (Prop. 3.1 – Def. 3.3) | Proposition 3.1, Theorem 3.2, Definition 3.3 | `Papers/arxiv_2403_13614/BlockLength.lean` | `leftBlockLength_le_of_completeBlocks`, `leftBlockLength_eq_rightBlockLength`, `leftBlockLength_eq_sInf_completeBlocks`, `blockLength`, `wordBlockLength` |
| Section 3 (Lem. 3.4 – Cor. 3.8) | Lemmas 3.4–3.7, Corollary 3.8 | `Papers/arxiv_2403_13614/BlockLengthMul.lean` | `isReducedWord_eraseIdx_of_adj_suffix`, `isLFNF_eraseIdx_block`, `isLFNF_replace_block`, `blockLength_mul_of_eq_succ_iff`, `blockLength_mul_of_eq_pred_iff`, `blockLength_mul_of_eq_self`, `blockLength_mul_of_le_iff_of_ne_one` |
| Section 4 | Definition 4.1, Lemmas 4.2–4.3, Propositions 4.4–4.5 | `Papers/arxiv_2403_13614/FiniteCase.lean` | `RightMonoidAction`, `BoundedBlockLength`, `vertexBlockAct`, `vertexBlockAct_comm_of_adj`, `graphProductBlockHom`, `isResiduallyFinite_monoidGraphProduct_of_finite` |
| Sections 1 & 5 | Section 1 Theorem, Theorem 5.1, Corollary 5.2, Definition 5.3, Corollary 5.4, Corollary 5.5 | `Papers/arxiv_2403_13614/Main.lean` | `isResiduallyFinite_monoidGraphProduct_iff`, `isResiduallyFinite_monoidCoprodI_iff`, `isResiduallyFinite_restrictedProd_iff`, `isResiduallyFinite_semigroupGraphProduct_iff`, `isResiduallyFinite_semigroupCoprodI_iff`, `exists_nontrivial_noncomm_residuallyFinite_monoidGraphProduct` |
