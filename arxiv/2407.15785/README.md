# Weak Freiman Isomorphisms and Sequencings of Small Sets

Lean 4 formalization of *Weak Freiman isomorphisms and sequencings of small sets* by Simone Costa and Stefano Della Fiore (`arXiv:2407.15785`).

## Source & Attribution

- **Title**: *Weak Freiman isomorphisms and sequencings of small sets*
- **Author(s)**: Simone Costa, Stefano Della Fiore
- **Copyright**: Copyright © 2026 Simone Costa, Stefano Della Fiore (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.15785v2 (`arXiv:2407.15785v2`, updated 2024-07-29); *Discrete Mathematics*, DOI: https://doi.org/10.1016/j.disc.2026.115077
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `AddCommGroup.KravitzProdIntSequencingHypothesis` (`PaperLib.GroupTheory.Sequenceable.ProductInt`) — asserts that `GrahamSubsetConjectureFor H` implies `GrahamSubsetConjectureFor (ℤ × H)` (N. Kravitz, *Rearranging small sets for distinct partial sums*, unrefereed preprint `arXiv:2407.01835`, cited in Section 3.1 of `arXiv:2407.15785` for the unflipped $F = \emptyset$ branch). Used by: `Papers.arxiv_2407_15785.isSubsetSequenceable_semidirect_int`, `Papers.arxiv_2407_15785.isSubsetSequenceable_semidirect_zmod_of_primeFactors_gt`, `Papers.arxiv_2407_15785.isSubsetSequenceable_dicyclicSemidirect_int`, `Papers.arxiv_2407_15785.isSubsetSequenceable_quaternionGroup_of_primeFactors_gt`, `Papers.arxiv_2407_15785.isSubsetSequenceable_quaternionGroup_twentyNine_witness`, `Papers.arxiv_2407_15785.isSubsetSequenceable_semidirect_zmod_seven_witness`.

## Formalization Notes

None.

## Module Architecture

- `PaperLib.GroupTheory.Sequenceable.ProductInt` (`PaperLib/GroupTheory/Sequenceable/ProductInt.lean`): Paper-independent foundation proving `Finset.isAddSubsetSequenceable_int` and `AddCommGroup.grahamSubsetConjectureFor_int` unconditionally under standard Lean axioms, defining `AddCommGroup.KravitzProdIntSequencingHypothesis`, and proving unconditional base cases and sharpness witnesses in `ℤ × H`.
- `Papers.arxiv_2407_15785.Cramer` (`Papers/arxiv-2407.15785/Cramer.lean`): Corollary of Cramer's theorem over commutative rings and maximal nonsingular block characterization over fields (Theorem 2.5).
- `Papers.arxiv_2407_15785.Defs` (`Papers/arxiv-2407.15785/Defs.lean`): Ordered and weak Freiman homomorphisms/isomorphisms (Definitions 2.1–2.2), subinterval sequencing transport, Property `(*)` (`HasSignAction`), `signCoeff`, `signLift`, `signLiftCastHom`, `dihedralGroupMulEquivSemidirect` (Remark 2.3), and semidirect `List.ofFn` formulas.
- `Papers.arxiv_2407_15785.SemidirectRectification` (`Papers/arxiv-2407.15785/SemidirectRectification.lean`): Determinant bound `abs_det_le_factorial_div_two` for `{0, 1}` matrices and semidirect rectification into characteristic zero (`exists_areFullWeakMulFreimanIso_semidirect_int`, Theorem 2.4).
- `Papers.arxiv_2407_15785.WeakFreimanSemidirect` (`Papers/arxiv-2407.15785/WeakFreimanSemidirect.lean`): Tightened weak Freiman rectification for direct products and cyclic groups (`exists_areFullWeakMulFreimanIso_prod_int`, `exists_areFullWeakAddFreimanIso_prod_int`, `exists_areFullWeakAddFreimanIso_zmod_int`, Theorem 2.6), `seqZ_finset` (Theorem 3.1), and `isAddSubsetSequenceable_zmod_of_primeFactors_gt` (Theorem 3.2).
- `Papers.arxiv_2407_15785.SemidirectZigzag` (`Papers/arxiv-2407.15785/SemidirectZigzag.lean`): Sign-action list invariants, interval sublists, and outward-zigzag ordering primitives for `ℤ ⋊[φ] H`.
- `Papers.arxiv_2407_15785.SemidirectSequencing` (`Papers/arxiv-2407.15785/SemidirectSequencing.lean`): Unconditional `F.Nonempty` sequenceability (`isSubsetSequenceable_semidirect_int_of_nonempty_flip`) and full Theorem 3.3 (`isSubsetSequenceable_semidirect_int`).
- `Papers.arxiv_2407_15785.MinkowskiBand` (`Papers/arxiv-2407.15785/MinkowskiBand.lean`): Presentation relations and universal property on `QuaternionGroup m` (Definition 3.6), `dicyclicAction`, `grahamSubsetConjectureFor_zmod_four` (Remark 3.7), and Minkowski band-compression automorphism (`exists_addEquiv_zmod_two_mul_band`, Lemma 3.8).
- `Papers.arxiv_2407_15785.DicyclicMinkowski` (`Papers/arxiv-2407.15785/DicyclicMinkowski.lean`): `(S.card - 1)`-weak Freiman reduction of `QuaternionGroup m` into `ℤ ⋊ ZMod 4` (`quaternionGroup_areWeakMulFreimanIso_semidirect`, Proposition 3.9).
- `Papers.arxiv_2407_15785.MainResults` (`Papers/arxiv-2407.15785/MainResults.lean`): Modular semidirect sequenceability, unconditional sequenceability of `Dih(ℤ)` and `DihedralGroup m`, Remark 3.7 relations and universal property, dicyclic sequenceability (`isSubsetSequenceable_quaternionGroup_of_primeFactors_gt`), and joint non-vacuity witnesses.
- `Papers.arxiv_2407_15785` (`Papers/arxiv-2407.15785.lean`): Root export module.

## Paper-to-Lean Correspondence (`main.tex`)

| Compiled source item | Lean declaration(s) |
| :--- | :--- |
| Definition 2.1 (Ordered Freiman hom/iso) | `IsOrderedMulFreimanHom`, `IsOrderedMulFreimanIso`, `AreOrderedMulFreimanIso`, `isOrderedMulFreimanIso_iff_isMulFreimanIso` |
| Definition 2.2 (Weak Freiman hom/iso) | `IsWeakMulFreimanHom`, `IsWeakMulFreimanIso`, `AreWeakMulFreimanIso`, `IsFullWeakMulFreimanHom`, `IsFullWeakMulFreimanIso`, `AreFullWeakMulFreimanIso`, `IsWeakMulFreimanIso.isSubsetSequencing_comp_of_pred_le` |
| Property `(*)` & Remark 2.3 | `HasSignAction`, `signLift`, `dihedralSignAction`, `dihedralGroupMulEquivSemidirect`, `hasSignAction_one` |
| Theorem 2.4 | `exists_areFullWeakMulFreimanIso_semidirect_int` |
| Theorem 2.5 (Corollary of Cramer's Theorem) | `inv_mulVec_cramerRhs_eq_of_mulVec_eq`, `cramer_eq_of_mulVec_eq`, `mulVec_eq_iff_cramer_of_maximal`, `exists_perm_isMaximalNonsingularSubmatrix` |
| Theorem 2.6 | `exists_areFullWeakMulFreimanIso_prod_int`, `exists_areFullWeakAddFreimanIso_prod_int`, `exists_areFullWeakAddFreimanIso_zmod_int` |
| Theorem 3.1 | `Finset.isAddSubsetSequenceable_int`, `seqZ_finset` |
| Theorem 3.2 | `isAddSubsetSequenceable_zmod_of_primeFactors_gt` |
| Theorem 3.3 | `isSubsetSequenceable_semidirect_int_of_nonempty_flip`, `isSubsetSequenceable_semidirect_int` |
| Theorem 3.4 (Sec. 3.1, $\mathbb{Z}_m \rtimes_\varphi H$) | `isSubsetSequenceable_semidirect_zmod_of_primeFactors_gt` |
| Corollary 3.5 (Sec. 3.1, $D_{2m}$ & $\mathrm{Dih}(\mathbb{Z})$) | `isSubsetSequenceable_generalizedDihedral_int`, `isSubsetSequenceable_dihedralGroup_of_primeFactors_gt` |
| Definition 3.6 | `quaternionGroup_presentation_relations`, `quaternionGroup_closure_eq_top`, `quaternionGroup_existsUnique_hom` |
| Remark 3.7 | `dicyclicAction`, `grahamSubsetConjectureFor_zmod_four`, `dicyclicSemidirect_relations`, `dicyclicSemidirect_existsUnique_hom`, `isSubsetSequenceable_dicyclicSemidirect_int_of_nonempty_flip`, `isSubsetSequenceable_dicyclicSemidirect_int` |
| Lemma 3.8 | `exists_addEquiv_zmod_two_mul_band` |
| Proposition 3.9 | `quaternionGroup_areWeakMulFreimanIso_semidirect` |
| Theorem 3.10 (Sec. 3.2, $\mathrm{Dic}_m$) | `isSubsetSequenceable_quaternionGroup_of_primeFactors_gt` |

## Verification

Verified on a frozen commit with:
- `lake build`
- `lake exe runLinter --no-build`
- `lake env .lake/build/bin/module-system 'Papers.arxiv_2407_15785'`
