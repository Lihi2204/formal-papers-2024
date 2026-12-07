# On Finite Presentability of Subsemigroups of the Monogenic Free Inverse Semigroup

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Jung Won Cho and Nik Ruškuc
- **Publication**: *Glasgow Mathematical Journal* (2024), DOI: `10.1017/s0017089524000314`
- **arXiv**: `arXiv:2404.05244v3` (`main.tex`)

## Formalization Notes

No mathematical divergences from the source preprint were required; all statements are formalized directly as stated in `arXiv:2404.05244v3`.

## Source & Attribution

- **Title**: *On Finite Presentability of Subsemigroups of the Monogenic Free Inverse Semigroup*
- **Author(s)**: Jung Won Cho, Nik Ruskuc
- **Copyright**: Copyright © 2024 Jung Won Cho, Nik Ruskuc (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.05244 (`arXiv:2404.05244`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory provides a formalization under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) of the entire paper `arXiv:2404.05244v3`, exported via
`Papers/arxiv_2404_05244.lean`. No `sorry`s, open-conjecture hypotheses, or `megatheorem` axioms
are used: all cited external theorems in semigroup and inverse-semigroup presentation theory —
including Schein's presentation and non-finite-presentability theorem for $FI_1$ (1975), Ruškuc's
large-subsemigroup theorem for finite generation and finite presentability (1998), the
Araújo–Branco–Fernandes–Gomes–Ruškuc theorem on finite-index congruences whose classes are
subsemigroups (2001), Sit and Siu's finite-generation theorem for subsemigroups of $\mathbb{N}$
(1975), and Rédei's theorem for finitely generated commutative semigroups (1965) — are proved in
standard Lean axioms.

The main theorem establishes that a finitely generated subsemigroup $S$ of the monogenic free
inverse semigroup $FI_1$ is finitely presented as a semigroup if and only if $S$ contains only
finitely many idempotents, both on Schein's integer-triple model
`InverseSemigroup.MonogenicFreeInverse` and on the universal one-generator free inverse semigroup
`FreeInverseSemigroup Unit`. As a corollary, a finitely generated inverse subsemigroup of $FI_1$
is finitely presented as a semigroup if and only if it is a finite semilattice.

## Module Structure and Source Correspondence

| Paper section | Module | Main formalized results |
|:--- |:--- |:--- |
| Section 1 (Theorem 1), Section 2 (Preliminaries), & Section 3–4 prerequisites | `PaperLib.GroupTheory.FinitelyPresentedSemigroup` (`Basic`, `Commutative`, `BandUnion`, `LargeSubsemigroup`, `FreeInverse`, `Schein`) | Semigroup presentations, elementary rewriting sequences, Tietze invariance, retracts, and Lemma 3.5 (`IsDefinedByPresentation.exists_idealComplIncl_and_lift_eq`); Rédei's theorem (`CommMonoid.isFinitelyPresented_iff_fg`, `Semigroup.isFinitelyPresented_iff_isMulFG_of_commSemigroup`) and Proposition 4.4 (`Subsemigroup.fg_multiplicative_pnat`, `Subsemigroup.isFinitelyPresented_multiplicative_pnat`); Proposition 4.3 (`Semigroup.isFinitelyPresented_of_finite_band_quotient`); Proposition 4.2 (`Subsemigroup.isMulFG_iff_fg_of_compl_finite`, `Semigroup.isFinitelyPresented_iff_subsemigroup_of_compl_finite`); partial transformations (`Semigroup.PartialTrans`), semilattices and finitely generated inverse subsemigroups (`Semigroup.IsSemilattice`, `InverseSubsemigroup.FG`), `FreeInverseSemigroup`, Schein's triple carrier (`InverseSemigroup.MonogenicFreeInverse`, `freeInverseUnitMulEquiv`, `lift_eq_lift_normalWord`), sign and incomparability predicates (`IsPositiveElem`, `IsNegativeElem`, `HasSignZero`, `AreIncomparableIdempotents`, `areIncomparableIdempotents_iff_mul_neg`), Proposition 2.1 (`isDefinedByPresentation_monogenicFreeInverse`), Lemma 3.4 (`scheinAlpha`, `scheinBeta`, parts `(i)`–`(iv)`), and Theorem 1 (`not_isFinitelyPresented_monogenicFreeInverse`, `not_isFinitelyPresented_freeInverseSemigroup`). |
| Section 3 (Infinitely many idempotents) | `Papers.arxiv_2404_05244.ForwardDirection` | Lemma 3.2 (`infinite_idempotents_tfae`); Remark 3.3 (`exists_balanced_pos_neg_of_infinite_idempotents`, `gridIdem`, `gridIdemOrderIso`, `infinite_dClass_inter_closure_pair`, `exists_incomparable_gridIdem_gt`); Lemma 3.6 (`scheinGeneratedSubsemigroup`, `lift_scheinPsi_eq_of_lift_genEval_eq`); Lemma 3.7 (`scheinSigma`, `scheinSigma_congr_of_mem_cSet`, `scheinSigma_mul_of_mem_cSet`, `scheinSigma_mul_ne_comm_of_incomparable`); and Proposition 3.1 (`not_isFinitelyPresented_of_fg_of_infinite_idempotents`, `not_isFinitelyPresented_of_fg_of_infinite_subtype_idempotents`). |
| Section 1 (Main Theorem, Corollary) & Section 4 (Finitely many idempotents) | `Papers.arxiv_2404_05244.BackwardDirection` | Positive subsemigroup `posSubsemigroup` and rays `raySubsemigroup`; Lemma 4.5 (`rayMulEquiv`, `pairwise_disjoint_raySubsemigroup`, `biUnion_raySubsemigroup_eq_posSubsemigroup`); Lemma 4.6 (`posChainSubsemigroup`, `monotone_posChainSubsemigroup`, `iUnion_posChainSubsemigroup_eq_posSubsemigroup`); Lemma 4.7 (`finite_inter_raySubsemigroup_of_fg`); Lemma 4.8 & Claim (`listProd_mem_nicePiece_of_isRayStableSet`, `nicePiece_partition_of_isRayStableSet`, `niceCon`, `isFinitelyPresented_of_isRayStableSet`); Lemma 4.9 (`isFinitelyPresented_of_le_posSubsemigroup_of_fg`); Proposition 4.1 (`isFinitelyPresented_of_fg_of_finite_idempotents`); Main Theorem (`isFinitelyPresented_subsemigroup_iff_finite_idempotents`, `isFinitelyPresented_subsemigroup_unit_iff_finite_idempotents`); Corollary (`isFinitelyPresented_inverseSubsemigroup_iff_finite_semilattice`, `isFinitelyPresented_inverseSubsemigroup_unit_iff_finite_semilattice`); and non-degenerate witnesses (`examplePosIdemSubsemigroup`, `exampleSquarePairSubsemigroup`, `exampleBoxSemilattice`). |
