# Formalization of `arXiv:2409.19076`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
of Xabier García-Martínez, Andrea Montoli, Diana Rodelo, and Tim Van der Linden, *"A comparison
between weakly protomodular and protomodular objects in unital categories"* (`arXiv:2409.19076`).

## Formalization Notes

None.

All formalizable definitions, propositions, theorems, corollaries, examples, and remarks in
`Weakly_protomodular.tex` (`arXiv:2409.19076`) formalize as
stated under standard Lean axioms without statement discrepancies.

## Source & Attribution

- **Title**: *A comparison between weakly protomodular and protomodular objects in unital categories*
- **Author(s)**: Xabier García-Martínez, Andrea Montoli, Diana Rodelo, Tim Van der Linden
- **Copyright**: Copyright © 2025 Xabier García-Martínez, Andrea Montoli, Diana Rodelo, Tim Van der Linden (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.19076 (`arXiv:2409.19076v2`); arXiv math.CT (2025), compiled from `Weakly_protomodular.tex` (publication date 2025-11-10)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All formalizable definitions, propositions, theorems, corollaries, examples, and remarks in
`Weakly_protomodular.tex` are formalized faithfully under standard
Lean axioms (with zero custom axioms and zero `sorry`s), inside `namespace Papers.arxiv_2409_19076`.
The categorical notions of Bourn unitality, strong/stably strong points, and (weakly) protomodular
objects are shared via `PaperLib.CategoryTheory.Unital.{Basic,ProtomodularObject}`, and the
algebraic notion of left loop (`LeftLoop`, bridging `LeftQuasigroup` and `MulOneClass` with
canonical instances from `Loop` and products) is shared via `PaperLib.Algebra.Loop.LeftLoop`.

## Module Structure & Source Correspondence

| Source statement | Lean module | Main Lean declarations |
|:--- |:--- |:--- |
| Theorem | `FreeUnitalMagma.lean`, `UnitalMagma.lean` | `CoprodFreeOne`, `coprodFreeOne_isColimit`, `unitalMagma_subsingleton_of_isWeaklyProtomodularObj`, `unitalMagma_isWeaklyProtomodularObj_iff_subsingleton`, `unitalMagma_isProtomodularObj_iff_subsingleton`, `unitalMagma_not_isProtomodular` |
| Left loop & LPM definitions | `LPM.lean` | `LeftPseudocancellativeMagma`, `leftLoopToLPM`, `LPMSubalgebra`, `LPMHom` |
| Proposition | `LPM.lean` | `LeftPseudocancellativeMagma.mul_left_surjective`, `LeftPseudocancellativeMagma.ldiv_left_injective`, `LeftPseudocancellativeMagma.one_ldiv`, `LeftPseudocancellativeMagma.ldiv_one_eq_id`, `LeftPseudocancellativeMagma.eq_of_ldiv_eq_one` |
| Corollary (finite LPM is a left loop) | `LPM.lean` | `finiteLPMToLeftLoop`, `lpm_ldiv_mul_cancel_of_finite` |
| Proposition (LPM from injective `\`) | `LPM.lean` | `LeftPseudocancellativeMagma.ofInjectiveLdiv`, `LeftPseudocancellativeMagma.ofInjectiveLdiv_one`, `LeftPseudocancellativeMagma.ofInjectiveLdiv_ldiv`, `LeftPseudocancellativeMagma.ofInjectiveLdiv_mul_ldiv`, `LeftPseudocancellativeMagma.ofInjectiveLdiv_mul_of_not_mem_range` |
| `LPMCat` pointed, complete, cocomplete, unital | `LPMCategory.lean` | `QuotLPM`, `LPMCat`, `LPMCat.hasZeroObject`, `LPMCat.hasLimitsOfSize`, `LPMCat.hasColimitsOfSize`, `LPMCat.isUnitalCategory` |
| Proposition | `Rewriting.lean` | `LPMTerm.isTerminating_step`, `LPMTerm.isLocallyConfluent_step`, `LPMTerm.isConfluent_step`, `LPMTerm.existsUnique_normalForm`, `FreeLPM`, `FreeLPM.existsUnique_normalForm` |
| Free-generator coproduct, tracing & chain extraction | `Coproduct.lean`, `TaggedRewriting.lean`, `DivisionChain.lean` | `CoprodFreeOneLPM`, `TagCoprodTerm`, `exists_tag_reflTransGen_gen`, `exists_ldiv_chain_of_subalgebra` |
| Theorem & Corollary | `WeaklyProtomodular.lean` | `coprodFreeOneLPM_isColimit`, `lpmCat_isWeaklyProtomodularObj_iff`, `lpmCat_isWeaklyProtomodularObj_iff_nonempty_chain`, `leftLoop_isWeaklyProtomodularObj` |
| Theorem | `WeaklyProtomodular.lean` | `lpmCat_isWeaklyProtomodularObj_subalgebra`, `lpmCat_isWeaklyProtomodularObj_of_mono` |
| Proposition & Corollary | `WeaklyProtomodular.lean` | `lpmCat_isProtomodularObj_of_ldiv_self`, `leftLoop_isProtomodularObj` |
| Example | `Examples.lean`, `Separation.lean` | `NatLPM`, `NatLPM.not_exists_ldiv_chain`, `natLPM_not_isWeaklyProtomodularObj`, `lpmCat_not_isProtomodular`, `lpmCat_not_isProtomodular_univ` |
| Example | `Examples.lean`, `Separation.lean` | `IntWProtLPM`, `IntWProtLPM.exists_ldiv_chain`, `NatLPM.toIntWProtLPM`, `NatLPM.subalgebraIso`, `intWProtLPM_isWeaklyProtomodularObj`, `intWProtLPM_not_isProtomodularObj` |
| Remark (`3`-parameter family on `ℤ`) | `Examples.lean`, `Separation.lean` | `GenIntWProtLPM`, `GenIntWProtLPM.instLeftPseudocancellativeMagma`, `GenIntWProtLPM.exists_ldiv_chain`, `genIntWProtLPM_isWeaklyProtomodularObj` |
| Example | `Examples.lean`, `Separation.lean` | `NatProtLPM`, `NatProtLPM.ldiv_self`, `NatProtLPM.not_leftLoop_witness`, `natProtLPM_isProtomodularObj`, `natProtLPM_not_leftLoop` |
| Strict inclusions in `LPMCat` | `Separation.lean` | `IsLeftLoopObj`, `leftLoopObj_ssubset_protomodularObj`, `protomodularObj_ssubset_weaklyProtomodularObj`, `leftLoopObj_ssubset_protomodularObj_univ`, `protomodularObj_ssubset_weaklyProtomodularObj_univ` |
