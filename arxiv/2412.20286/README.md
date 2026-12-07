# Formalization of *Revisiting Hugo Volger's paper "Über die Existenz der freien Algebren"* (`arXiv:2412.20286v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of the mathematical definitions, lemmas, propositions, theorems, corollaries, and computational remark in Matías Menni and Walter Tholen, *Revisiting Hugo Volger's paper "Über die Existenz der freien Algebren"* (`arXiv:2412.20286v2`), checked in Lean 4 (`v4.36.0`) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms or conjectures.

## Source & Attribution

- **Title**: *Revisiting Hugo Volger's paper Uber die Existenz der freien Algebren*
- **Author(s)**: Matias Menni, Walter Tholen
- **Copyright**: Copyright © 2026 Matias Menni, Walter Tholen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.20286 (`arXiv:2412.20286v2`); arXiv math.CT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Modules

All declarations live strictly in `namespace Papers.arxiv_2412_20286` and are exported through [`Papers/arxiv_2412_20286.lean`](Papers/arxiv_2412_20286/):

- [`WeaklyCofiltered.lean`](Papers/arxiv_2412_20286/WeaklyCofiltered.lean): Section 2 generalizations (`Volger_March_2026.tex:216–462`), covering coproduct--coequalizer presentation of colimits (`PropColimits`), reachability and span relations on categories (`ObjReachRel`, `ObjSpanRel`, `CorForLem2.2`, `LemTheSameEquivRel`, `Lem2.2`), weakly cofiltered categories (`IsWeaklyCofiltered`, `RemOnTransitivity`, `PropLem3.2`), and the Weak Pullback Condition `(WPC)` (`HasWeakPullbackCondition`, `LemWPC`, `Lemma5WPCnew`).
- [`KanColimits.lean`](Papers/arxiv_2412_20286/KanColimits.lean): Pointwise left Kan extensions (`Lemma1`), span characterization of `Type`-valued colimits (`Lemma2`), commutation of `Type`-valued colimits with binary and `I`-indexed products under span transitivity (`Lemma3`), and André's finality lemma (`Lemma4`).
- [`WeakPullbacks.lean`](Papers/arxiv_2412_20286/WeakPullbacks.lean): Pullback/WPC characterizations of span transitivity (`Lemma5`, plus the forward span-transitivity consequence of `PropLem3.2` and `RemOnTransitivity`), Howlett--Schumacher's `I`-indexed finality lemma (`HSLemma4`), and `< r`-product preservation for `Lan_F D(d, G(-))` (`VolgerTheorem+`), reusing `CategoryTheory.Functor.PreservesWeakPullbacks`.
- [`HowlettSchumacher.lean`](Papers/arxiv_2412_20286/HowlettSchumacher.lean): Fubini product-colimit commutation in cocomplete categories where `C ⨯ (-)` preserves small colimits (`HSLemma3`), and finite-product preservation by left Kan extensions without product preservation on `F` (`HSTheorem`).
- [`SmallSets.lean`](Papers/arxiv_2412_20286/SmallSets.lean): Canonical skeletal small category `SmallSetsSkeleton r` (`S_r`) of sets of cardinality `< r`, its `< r`-ary coproducts/pushouts (and `< r`-ary products/pullbacks in `S_rᵒᵖ`), `AlgebraicTheory r`, `AlgIn`, `Alg`, `forgetfulAlgFunctor`, `restrictedHom`, and the equivalence `trivialTheoryAlgEquiv : Alg (S_rᵒᵖ) ≌ Type w`.
- [`AlgebraicTheories.lean`](Papers/arxiv_2412_20286/AlgebraicTheories.lean): Volger's explicit quotient presentation and product preservation for free algebras over `AlgebraicTheory r`, the free-algebra adjunction (`VolgerTheorem`), and the comparison with Lawvere's thesis (Section 4.1, including `lawvereFreeOne`, `volgerFreeOneIsoEnd`, `volgerFreeAlg_operation`, and `volgerFreeAlg_algOperation_eq`).
- [`AlgebraicFunctors.lean`](Papers/arxiv_2412_20286/AlgebraicFunctors.lean): Left Kan extension adjoints to finitary algebraic functors (Section 4.2 Corollary) and the shift-by-one endofunctor remark with Marmolejo's isomorphism `(X_+)_1 ≅ X ⊕ PUnit` (`X_+ ≅ X + 1`, `marmolejoShiftTrivialIso` and `marmolejoShiftTrivialAlgIso`).

## Source Correspondence

| Source item (`Volger_March_2026.tex`) | Lean declarations |
| :--- | :--- |
| `\label{PropColimits}` (`229–236`) | `hasColimitsOfSize_of_hasCoproducts_of_hasCoequalizers`, `colimitParallelLeftMap`, `colimitParallelRightMap`, `colimitCofork`, `isColimit_colimitCofork`, `isColimit_colimitCofork_colimit` |
| `⇝` and `1/H` (`239–258`) | `ObjReachRel`, `objReachRel_refl`, `objReachRel_trans`, `exists_not_symm_objReachRel` |
| `\label{CorForLem2.2}` (`261–266`) | `colimitEquivReachQuotElements`, `colimitEquivReachQuot`, `colimitIsoReachQuotElements`, `colimitIsoReachQuot` |
| `Λ` (`279–284`) and `\label{LemTheSameEquivRel}` (`292–303`) | `ObjSpanRel`, `objSpanRel_refl`, `objSpanRel_symm`, `exists_not_trans_objSpanRel`, `eqvGen_objReachRel_eq_eqvGen_objSpanRel`, `eqvGen_objReachRel_iff_eqvGen_objSpanRel`, `objSpanRel_elements_iff`, `objSpanRel_structuredArrow_iff` |
| `\label{Lem2.2}` (`318–324`) | `colimitEquivObjSpanQuotElements`, `colimitEquivObjSpanQuot`, `colimitIsoObjSpanQuotElements`, `colimitIsoObjSpanQuot` |
| `\label{DefWeaklyCofiltered}` (`336–338`) and `\label{RemOnTransitivity}` (`342–343`) | `IsWeaklyCofiltered`, `IsWeaklyCofiltered.of_hasPullbacks`, `exists_isWeaklyCofiltered_not_isCofiltered`, `IsWeaklyCofiltered.objSpanRel_transitive`, `IsWeaklyCofiltered.objSpanRel_equivalence` |
| `\label{PropLem3.2}` (`358–400`) | `commaHomFunctor`, `isWeaklyCofiltered_elements_commaHomFunctor_of_structuredArrow`, `propLem3_2_elements`, `propLem3_2` |
| `\label{DefWPC}` (`406–413`) and `\label{LemWPC}` (`419–424`) | `HasWeakPullbackCondition`, `hasWeakPullbackCondition_of_preservesWeakPullbacks`, `hasWeakPullbackCondition_of_preservesPullbacks`, `exists_hasWeakPullbackCondition_not_hasPullbacks`, `isWeaklyCofiltered_structuredArrow_of_wpc`, `isWeaklyCofiltered_under`, `isWeaklyCofiltered_structuredArrow_id` |
| `\label{Lemma5WPCnew}` (`446–462`) | `SpanTripleRel`, `spanTripleRel_equivalence`, `lemma5WPCnew_equivalence`, `lemma5WPCnew_colimitEquiv`, `lemma5WPCnew_colimitIso`, `lemma5WPCnew_colimitEquivSigmaQuot`, `lemma5WPCnew_colimitIsoSigmaQuot` |
| Section 3 definitions (`470–488, 633`) | `SmallSetsSkeleton`, `smallSetsSkeleton_skeletal`, `smallSetsEquivFullSubcategory`, `AlgebraicTheory`, `AlgIn`, `Alg`, `forgetfulAlgFunctor`, `restrictedHom`, `trivialTheoryAlgEquiv`, `hasPullbacks_smallSetsSkeletonOp`, `preservesLimitsOfShape_walkingCospan_smallSetsInclOp` |
| `\label{Lemma1}` (`494–498`) | `lanAdjunction`, `lanObjIsoColimit` |
| `\label{Lemma2}` (`501–510`) | `ElementSpanRel`, `IsSpanTransitive`, `elementSpanRel_structuredArrow_iff`, `transGen_elementSpanRel_iff_eqvGen_colimitTypeRel`, `colimitEquivSpanQuot`, `colimitIsoSpanQuot`, `colimitEquivQuotOfTransitive`, `colimitIsoQuotOfTransitive` |
| `\label{Lemma3}` (`514–527`) | `functorProd`, `colimitProdComparison`, `colimitProdEquivOfTransitive`, `colimitProdIsoOfTransitive`, `functorPi`, `colimitPiComparison`, `colimitPiEquivOfTransitive`, `colimitPiIsoOfTransitive` |
| `\label{Lemma4}` (`531–558`) | `prodProjFunctor`, `andreProdFunctor`, `andreProdFunctorCompProjIso`, `andreProdFunctor_final`, `andreColimitIso` |
| `\label{Lemma5}` (`567–607`) | `commaProjHomFunctor`, `elementSpanRel_commaProjHomFunctor_iff`, `isSpanTransitive_commaProjHomFunctor_of_preservesWeakPullbacks`, `isSpanTransitive_commaProjHomFunctor_of_preservesPullbacks`, `colimitCommaProjHomIsoQuot`, `lemma5_colimitIsoSigmaQuot` |
| `\label{VolgerTheorem}` (`612–648`) | `VolgerRel`, `volgerRel_equivalence`, `volgerQuot`, `volgerQuotMap`, `volgerQuotIsoLanObj`, `volgerQuotIsoLanObj_naturality`, `volgerLan_preservesCardProducts`, `volgerFreeAlg`, `volgerFreeAlgFunctor`, `volgerFreeAdjunction` |
| Section 4.1 Lawvere comparison (`661–684`) | `lawvereFreeOne`, `lawvereFreeOneHomEquiv`, `algOperation`, `lawvereFreeOne_operation`, `volgerDiagonal`, `volgerFreeOneIsoEnd`, `volgerQuotProdEquiv`, `volgerFreeAlg_operation`, `volgerFreeAlg_algOperation_eq` |
| `\label{HSLemma4}` (`688–705`) | `hsPiProjFunctor`, `hsPiFunctor`, `hsPiLeftFunctor`, `hsPiFunctorCompProjIso`, `hsPiAdjunction`, `hsPiFunctor_final`, `hsColimitIso` |
| `\label{VolgerTheorem+}` (`744–758`) | `volgerPlus_preservesLimit`, `volgerPlus_preservesProductsOfShape`, `volgerPlus_preservesCardProducts` |
| `\label{HSLemma3}` (`779–789`) | `functorProdCat`, `colimitProdCatComparison`, `colimitProdCatIso`, `hsLemma3_binary`, `functorPiCat`, `colimitPiCatComparison`, `hsLemma3_fin`, `hsLemma3_finite`, `colimitPiCatIso` |
| `\label{HSTheorem}` (`794–797`) | `hsTheorem_preservesLimit`, `hsTheorem_preservesBinaryProduct`, `hsTheorem_preservesTerminal`, `hsTheorem_preservesFiniteProducts` |
| Section 4.2 Corollary (`799–801`) | `preservesCardProducts_aleph0_iff_preservesFiniteProducts`, `preservesFiniteProducts_of_theoryHom`, `algRestrictFunctor`, `algLanFunctor`, `algLanAdjunction`, `algLanFunctorType`, `algLanAdjunctionType` |
| Section 4.2 Remark (`803–807`) | `shiftByOneFunctor`, `shiftByOneFunctor_not_preservesTerminal_trivial`, `shiftByOneFunctor_not_preservesFiniteProducts_trivial`, `shiftAlg`, `marmolejoShiftTrivialIso`, `marmolejoShiftTrivialAlgIso` |

(Section 4.3, `Volger_March_2026.tex:809–826`, is an expository discussion comparing Theorem 4.4 with Borceux–Day (1977, 1980), containing no new theorems beyond `HSTheorem`.)

## Formalization Notes

None.
