# Cartesian Closed and Stable Subconstructs of $[0,1]$-$\mathbf{Cat}$

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Hongliang Lai and Qingzhu Luo, *"Cartesian closed and stable subconstructs of $[0,1]$-$\mathbf{Cat}$"* (`arXiv:2401.01071`, initial version `v1`, submitted 2024-01-02).

## Formalization Notes

None.

All formalizable definitions, lemmas, propositions, theorems, corollaries, examples, and remarks in the compiled LaTeX source `main.tex` (`arXiv:2401.01071`, `v1`) match the Lean 4 formalization in `Papers/arxiv_2401_01071/`.

## Source & Attribution

- **Title**: *Cartesian closed and stable subconstructs of [0,1]-Cat*
- **Author(s)**: Hongliang Lai, Qingzhu Luo
- **Copyright**: Copyright © 2024 Hongliang Lai, Qingzhu Luo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.01071 (`arXiv:2401.01071v2`); arXiv math.CT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, corollaries, and examples from Sections 2–5 of `main.tex` (`arXiv:2401.01071`, `v1`, lines 1–1128) are formalized unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms. This includes a self-contained Lean 4 proof of the Mostert–Shields ordinal sum decomposition theorem for continuous triangular norms (`mostertShields_ordinalSum`).

## Module Structure

All declarations live in `namespace Papers.arxiv_2401_01071` and are exported by `Papers/arxiv_2401_01071.lean`:

1. `Papers/arxiv_2401_01071/ContinuousTNorm.lean` — Continuous t-norms (`IsContinuousTNorm`), quantale structure (`TNormQuantale`), idempotent set (`idemSet`), t-norm square root (`tnormSqrt`, `tnormSqrtPairSet`), and idempotent separation (`apply_eq_min_of_mem_idemSet_between`).
2. `Papers/arxiv_2401_01071/OrdinalSum.lean` — Archimedean blocks (`IsArchimedeanBlock`, `ArchimedeanBlock`), countable disjoint decomposition (`compl_idemSet_eq_iUnion`), and the Mostert–Shields ordinal sum classification (`mostertShields_ordinalSum`).
3. `Papers/arxiv_2401_01071/SquareIdempotentSubquantale.lean` — Complete subquantales (`IsCompleteSubquantale`), the square-idempotent subquantale $M$ (`squareIdemSet`), explicit formulas for Gödel/product/Łukasiewicz/general continuous t-norms, the two-block ordinal sum `exampleOrdinalTNorm`, and the way-below approximation of $1$ (`sSup_idemSet_wayBelow_top_eq_one`).
4. `Papers/arxiv_2401_01071/RealEnrichedCat.lean` — $[0, 1]$-categories (`RealCat`, `RealFunctor`), crisp preorders (`preordToRealCat`) and generalized metric spaces (`GenMetricSpace`, `realCatProductEquivGMet`), the topological construct structure (`instIsTopologicalFunctorRealCatForget`), concrete reflectivity/coreflectivity and stability (`isStableSubconstruct_iff`), and preorder adjunctions (`preordCoreflectAdjunction`, `preordReflectAdjunction`).
5. `Papers/arxiv_2401_01071/StableSubconstructs.lean` — Two-point fibre isomorphism (`fibreTwoPointOrderIso`), suitable subsets (`IsSuitableSubset`), classification of stable subconstructs (`isStableSubconstruct_realCat_iff`, `stableSubconstructOrderIso`), $K$-categories (`CompleteSubquantale`, `KCat`), and containment of $\mathbf{POrd}$ (`stableSubconstruct_contains_preord_iff`).
6. `Papers/arxiv_2401_01071/ClosedStable.lean` — Tensor monoidal closedness (`TensorRealCat`, `monoidalClosed_stableTensorSubconstruct`), cartesian products (`instCartesianMonoidalCategoryRealCat`), reflective-coreflective cartesian closedness (`monoidalClosedOfReflectiveCoreflective`), Gödel residuation (`godelResid_iInf`, `iSup_godelResid`), power objects (`isPowerObject_carrier_equiv`), and exponentiability in $K\text{-}\mathbf{Cat}$ (`exponentiable_kCat_iff`).
7. `Papers/arxiv_2401_01071/CartesianClosedClassification.lean` — Four-way equivalence for cartesian closedness of $K\text{-}\mathbf{Cat}$ (`kCat_cartesianClosed_tfae`), classification of cartesian closed stable subconstructs (`isCartesianClosed_stableSubconstruct_iff`), maximality of $M\text{-}\mathbf{Cat}$ (`isGreatest_cartesianClosed_stableSubconstruct`), and Remark 4.8 examples.
8. `Papers/arxiv_2401_01071/YonedaComplete.lean` — Forward Cauchy nets (`IsForwardCauchy`), Yoneda limits (`IsYonedaLimit`), Yoneda completeness and continuity (`IsYonedaComplete`, `IsYonedaContinuous`, `YCCat`), finite examples, DCPO/Scott-continuity equivalence, and $([0, 1], R_T)$ (`isYonedaComplete_unitIntervalResidRealCat`).
9. `Papers/arxiv_2401_01071/YonedaMonoidal.lean` — Pointwise Yoneda limits (`pointwiseYonedaLimFunctor`, `isYonedaComplete_ycHomRealCat`), monoidal closedness of $\mathbf{YCCat}$ and $\mathbf{A} \cap \mathbf{YCCat}$ (`instMonoidalClosedTensorYCCat`, `monoidalClosed_ycInterSubconstruct`), cartesian products in $\mathbf{YCCat}$ (`instCartesianMonoidalCategoryYCCat`), and separate vs. joint Yoneda continuity (`isYonedaContinuous_ycProd_iff`).
10. `Papers/arxiv_2401_01071/YonedaCartesianClosed.lean` — Power enrichment $d_\Pi$ (`ycPowerHomVal`, `ycPowerRealCat`), eventually $\alpha$-monotone nets (`IsEventuallyAlphaMonotone`), Yoneda completeness of $([(X, r) \to (Y, s)], d_\Pi)$ (`isYonedaComplete_ycPowerRealCat`), Yoneda continuity of evaluation and transposition, and cartesian closedness of $M\text{-}\mathbf{YCCat}$, $K\text{-}\mathbf{YCCat}$, symmetric $K\text{-}\mathbf{YCCat}$, $\mathbf{YCCat} \cap [0, 1]\text{-}\mathbf{Cat}_{K^2}$, $\mathbf{YCCat} \cap [0, 1]\text{-}\mathbf{Cat}_{K_\Delta}$, and $\mathsf{L}_3\text{-}\mathbf{YCCat}$.

## Source Mapping

| Source Item | Lean Declaration(s) | Module |
|:--- |:--- |:--- |
| Section 2 quantale & $\mathbf{Idm}_T$ | `IsContinuousTNorm`, `TNormQuantale`, `idemSet`, `idemCompleteSublattice` | `ContinuousTNorm` |
| Theorem 2.1 | `IsArchimedeanBlock`, `ArchimedeanBlock`, `mostertShields_ordinalSum` | `OrdinalSum` |
| Lemma 2.2 | `apply_eq_min_of_mem_idemSet_between`, `apply_eq_min_of_mem_idemSet_uIcc` | `ContinuousTNorm` |
| Definition 2.3 | `RealCat`, `RealFunctor`, `realCatForget` | `RealEnrichedCat` |
| Example 2.4(1)–(2) | `preordToRealCat`, `GenMetricSpace`, `realCatProductEquivGMet` | `RealEnrichedCat` |
| Example 3.1 | `instIsTopologicalFunctorRealCatForget`, `realCatInitialLift`, `realCatFinalLift` | `RealEnrichedCat` |
| Proposition 3.2 & $\mathbf{POrd}$ adjunctions | `isStableSubconstruct_iff`, `preordCoreflectAdjunction`, `preordReflectAdjunction` | `RealEnrichedCat` |
| Proposition 3.3 | `fibreTwoPointOrderIso`, `IsSuitableSubset`, `isSuitableSubset_subconstructTwoPointSet` | `StableSubconstructs` |
| Example 3.4(1)–(2) | `KCat`, `realCatSubTwoPointEquivPreord`, `diagSet`, `tnormSqrtPairSet`, `isSuitableSubset_tnormSqrtPairSet` | `ContinuousTNorm`, `StableSubconstructs` |
| Proposition 3.5 | `realCatSubconstruct`, `isStableSubconstruct_realCat_iff`, `stableSubconstructOrderIso` | `StableSubconstructs` |
| Corollary 3.6 | `stableSubconstruct_contains_preord_iff`, `isStableSubconstruct_and_preord_le_iff` | `StableSubconstructs` |
| Proposition 4.1 | `TensorRealCat`, `monoidalClosed_stableTensorSubconstruct` | `ClosedStable` |
| Lemma 4.2 | `instCartesianMonoidalCategoryRealCat`, `monoidalClosedOfReflectiveCoreflective` | `ClosedStable` |
| Proposition 4.3 | `godelResid`, `godelResid_iInf`, `iSup_godelResid` | `ClosedStable` |
| Proposition 4.4 | `powerHomVal`, `IsPowerObject`, `isPowerObject_carrier_equiv`, `powerHomVal_le_tensorHomVal`, `powerHomVal_mem_of_isCompleteSubquantale` | `ClosedStable` |
| Proposition 4.5 | `IsExponentiableCondition`, `powerRealCat`, `exponentiable_kCat_iff` | `ClosedStable` |
| Theorem 4.6 | `kCat_cartesianClosed_tfae` | `CartesianClosedClassification` |
| Section 4 subquantale $M$ | `IsCompleteSubquantale`, `squareIdemSet`, `isCompleteSubquantale_squareIdemSet` | `SquareIdempotentSubquantale` |
| Theorem 4.7 | `isCartesianClosed_stableSubconstruct_iff`, `isGreatest_cartesianClosed_stableSubconstruct` | `CartesianClosedClassification` |
| Remark 4.8(1)–(4) | `squareIdemSet_godel`, `instMonoidalClosedRealCatGodel`, `squareIdemSet_product`, `isGreatest_cartesianClosed_product`, `gMetZeroTopSubconstruct_iff_preordSubconstruct`, `squareIdemSet_lukasiewicz`, `lukasiewiczThree_lt_squareIdem_kCat`, `squareIdemSet_eq_idemSet_union_iUnion`, `exampleOrdinalTNorm`, `not_mul_eq_inf_of_nonempty_lukasiewiczBlock` | `SquareIdempotentSubquantale`, `CartesianClosedClassification` |
| Definition 5.1 & $\mathbf{YCCat}$ | `IsForwardCauchy`, `IsYonedaLimit`, `IsYonedaComplete`, `IsYonedaContinuous`, `YCCat` | `YonedaComplete` |
| Example 5.2(1)–(3) | `isYonedaComplete_of_finite`, `isYonedaComplete_preorderRealCat_iff`, `isYonedaContinuous_preorderRealCat_iff_scottContinuous`, `unitIntervalResidRealCat`, `isYonedaComplete_unitIntervalResidRealCat` | `YonedaComplete` |
| Proposition 5.3 | `ycHomRealCat`, `isYonedaComplete_ycHomRealCat`, `TensorYCCat`, `isYonedaComplete_ycTensorRealCat`, `instMonoidalClosedTensorYCCat` | `YonedaMonoidal` |
| Proposition 5.4 | `ycInterSubconstruct`, `monoidalClosed_ycInterSubconstruct` | `YonedaMonoidal` |
| Proposition 5.5 | `ycProdRealCat`, `isYonedaComplete_ycProdRealCat`, `instCartesianMonoidalCategoryYCCat` | `YonedaMonoidal` |
| Proposition 5.6 | `ycPowerHomVal`, `ycPowerHomVal_le_ycHomVal`, `isForwardCauchy_ycHomRealCat_of_ycPowerRealCat` | `YonedaCartesianClosed` |
| Definition 5.7 & Lemma 5.8 | `IsEventuallyAlphaMonotone`, `exists_inf_homVal_antitone_of_isEventuallyAlphaMonotone` | `YonedaCartesianClosed` |
| Proposition 5.9 | `sSup_idem_wayBelow_top_squareIdemSublattice`, `sSup_idemSet_wayBelow_top_eq_one` | `SquareIdempotentSubquantale` |
| Lemma 5.10 | `isEventuallyAlphaMonotone_of_wayBelow_in_M` | `YonedaCartesianClosed` |
| Theorem 5.11 | `isYonedaLimit_ycPowerRealCat_of_pointwise`, `isYonedaComplete_ycPowerRealCat` | `YonedaCartesianClosed` |
| Proposition 5.12 | `IsSeparatelyYonedaContinuous`, `isYonedaContinuous_ycProd_iff`, `YCCat.isYonedaContinuous_prod_iff` | `YonedaMonoidal` |
| Proposition 5.13 | `ycPowerEvFunctor`, `isYonedaContinuous_ycPowerEvFunctor` | `YonedaCartesianClosed` |
| Proposition 5.14 | `ycPowerTransposeFunctor`, `isYonedaContinuous_ycPowerTransposeFunctor` | `YonedaCartesianClosed` |
| Theorem 5.15 | `myccatCartesianMonoidalCategory`, `instCartesianMonoidalCategoryMYCCat`, `myccatMonoidalClosed`, `instMonoidalClosedMYCCat` | `YonedaCartesianClosed` |
| Corollary 5.16(1)–(2) & intersections | `kyccatMonoidalClosed`, `symKYCCatMonoidalClosed`, `ycRealCatSubProdMonoidalClosed`, `ycRealCatSubDiagMonoidalClosed` | `YonedaCartesianClosed` |
| Example 5.17 | `LukasiewiczThreeYCCat`, `lukasiewiczMYCCatMonoidalClosed`, `lukasiewiczThreeYCCatMonoidalClosed` | `YonedaCartesianClosed` |
