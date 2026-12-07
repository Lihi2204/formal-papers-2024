# The Bounded Ideal Monad on `QMet` and Its Algebras (`arXiv:2410.04674v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *The bounded ideal monad on the category of quasi-metric spaces and its algebras*
- **Author(s)**: Kai Wang, Dexue Zhang
- **Copyright**: Copyright © 2024 Kai Wang, Dexue Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.04674 (`arXiv:2410.04674v1`); arXiv math.CT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization covers all compiled definitions, intermediate lemmas, propositions, theorems,
corollaries, examples, and proofs across Sections 2–5 of `main.tex`
(`arXiv:2410.04674v1`), stated on canonical `Mathlib` and shared `PaperLib` carriers
(`PartOrd`, `Order.IsDirectedComplete`, `Order.WayBelow`, `Order.IsContinuousPreorder`,
`Order.IsLocalDirectedComplete`, `Order.IsLocalDomain`, and `CategoryTheory.Monad`/`Reflective`).

A single minor boundary discrepancy in `main.tex` (line 296, writing
strict `r > 0` instead of `r ≥ 0` in the definition of the formal ball weight class $\mathcal{G}X$)
is recorded with compiling shared-carrier counterexamples and sharp repair in
[Formalization Notes](#formalization-notes).

## Module Map

- [Papers/arxiv_2410_04674.lean](Papers/arxiv_2410_04674/) — root export importing all paper modules.
- [Defs.lean](Papers/arxiv_2410_04674/Defs.lean) — extended `[0, ∞]`-valued $T_0$ quasi-metric spaces (`QuasiMetricSpace`),
  specialization order (`SpecOrder`), `dL`/`dR`, `QMet`, locally ordered hom-set composition
  monotonicity (`NonExpansiveMap.comp_mono`), specialization functor `specOrderFunctor : QMet ⥤ PartOrd`,
  power spaces (`PowerQMet`), forward Cauchy nets, Yoneda limits/completeness/continuity, and formal
  balls (`FormalBall`).
- [FormalBalls.lean](Papers/arxiv_2410_04674/FormalBalls.lean) — self-indexed directed sets of formal balls, joins from
  Yoneda limits, standard spaces (`IsStandard`), Goubault-Larrecq–Ng equivalences (`IsStandardGLN`,
  `isStandard_iff_gln`, `isStandard_iff_shift_exists_isLUB`), Yoneda completeness iff dcpo formal
  balls, and the non-standard local-dcpo witness `NonStandardQMet` (`nonvacuity_nonStandard_localDcpo`).
- [PresheafMonad.lean](Papers/arxiv_2410_04674/PresheafMonad.lean) — distributors (`Distributor`), graph/cograph, weights
  (`Weight`), Yoneda lemma (`yonedaLemma`), enriched adjunctions (`IsLeftAdjointMap`), weighted
  colimits and limits, completeness/cocompleteness of `Weight X` and `ENNRealR`
  (`nonvacuity_cocomplete_ennrealR`), and the presheaf monad `presheafMonad` ($\mathbb{P}$).
- [SaturatedWeights.lean](Papers/arxiv_2410_04674/SaturatedWeights.lean) — classes of weights (`WeightClass`), saturation
  (`WeightClass.IsSaturated`, `WeightClass.isSaturated_iff_existsUnique_factor_mul`),
  `T`-cocompleteness and preservation of `T`-colimits, submonad construction `WeightClass.toMonad`
  ($\mathbb{T}$), Kock–Zöberlein properties (i)–(iii), `presheafWeightClass`, and direct
  `presheafMonad.Algebra` characterizations (`nonempty_presheafAlgebra_iff_isCocomplete`,
  `exists_presheafAlgebraHom_iff_preservesColimits`).
- [IdealMonad.lean](Papers/arxiv_2410_04674/IdealMonad.lean) — formal ball weight class `formalBallWeightClass` ($\mathcal{G}$)
  and `r > 0` shared-carrier counterexamples (`counterexample_not_rep_mem_posFormalBallSet`,
  `counterexample_posFormalBallSet_not_rep_closed`,
  `counterexample_posFormalBallSet_not_orderIso_formalBall_punit`,
  `not_rep_mem_posFormalBallSet_punit`), ideals (`IsIdealWeight`) and the ideal monad `idealMonad`
  ($\mathbb{I}$), three-way characterization of ideals, equivalence between Yoneda limits and
  colimits of generated ideals, and `nonvacuity_idealMonad_ennrealR`.
- [TClosedWeights.lean](Papers/arxiv_2410_04674/TClosedWeights.lean) — the category `QMetT` ($\mathsf{qMet}^{\mathsf{t}}$),
  `T`-closed weights (`IsTClosedWeight`), subspace `SigmaSpace T X` ($\sigma X$), completeness and
  cocompleteness of `SigmaSpace T X`, closure adjunction `tClosure ⊣ sigmaIncl` ($c \dashv i$,
  `isLeast_tClosure_specOrder`), induced adjunction `tPushforward ⊣ tPullback`
  ($\hat{f} \dashv f^{-1}$), and `T`-cocontinuity of `sMap` ($\mathsf{s}$).
- [BoundedIdealMonad.lean](Papers/arxiv_2410_04674/BoundedIdealMonad.lean) — bounded weights (`IsBoundedWeight`,
  `boundedWeightClass`, `boundedWeightMonad`), bounded ideals (`IsBoundedIdeal`,
  `boundedIdealWeightClass`, `boundedIdealMonad` $\mathbb{J}$), characterization of
  $\mathbb{J}$-algebras via `IsStandard` and `Order.IsLocalDirectedComplete (FormalBall X)`,
  bounded forward Cauchy nets (`IsBoundedForwardCauchy`), local Yoneda completeness
  (`IsLocalYonedaComplete`), free $\mathbb{J}$-cocompletion (`boundedIdealFreeAdjunction`,
  `existsUnique_extension_boundedIdealSpace`), `QMetUp` ($\mathsf{qMet}^{\uparrow}$),
  `Weight.pwMin` closure of `T`-closed weights, and the continuous finite-distance separating
  witness `NNRealR` (`nonvacuity_boundedIdealAlgebra_nnrealR`).
- [ReflectiveCompletion.lean](Papers/arxiv_2410_04674/ReflectiveCompletion.lean) — `T`-colimit-closed subsets of
  `SigmaSpace T X`, reflective completion `KappaSpace T X` ($\kappa X$), `T`-cocontinuity of `tMap`
  ($\mathsf{t}$), universal extension (`existsUnique_extension_kappaSpace`), `CategoryTheory.Reflective`
  instance for `tAlgebraToQMetT`, idempotency on $\mathbb{T}$-algebras vs. non-idempotency of free
  cocompletion (`freeCocompletion_not_idempotent_punit`), and the isometry
  `kappaSigmaIso : SigmaSpace T X ≃ᵢ SigmaSpace T (KappaSpace T X)`.
- [ContinuousAlgebras.lean](Papers/arxiv_2410_04674/ContinuousAlgebras.lean) — `CategoryTheory.Reflective` instance for
  `boundedIdealAlgebraToQMetUp`, idempotent Yoneda and local Yoneda completions, continuous
  $\mathbb{J}$-algebras (`IsContinuousJAlgebra`, `isContinuousJAlgebra_algebra_iff`), free algebra
  continuity, the interpolative $\mathcal{J}$-below distributor `jBelowDistributor` ($\mathfrak{w}$),
  full internal proof that continuous $\mathbb{J}$-algebras coincide with standard spaces whose
  formal balls form a local domain (`Order.IsLocalDomain`), mutual determination between `≪` and
  $\mathfrak{w}$ (`wayBelow_formalBall_iff_jBelowDist`, `jBelowDist_eq_iInf_wayBelow`), and the
  `[Nontrivial]` non-vacuity and separation witnesses `nonvacuity_reflectiveCompletion_nnrealR` and
  `nonvacuity_continuousJAlgebra_natOrderQMet`.

Shared domain-theoretic infrastructure reused from `PaperLib/`:
- [`PaperLib/Order/Domain/LocalDcpo.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Order/Domain/LocalDcpo.lean)
  (`Order.IsLocalDirectedComplete`, `Order.IsLocalDomain`)
- [`PaperLib/Topology/Order/ScottLawson.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Topology/Order/ScottLawson.lean)
  (`Order.IsDirectedComplete`, `Order.WayBelow.le_of_preorder`)
- [`PaperLib/Order/Frame/Regular.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Order/Frame/Regular.lean)
  (`Order.WayBelow`, `Order.IsContinuousPreorder`)

## Source Correspondence

| Paper Location (`main.tex`) | Mathematical Result | Lean Declaration(s) |
| :--- | :--- | :--- |
| §2 (`internal hom`, L111–115) | Internal hom quasi-metrics $d_L, d_R$ on $[0, \infty]$ and $d_R = d_L^{\mathrm{op}}$ | `dL`, `dR`, `ENNRealL`, `ENNRealR`, `ennrealROpIso`, `specLE_ennrealL_iff`, `specLE_ennrealR_iff` |
| §2 (L123) | Locally ordered category $\mathsf{qMet}$ and specialization functor to posets | `instCategoryQMet`, `NonExpansiveMap.comp_mono`, `specOrderFunctor` |
| §2 (`join of directed set in BX`, L147–150) | Yoneda limit + radius infimum gives formal-ball join; converse fails in general | `isLUB_formalBall_of_isYonedaLimit`, `not_isStandard_nonStandardQMet`, `nonvacuity_nonStandard_localDcpo` |
| §2 (`defn of standard`, L152–156) | Standard quasi-metric spaces and componentwise / shift joins | `IsStandard`, `isLUB_formalBall_iff_of_isStandard`, `isStandard_iff_shift_exists_isLUB` |
| §2 (`yoneda complete = dcpo`, L158–184) | Shift-join criterion for Yoneda limit | `isYonedaLimit_of_formalBall_shift` |
| §2 (`equivalence of the defn`, L187–202) | Equivalence with Goubault-Larrecq–Ng standardness | `IsStandardGLN`, `isStandard_iff_gln`, `isStandard_iff_shift_exists_isLUB` |
| §2 (Theorem, L204–207) | Yoneda complete $\Rightarrow$ standard; iff dcpo formal balls | `IsYonedaComplete.isStandard`, `isYonedaComplete_iff_isDirectedComplete_formalBall` |
| §3 (`yoneda lemma`, L234–237) | Yoneda lemma and isometric Yoneda embedding | `yonedaLemma`, `yonedaEmb_isIsometric` |
| §3 (Example & text, L261–270) | Cocompleteness/completeness of $(\mathcal{P} X, \rho_X)$ and $\mathbb{P}$-algebras | `Weight.isWeightColimit_colimWeight`, `Weight.isCoweightLimit_limCoweight`, `isCocomplete_weight`, `isComplete_weight`, `nonempty_presheafAlgebra_iff_isCocomplete`, `exists_presheafAlgebraHom_iff_preservesColimits` |
| §3 (Definition & text, L275–292) | Weight classes, saturation via unique factorization, submonad $\mathbb{T}$, Kock–Zöberlein (i)–(iii) | `WeightClass`, `WeightClass.IsSaturated`, `WeightClass.isSaturated_iff_existsUnique_factor_mul`, `WeightClass.toMonad`, `WeightClass.isTCocomplete_iff_exists_leftAdjoint`, `WeightClass.exists_algebraHom_iff_preservesTColimits`, `WeightClass.mulMap_isLeftAdjoint`, `WeightClass.map_yonedaEmb_isLeftAdjoint` |
| §3 (L296) | Formal ball monad $\mathcal{G}$ (corrected $r \ge 0$ + `r > 0` counterexamples) | `IsFormalBallWeight`, `formalBallWeightClass`, `formalBallMonad`, `formalBallOrderIso`, `counterexample_not_rep_mem_posFormalBallSet`, `counterexample_posFormalBallSet_not_orderIso_formalBall_punit` |
| §3 (Definition & `for-weight`, L298–313) | Ideal monad $\mathbb{I}$ and three-way characterization | `IsIdealWeight`, `idealWeightClass`, `idealMonad`, `idealWeight_three_way_equiv` |
| §3 (`colimit=yoneda limit`, L316–319) | Yoneda limit = colimit of generated ideal; $\mathbb{I}$-algebras | `isYonedaLimit_iff_isWeightColimit_idealOfForwardCauchy`, `pushforward_idealOfForwardCauchy`, `isTCocomplete_ideal_iff_isYonedaComplete`, `preservesTColimits_ideal_iff_isYonedaContinuous`, `nonvacuity_idealMonad_ennrealR` |
| §4 (Definition & `B is saturated`, L326–345) | Bounded weights form a saturated class $\mathcal{B}$ | `IsBoundedWeight`, `isBoundedWeight_iff_exists_addConst_rep`, `boundedWeightClass_isSaturated`, `boundedWeightMonad` |
| §4 (Definition & `saturated`, L347–359) | Bounded ideals form a saturated class $\mathcal{J}$ ($\mathbb{J}$) | `IsBoundedIdeal`, `boundedIdealWeightClass_isSaturated`, `boundedIdealMonad` |
| §4 (`J-algebra`, L362–378) | $\mathbb{J}$-algebra iff standard with local-dcpo formal balls | `isTCocomplete_boundedIdeal_iff_isStandard_and_isLocalDirectedComplete`, `nonempty_boundedIdealAlgebra_iff`, `not_isTCocomplete_boundedIdeal_nonStandardQMet` |
| §4 (Proposition & text, L380–391) | Bounded forward Cauchy nets and local Yoneda completeness | `IsBoundedForwardCauchy`, `isTCocomplete_boundedIdeal_iff_boundedForwardCauchy`, `nonempty_boundedIdealAlgebra_iff_boundedForwardCauchy`, `IsLocalYonedaComplete`, `isLocalYonedaComplete_iff_isStandard_and_isLocalDirectedComplete`, `nonvacuity_boundedIdealAlgebra_nnrealR` |
| §4 (`free cocompletion`, L394–401) | Free $\mathbb{J}$-cocompletion and inclusion $\mathbb{J}\text{-}\mathsf{Alg} \hookrightarrow \mathsf{qMet}^\uparrow$ | `boundedIdealFreeAdjunction`, `existsUnique_extension_boundedIdealSpace`, `preservesTColimits_boundedIdeal_iff_isYonedaContinuous`, `boundedIdealAlgebraToQMetUp`, `instFullBoundedIdealAlgebraToQMetUp`, `instFaithfulBoundedIdealAlgebraToQMetUp` |
| §4 (L405–418) | `T`-closed weights, $(\sigma X, \rho_X)$, $c \dashv i$, $\hat{f} \dashv f^{-1}$, $\wedge$ remark | `IsTClosedWeight`, `isTClosedWeight_iff_preservesTColimits`, `SigmaSpace`, `isComplete_sigmaSpace`, `isCocomplete_sigmaSpace`, `tClosure_isLeftAdjoint`, `isLeast_tClosure_specOrder`, `tPushforward_isLeftAdjoint`, `isTClosedWeight_pwMin_ideal`, `isTClosedWeight_pwMin_boundedIdeal` |
| §4 (`s is T-cocontinuous`, L420–425) | Canonical embedding $\mathsf{s} : X \to \sigma X$ preserves $\mathcal{T}$-colimits | `sMap`, `sMap_preservesTColimits` |
| §4 (`t is T-cocontinuous`, L427–434) | Subspace $\kappa X$ and $\mathcal{T}$-cocontinuity of $\mathsf{t} : X \to \kappa X$ | `KappaSpace`, `isTCocomplete_kappaSpace`, `tMap`, `tMap_preservesTColimits` |
| §4 (`idempotent completion`, L436–448) | $\mathbb{T}\text{-}\mathsf{Alg}$ reflective in $\mathsf{qMet}^{\mathsf{t}}$, idempotency vs. free cocompletion, $\mathbb{J}\text{-}\mathsf{Alg}$ in $\mathsf{qMet}^\uparrow$ | `existsUnique_extension_kappaSpace`, `instReflectiveTAlgebraToQMetT`, `reflectorObjAlgebraIso`, `freeCocompletion_not_idempotent_punit`, `instReflectiveBoundedIdealAlgebraToQMetUp`, `idealReflector_isYonedaComplete`, `boundedIdealReflector_isLocalYonedaComplete` |
| §4 (Corollary, L450–456) | Isometry $\sigma X \cong \sigma(\kappa X)$ | `kappaSigmaIso`, `nonvacuity_reflectiveCompletion_nnrealR` |
| §5 (Definition & text, L460–473) | Continuous $\mathbb{J}$-algebras, free algebra, interpolative $\mathfrak{w}$ | `IsContinuousJAlgebra`, `isContinuousJAlgebra_algebra_iff`, `isContinuousJAlgebra_boundedIdealSpace`, `jBelowDistributor`, `isContinuousJAlgebra_iff_jBelowDist`, `jBelowDistributor_comp_self` |
| §5 (`local domain vs continuous alg`, L476–492) | Continuous $\mathbb{J}$-algebra iff standard + local-domain formal balls; mutual $\ll$/$\mathfrak{w}$ determination | `isContinuousJAlgebra_iff_isStandard_and_isLocalDomain`, `wayBelow_formalBall_iff_jBelowDist`, `jBelowDist_eq_iInf_wayBelow` |
| Separating witnesses | Nontrivial continuous $\mathbb{J}$-algebras not Yoneda complete | `NNRealR`, `NatOrderQMet`, `nonvacuity_boundedIdealAlgebra_nnrealR`, `nonvacuity_continuousJAlgebra_natOrderQMet` |

## Formalization Notes

1. **Nonnegative vs. strictly positive radii in the formal ball weight class $\mathcal{G}X$**
   - **Compiled source location**: `main.tex` (`arXiv:2410.04674v1`),
     Section 3, line 296.
   - **Description**: The text defines $\mathcal{G}X$ as *"weights of the form $r + d(-, x)$, $r > 0$,
     $x \in X$"*, and immediately states that $\mathcal{G}$ defines a saturated class of weights
     (which by Definition 3.3(i), line 276, requires $\mathcal{G}X$ to contain every representable
     weight $d(-, x)$) and that the underlying order of $(\mathcal{G}X, \rho_X)$ is
     $(\mathrm{B}X, \sqsubseteq)$ (where formal balls $(x, r)$ allow $r \in [0, \infty)$ including
     $r = 0$, line 139). With strict positivity $r > 0$, evaluating at $x$ yields
     $d(x, x) = 0 < r \le r + d(x, y)$, so **no** representable weight $d(-, x)$ belongs to
     $\{ r + d(-, y) \mid r > 0, y \in X \}$ on any quasi-metric space $(X, d)$, and on `PUnit`
     the underlying specialization order of `posFormalBallSet PUnit` lacks a top element whereas
     `FormalBall PUnit` has top element `((), 0)`.
   - **Compiling counterexamples**:
     - `Papers.arxiv_2410_04674.counterexample_not_rep_mem_posFormalBallSet`
       (`∀ {X} [QuasiMetricSpace X] (x : X), Weight.rep x ∉ posFormalBallSet X`),
     - `Papers.arxiv_2410_04674.counterexample_posFormalBallSet_not_rep_closed`,
     - `Papers.arxiv_2410_04674.not_rep_mem_posFormalBallSet_punit`, and
     - `Papers.arxiv_2410_04674.counterexample_posFormalBallSet_not_orderIso_formalBall_punit`
       in [IdealMonad.lean](Papers/arxiv_2410_04674/IdealMonad.lean).
   - **Sharp repair**: Replace $r > 0$ with $r \ge 0$ ($r \in [0, \infty)$, i.e., `r : ℝ≥0`),
     implemented in `IsFormalBallWeight`, `formalBallWeightClass`, and the order isomorphism
     `formalBallOrderIso : FormalBall X ≃o SpecOrder (formalBallWeightClass.Space X)` in
     [IdealMonad.lean](Papers/arxiv_2410_04674/IdealMonad.lean).
