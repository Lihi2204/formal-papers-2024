# On Long Orbit Empty Value (LOEV) Principle (`arXiv:2407.07189v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

None. All compiled definitions, lemmas, propositions, theorems, and corollaries in
`LOEV-arxive.tex` (`arXiv:2407.07189v2`, staged source revision dated
`2025-06-29`) hold as stated and are formalized without statement modifications.

## Source & Attribution

- **Title**: *On Long Orbit Empty Value (LOEV) principle*
- **Author(s)**: M. Ivanov, D. Kamburova, N. Zlateva
- **Copyright**: Copyright © 2025 M. Ivanov, D. Kamburova, N. Zlateva (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.07189 (`arXiv:2407.07189v2`, staged source revision dated `2025-06-29` in `SOURCE_LICENSE.txt`); DOI: https://doi.org/10.1080/02331934.2026.2661838; Published (`math.FA`, DOI `10.1080/02331934.2026.2661838`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the mathematical definitions, lemmas, propositions, theorems, and
corollaries across Sections 2–5 of `LOEV-arxive.tex` (`arXiv:2407.07189v2`)
in Lean 4 inside `namespace Papers.arxiv_2407_07189`.

All declarations are verified under **standard Lean axioms** (`propext`, `Classical.choice`, and
`Quot.sound`), with no custom axioms, external megatheorems, or unproved conjectures assumed.

## Module Overview & Source Mapping

| Module | Source Section | Formalized Results (`namespace Papers.arxiv_2407_07189`) |
|:--- |:--- |:--- |
| `Defs.lean` | Sections 2–4 | Set-valued maps and orbits (`domSet`, `IsNonStationary`, `IsIdempotentMap`, `IsIdempotentMap.partialOrder`, `isIdempotentMap_of_partialOrder`, `IsFiniteOrbit`, `IsInfiniteOrbit`, `IsOrbitEndingAt`, `IsDivergentOrbit`, `IsDiscreteSet`, `isDiscreteSet_range_of_not_exists_convergent_subseq`), orbit continuity properties (`SatisfiesStar`, `SatisfiesStar1`, `SatisfiesStar2`, `IsIdempotentMap.satisfiesStar1_iff_satisfiesStar2`), $h$-space and premetric structures (`IsHSpace`, `isHSpace_dist`, `IsPremetricFn`, `IsPremetricFn.t2Space`, `HasFiniteGLength`, `IsSigmaCauchy`, `IsSigmaSemicomplete`, `IsSigmaComplete`, `isPremetricFn_dist`, `isSigmaComplete_dist`, `orbitStepSup`), and extended-real objective APIs on `WithTop ℝ` (`effDom`, `IsProper`, `IsBddBelowTop`, `realInf`, `lowerSemicontinuous_withTop_iff_isClosed_sublevel`, `LowerSemicontinuous.add_coe`, `LowerSemicontinuous.sub_coe`). |
| `TopologicalLoev.lean` | Section 2 | Inductive jump-orbit lemma (`loev_induction`, Lemma 2.4), vanishing-step empty-value lemma (`empty_of_tendsto_orbitStepSup_zero`, Lemma 2.5), topological LOEV theorem (`loev_topological`, Theorem 2.3), sequential topology characterization (`IsHSpace.tendsto_iff`, Proposition 2.6), nested neighbournet characterization of $h$-spaces (`hLevelSet`, `IsNeighbournet`, `IsDefiningNestedNeighbournets`, `exists_isHSpace_iff`, Proposition 2.7), $(\ast_2)$ trichotomy (`loev_topological_star2`, Proposition 2.9), idempotent orbit-ending equivalence (`IsIdempotentMap.exists_orbitEndingAt_not_mem_domSet_iff`), and non-vacuity witnesses on `(ℝ, dist)`. |
| `SemicompleteLoev.lean` | Section 3 (forward) | Completely regular premetric construction (`completelyRegularPremetric`, `exists_isPremetricFn_t35Space`), premetric LOEV theorem (`loev_semicomplete`, Theorem 3.2), Caristi's theorem (`caristi_semicomplete`, Theorem 3.5), Takahashi's theorem (`takahashi_semicomplete`, Theorem 3.7), Ekeland's variational principle and its lower-semicontinuous-from-above extension (`IsLowerSemicontinuousFromAbove`, `ekeland_semicomplete`, `ekeland_semicomplete_lscFromAbove`, Theorem 3.9), and an asymmetric non-triangle-inequality premetric witness (`asymmetricPremetric`, `asymmetricPremetric_variational_witness`). |
| `SemicompleteConverses.lean` | Section 3 (converses) | Discrete-range characterization for injective sequences (`isDiscreteSet_range_iff_of_injective`), discrete $\Sigma_g$-Cauchy tail-function construction on non-semicomplete spaces (`exists_discrete_sigmaCauchy_and_lsc_of_not_isSigmaSemicomplete`, Lemma 3.4), discrete shift map (`discreteShiftMap`), converse theorems (`isSigmaSemicomplete_of_loev`, Theorem 3.3; `isSigmaSemicomplete_of_caristi`, Theorem 3.6; `isSigmaSemicomplete_of_takahashi`, Theorem 3.8; `isSigmaSemicomplete_of_ekeland`, Theorem 3.10), two-sided characterizations (`isSigmaSemicomplete_iff_loev`, `isSigmaSemicomplete_iff_caristi`, `isSigmaSemicomplete_iff_takahashi`, `isSigmaSemicomplete_iff_ekeland`), and open-interval witness (`nonSemicomplete_unitOpenInterval_witness`). |
| `CompleteMetricLoev.lean` | Section 4 | Set-valued lower semicontinuity and $(\widehat{\ast_1})$ (`IsSetValuedLscAt`, `IsSetValuedLsc`, `SatisfiesHatStar1`, Definition 4.1), complete-metric LOEV theorem (`IsFiniteLengthOrbitEndingAt`, `loev_completeMetric`, Theorem 4.2), idempotent closed-valued LOEV theorem (`IsIdempotentMap.subset_iInter_of_infiniteOrbit`, `loev_idempotent_closed`, Theorem 4.3), Ekeland's principle (`ekeland_completeMetric`, Theorem 4.4), Oettli–Théra theorem (`oettli_thera`, Theorem 4.5), Fabián–Preiss theorem (`IsPseudometricFn`, `fabian_preiss`, Theorem 4.6), and strict separation / intended-domain witnesses. |
| `GDeltaMetric.lean` & `GDeltaMinimization.lean` | Section 5 | Summability comparison (`summable_div_one_add_iff`, Lemma 5.1), bounded equivalent metric (`boundedMetricDist`), reciprocal boundary distance and closed sublevels (`invInfDist`, `invInfDistSublevel`, `isClosed_invInfDistSublevel`, Lemma 5.2), $G_\delta$ premetrics (`gDeltaPremetric`, `gDeltaPremetricRaw`, `gDeltaSubtypePremetric`, `gDeltaSubtypePremetricRaw`), $\Sigma_g$-completeness (`isSigmaComplete_gDeltaSubtypePremetric`, `isSigmaComplete_gDeltaSubtypePremetricRaw`, Proposition 5.3), perturbed minimization (`ekeland_gDeltaSubtypePremetric`, `ekeland_gDeltaSubtypePremetricRaw`, `exists_sigmaComplete_premetric_and_ekeland_of_isGδ`, Corollary 5.4), and non-closed $G_\delta$ witness on the irrational numbers (`irrational_gDelta_minimization_witness`). |

## Representation Notes

- **Extended-real objectives (`WithTop ℝ`)**: Functions $f : X \to \mathbb{R} \cup \{+\infty\}$ are
  represented on `WithTop ℝ`, with inequalities of the form $g(y, x) \le f(x) - f(y)$ written additively
  as `f y + (g y x : WithTop ℝ) ≤ f x` so they agree with real subtraction on `effDom f` without
  indeterminate $\infty - \infty$ expressions.
- **Unbounded step suprema (`orbitStepSup`)**: The step supremum $\sup h(S(x), x)$ in Section 2 is
  valued in `ℝ≥0∞` (`ENNReal`) so unbounded images $S(x)$ evaluate to `⊤` rather than `Real.sSup`
  defaulting to `0`.
- **Countable indexing**: Sequence and intersection indices written as $n \ge 1$ in the source
  (such as $V_n(x) = \{y : h(x, y) < 1/n\}$ and weights $2^{-n}$) are indexed over `n : ℕ` via
  $n + 1$ (`1 / ((n : ℝ) + 1)` and `(2 : ℝ) ^ (n + 1)`).
