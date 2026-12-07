# Quasi-invariant measures concentrating on countable structures (`arXiv:2408.07454`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Clinton Conley, Colin Jahel, and Aristotelis Panagiotopoulos,
*Quasi--invariant measures concentrating on countable structures* (`arXiv:2408.07454`, published in
*Journal of Symbolic Logic*, DOI `10.1017/jsl.2025.10133`).

## Source & Attribution

- **Title**: *QUASI-INVARIANT MEASURES CONCENTRATING ON COUNTABLE STRUCTURES*
- **Author(s)**: Clinton Conley, Colin Jahel, Aristotelis Panagiotopoulos
- **Copyright**: Copyright © 2025 Clinton Conley, Colin Jahel, Aristotelis Panagiotopoulos (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.07454 (`arXiv:2408.07454v1`); DOI: https://doi.org/10.1017/jsl.2025.10133; Journal of Symbolic Logic
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, claims, lemmas, theorems, and examples in the compiled source
(`main.tex`) are formalized inside `namespace Papers.arxiv_2408_07454`
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s
and zero extra axioms. The cited Ackerman–Freer–Patel characterization of invariant random
countable structures is likewise proved from scratch under standard Lean axioms in the supporting
model-theoretic library modules (`PaperLib.ModelTheory.LogicAction.*`).

In Section 5 (`Finite Inclusions`), the Lean theorem
[`addUnary_substructure_isCountablyQuasiRandom`](Papers/arxiv_2408_07454/QuasiRandomExamples.lean) generalizes the
paper's ultrahomogeneity hypothesis by proving the result directly from `HasNoAlgebraicity`
and finiteness of the substructure `F` (and the concrete witness `(ℚ, <, {0})` satisfies all
original hypotheses including ultrahomogeneity).

## Module Map

- [`Papers/arxiv_2408_07454.lean`](Papers/arxiv_2408_07454/): root export module.
- [`Defs.lean`](Papers/arxiv_2408_07454/Defs.lean): `IsQuasiRandom`, `IsCountablyQuasiRandom`, `IsHighlyAlgebraic`,
  `algebraicCore`, `IsRNCocycle`, `IsLogRNCocycle`, and Lemma 4 (`exists_rUltrahomogeneous_expansion`).
- [`HighlyAlgebraic.lean`](Papers/arxiv_2408_07454/HighlyAlgebraic.lean): Neumann separation (`neumann_disjoint_smul`),
  equivalent characterizations of high algebraicity (`isHighlyAlgebraic_tfae`), and the dichotomy
  (`isHighlyAlgebraic_dichotomy`).
- [`CompactTranslates.lean`](Papers/arxiv_2408_07454/CompactTranslates.lean): compact type-cover claims, Cantor disjoint
  translates (`exists_cantor_disjoint_translates_of_isCompact`), and the necessity ($\Rightarrow$)
  direction of Theorem 1 (`not_isHighlyAlgebraic_of_isQuasiRandom`).
- [`ParameterizedSpace.lean`](Papers/arxiv_2408_07454/ParameterizedSpace.lean): parameterized language `ParamLanguage`,
  total bundle `ParamBundle`, orbit `paramOrbit`, and equivariant Borel reassembly
  `reassembleOnOrbit`, together with `hasNoAlgebraicity_paramStructure` and Borelness claims.
- [`ParamMeasure.lean`](Papers/arxiv_2408_07454/ParamMeasure.lean): construction of the quasi-invariant Borel probability
  measure `paramOrbitMeasure` on `paramOrbit M b` and its exact Radon–Nikodym formula.
- [`QuasiRandom.lean`](Papers/arxiv_2408_07454/QuasiRandom.lean): sufficiency and full equivalence of Theorem 1
  (`isQuasiRandom_iff_not_isHighlyAlgebraic`, `isCountablyQuasiRandom_iff_not_isHighlyAlgebraic`,
  `isQuasiRandom_carrier_iff_not_isHighlyAlgebraic`), finite-absorption construction (`T:main2N`),
  and continuous multiplicative and logarithmic Radon–Nikodym cocycles (`exists_quasiRandom_measure_continuous_cocycle`).
- [`AlgebraicExamples.lean`](Papers/arxiv_2408_07454/AlgebraicExamples.lean): Examples 1 and 2 (disjoint edges
  `omegaEdgesStructure` and disjoint infinite stars `omegaStarsStructure`), separating the two
  branches of `isHighlyAlgebraic_dichotomy` and refuting quasi-randomness.
- [`QuasiRandomExamples.lean`](Papers/arxiv_2408_07454/QuasiRandomExamples.lean): Examples 3 and 4 (`Finite Inclusions` and
  `Generic Finite Quotients`), existence of generic colorings (`exists_isGenericColoring`), and
  explicit non-random quasi-random witnesses `(ℚ, <, {0})` and `(ℚ ⊔ Bool, <, ratEvenDenomColoring)`.

## Verification

Verified under `lake build`, `lake exe runLinter --no-build`,
`lake exe module-system`, and `lake exe axioms --module` under standard Lean axioms.
