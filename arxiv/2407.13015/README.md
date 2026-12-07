# Formalization of `arXiv:2407.13015v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Bruno De Paula Miranda and Jean Lelis, *On the Exceptional Sets of
$p$-adic Transcendental Analytic Functions* (`arXiv:2407.13015v1`). Every compiled definition,
lemma, proposition, theorem, corollary, and proof in `main.tex` is
formalized inside `namespace Papers.arxiv_2407_13015` strictly under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms and no external axiomatized
theorems.

## Formalization Notes

No substantive mathematical divergences from the source paper.

## Source & Attribution

- **Title**: *On the Exceptional Sets of $p$-adic Transcendental Analytic Functions*
- **Author(s)**: Bruno De Paula Miranda, Jean Lelis
- **Copyright**: Copyright © 2024 Bruno De Paula Miranda, Jean Lelis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.13015v1 (`arXiv:2407.13015v1`, submitted 2024-07-17); arXiv math.NT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- `Papers/arxiv_2407_13015.lean`: Root export module importing all paper submodules.
- `Papers/arxiv_2407_13015/Defs.lean`: Core definitions (`algSubfield`, `ratSet`, `intSet`,
  `exceptionalSet`, `isTranscendentalAnalytic`, `isAlgebraicOverSubfield`, `isAlgebraicOfDegree`,
  `isConjClosedInBall`), canonical `ℂ_[p]`/`PowerSeries` bridges, and uncountability of open balls
  in `ℂ_[p]`.
- `Papers/arxiv_2407_13015/HeightsAndLiouville.lean`: Bugeaud–Kekeç $p$-adic Liouville
  inequalities (`bugeaud_conjugate`, `bugeaud_conjugate_rpow`, `bugeaud_conjugate_pow`,
  `bugeaud_nonconjugate`), fixed-degree separation (`exists_pos_mul_naiveHeight_neg_pow_le_norm_sub`),
  and height bounds (`height_pow_le`, `height_mul_le`, `height_sum_le`,
  `height_sum_le_of_degree_le`, `height_prod_le_of_degree_le`).
- `Papers/arxiv_2407_13015/RationalCoeff.lean`: Proposition 1 (`prop1`), the quadratic remark on
  Mahler's Problem C over `ℂ_[p]` (`prop1_remark_quadratic`, `prop1_remark_quadratic_witness`),
  evaluation-to-series equivalence (`aeval_eq_zero_iff_forall_eval_eq_zero`), Lemma 1
  (`lemma1_algebraic_descent`), and Corollary 1 (`corollary1_countable_algebraic`).
- `Papers/arxiv_2407_13015/Theorem1Block.lean`: Shared block-series machinery (`polySeq`, `QSeq`,
  `NSeq`, `ωSeq`, `blockSeries`) and algebraic-evaluation lemmas used in Theorem 1.
- `Papers/arxiv_2407_13015/Theorem1Entire.lean`: Construction of the uncountable entire family
  `exists_uncountable_entire_exceptionalSet` of transcendental entire functions taking algebraic
  values on `S` and transcendental values on `(ℚ̄ ∩ B(0, ρ)) \ S`, together with Remark 2
  (`isEntire_exists_polynomial_of_finite_zeros`,
  `isEntire_not_isTranscendentalAnalytic_iff_exists_polynomial`).
- `Papers/arxiv_2407_13015/Theorem1.lean`: Finite-radius auxiliary series and full proof of
  Theorem 1 (`theo1`, `theo1_of_full_conjClosed`) for both `ℚ_ρ[[z]]` and `ℤ_ρ[[z]]` (`1 ≤ ρ`).
- `Papers/arxiv_2407_13015/DensePerturbation.lean`: Theorem 3 (`theo3`) on dense-coefficient
  perturbations interpolating into dense target sets, and its deduction of Theorem 2 (`theo2`) for
  `ℚ̄_ρ[[z]]`.

## Formalized Results

| Paper Item (`main.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Definitions (`main.tex:188-215`, `222-224`, `284-286`) | `exceptionalSet`, `isTranscendentalAnalytic`, `isAlgebraicOverSubfield`, `isAlgebraicOfDegree`, `isConjClosedInBall`, `algSubfield`, `ratSet`, `intSet` |
| Theorem 1 (`theo1`, `main.tex:222-224`, `347-458`) | `theo1`, `theo1_of_full_conjClosed` |
| Theorem 2 (`theo2`, `main.tex:229-231`, `530-540`) | `theo2` |
| Proposition 1 (`prop1`, `main.tex:241-276`) | `prop1` |
| Quadratic Remark (`main.tex:278-280`) | `prop1_remark_quadratic`, `prop1_remark_quadratic_witness` |
| Lemma 1 (`main.tex:284-310`) | `lemma1_algebraic_descent` |
| Corollary 1 (`c1`, `main.tex:314-316`) | `corollary1_countable_algebraic` |
| Lemma 2 (`Bugeaud`, `main.tex:320-332`) | `bugeaud_conjugate`, `bugeaud_conjugate_rpow`, `bugeaud_conjugate_pow`, `bugeaud_nonconjugate` |
| Lemma 3 (`HeightPoly`, `main.tex:336-343`) | `height_pow_le`, `height_mul_le`, `height_sum_le`, `height_sum_le_of_degree_le`, `height_prod_le_of_degree_le` |
| Remark 2 (`main.tex:460-462`) | `isEntire_exists_polynomial_of_finite_zeros`, `isEntire_not_isTranscendentalAnalytic_iff_exists_polynomial`, `exists_uncountable_entire_exceptionalSet` |
| Theorem 3 (`theo3`, `main.tex:468-528`) | `theo3` |
