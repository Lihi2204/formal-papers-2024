# Formalization of `arXiv:2412.04612v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Dali Zangurashvili, *"The criteria for the uniqueness of a weight homomorphism of a baric algebra"* (`arXiv:2412.04612v2`, submitted 2024-12-05), verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

- **`PaperLib.LinearAlgebra.Matrix.StochasticGroup`** (`PaperLib/LinearAlgebra/Matrix/StochasticGroup.lean`):
  General-purpose theory of the row-stochastic and column-stochastic subgroups `Matrix.rowSumOneSubgroup` ($RS_n(R)$) and `Matrix.colSumOneSubgroup` ($CS_n(R)$) of `Matrix.GeneralLinearGroup n R`, their inverse-transpose group isomorphism `Matrix.rowSumOneSubgroupMulEquivColSumOneSubgroup`, and surjectivity of the row-sum map `Matrix.exists_gl_mulVec_one_eq` from $\mathrm{GL}_n(K)$ onto $K^n \setminus \{0\}$ over a field $K$ for nonempty finite $n$.
- **`PaperLib.Algebra.NonAssociative.BaricAlgebra`** (`PaperLib/Algebra/NonAssociative/BaricAlgebra.lean`):
  General-purpose theory of finite-dimensional (non-associative, non-unital) baric algebras over a field $K$, defining `NonAssocRing.IsBaric`, `NonAssocRing.weightHomSet`, `Module.Basis.structureConstants`, `Module.Basis.IsSemiNatural`, `Module.Basis.etheringtonSolutions`, Etherington's bijection `Module.Basis.weightHomEquivEtherington`, and Schafer's theorem `NonAssocRing.isBaric_iff_exists_isSemiNatural`.
- **`Papers.arxiv_2412_04612.EtheringtonCriteria`** (`Papers/arxiv_2412_04612/EtheringtonCriteria.lean`):
  Section 2 general criteria:
  - `proposition_2_1`, `proposition_2_2`, `corollary23` (Etherington's bijection and basis invariance)
  - `theorem_2_4`, `lemma_2_5` (Schafer's semi-natural basis characterization)
  - `theorem_2_6` (uniqueness of weight homomorphism via Etherington's system)
  - `lemma_2_8`, `lemma_2_9`, `corollary_2_10`, `remark_2_11_ker_sq_zero` (constant-solution and column-independent structure-constant criteria)
- **`Papers.arxiv_2412_04612.ExamplesAndDimension`** (`Papers/arxiv_2412_04612/ExamplesAndDimension.lean`):
  Section 2 constructions and low-dimensional results:
  - `HolgateCounterexampleBase`, `example_2_7_base_etherington_empty`, `holgateProdBasis`, `example_2_7_prod_unique_etherington`, `example_2_7_prod_unique_weightHom`, `example_2_7_snd_unique_weightHom`, `example_2_7_ker_not_nil`, `example_2_7_concrete_witness` (Example 2.7: a $3$-dimensional real baric algebra with a unique weight homomorphism $\pi_2$ whose kernel is not nil)
  - `TwoWeightExampleAlgebra`, `example_2_12_not_comm`, `example_2_12_etheringtonSolutions_eq`, `example_2_12_two_weightHoms` (Example 2.12: a $3$-dimensional non-commutative baric algebra with precisely two weight homomorphisms when $\operatorname{char}(K) \ne 2$)
  - `remark_2_13_two_dim_noncomm_unique_weightHom` (Remark 2.13: every $2$-dimensional non-commutative baric algebra has a unique weight homomorphism)
- **`Papers.arxiv_2412_04612.TransitionMatrices`** (`Papers/arxiv_2412_04612/TransitionMatrices.lean`):
  Section 3 transition-matrix criteria:
  - `transitionMatrix`, `basisOfTransitionMatrix`
  - `proposition_3_1`, `lemma_3_2`, `lemma_3_3_rowStochastic`, `lemma_3_3_colStochastic`, `theorem_3_4`
- **`Papers.arxiv_2412_04612.PullbackQuotient`** (`Papers/arxiv_2412_04612/PullbackQuotient.lean`):
  Section 4 pullback square, quotient bijection, and final criteria:
  - `NonzeroTuple`, `rowSumMap`, `rowSumMap_not_mul`, `lemma_4_1`
  - `SemiNaturalBasis`, `semiNaturalTransitionMap`, `inducedEtheringtonMap`, `lemma_4_2_commutes`, `lemma_4_2_unique`, `lemma_4_2_isPullback`, `corollary43`
  - `semiNaturalWeightMap`, `lemma_4_4`, `lemma_4_5`, `lemma_4_6`
  - `semiNaturalCosetSetoid`, `proposition47`
  - `corollary_4_8_equiv_iii_iv`, `corollary_4_8_imp_ii_of_iii`, `corollary_4_8_imp_i_of_iii`, `corollary_4_8_imp_ii_of_i`, `corollary_4_8_baric_equiv_i_ii`, `corollary_4_8_semiNatural_tfae`, `ZeroMulOneDimAlgebra`, `corollary_4_8_unrepaired_counterexample`

## Scope & Verification

All numbered propositions, theorems, lemmas, corollaries, examples, and remarks in Sections 2–4 of `arXiv:2412.04612v2` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

- **Tacit assumptions made explicit**:
  - Positive finite dimension (`[Nonempty ι]`, i.e., $n \ge 1$) is made explicit in `theorem_2_4`, `lemma_2_5`, `lemma_2_8`, `lemma_3_2`, `rowSumMap`, and Section 4 results involving $K^n \setminus \{0\}$.
  - `example_2_12_two_weightHoms` requires `[NeZero (2 : K)]` ($\operatorname{char}(K) \ne 2$) so that the two Etherington solutions $(1, 1, 1)$ and $(-1, 1, -1)$ are distinct.
  - `corollary_4_8_imp_ii_of_i` proves `(i) ⇒ (ii)` unconditionally, while `corollary_4_8_baric_equiv_i_ii` adds the missing hypothesis `NonAssocRing.IsBaric K A` for the equivalence `(i) ⇔ (ii)` when the reference basis `f` is arbitrary; see `## Formalization Notes` and `corollary_4_8_unrepaired_counterexample`.

## Formalization Notes

Source verified: `main.tex` (`arXiv:2412.04612v2`, Dali Zangurashvili, *"The criteria for the uniqueness of a weight homomorphism of a baric algebra"*).

### 1. Missing baric hypothesis in Corollary 4.8 (`(i) ⇔ (ii)`)

- **Location**: `main.tex`, Section 4, Corollary 4.8 (lines 414–432).
- **Original claim**: For an arbitrary basis $f_1, f_2, \dots, f_n$ of an algebra $A$ (without assuming $A$ is baric, in contrast to Theorem 3.4), Corollary 4.8 states that conditions (i) ($A$ has a unique weight homomorphism) and (ii) (for any semi-natural bases, their transition matrices to $f_1, \dots, f_n$ lie in the same left coset of $RS_n(K)$ in $\mathrm{GL}_n(K)$) are equivalent.
- **Mathematical issue**: When $A$ is not baric, the set $W$ of weight homomorphisms and the set $S$ of semi-natural bases are both empty ($W = \emptyset$ and $S = \emptyset$). Consequently, condition (ii) holds vacuously for all pairs of elements of $S$, whereas condition (i) is false because no weight homomorphism exists. (In the proof at line 428, Proposition 4.7 gives a bijection $S / {\sim} \simeq W$, so $|S / {\sim}| \le 1$ is equivalent to $|W| \le 1$, which implies $|W| = 1$ only when $W \ne \emptyset$, i.e., when $A$ is baric.)
- **Counterexample**: Let $A = \mathbb{R}$ equipped with the identically zero multiplication $x \cdot y = 0$ (`ZeroMulOneDimAlgebra` in `Papers/arxiv_2412_04612/PullbackQuotient.lean`), with standard basis $f_1 = 1$. Any algebra homomorphism $\omega : A \to \mathbb{R}$ satisfies $\omega(1)^2 = \omega(1 \cdot 1) = \omega(0) = 0$, hence $\omega(1) = 0$ and $\omega = 0$, so $A$ is not baric ($W = \emptyset$) and $S = \emptyset$. Condition (ii) holds vacuously while condition (i) fails; formalized in `Papers.arxiv_2412_04612.corollary_4_8_unrepaired_counterexample`.
- **Formalization**: The forward implication `(i) ⇒ (ii)` holds unconditionally (`Papers.arxiv_2412_04612.corollary_4_8_imp_ii_of_i`), and assuming `NonAssocRing.IsBaric K A` ($W \ne \emptyset$), the equivalence `(i) ⇔ (ii)` holds for every basis `f` (`Papers.arxiv_2412_04612.corollary_4_8_baric_equiv_i_ii`). (When `f` is semi-natural, $A$ is automatically baric by Theorem 2.4, so all four conditions `(i)`–`(iv)` are equivalent without an extra hypothesis; formalized in `Papers.arxiv_2412_04612.corollary_4_8_semiNatural_tfae`.)

## Source & Attribution

- **Title**: *The criteria for the uniqueness of a weight homomorphism of a baric algebra*
- **Author**: Dali Zangurashvili
- **Identifier & URL**: `arXiv:2412.04612v2` (submitted 2024-12-05), <https://arxiv.org/abs/2412.04612>
- **Copyright**: Copyright © 2024 Dali Zangurashvili.
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Warranty Disclaimer**: The original work and this adaptation are provided "as-is" without warranties or representations of any kind (see CC BY 4.0 Section 5, <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Adaptation Notice**: This Lean 4 formalization and accompanying documentation constitute an AI-generated adaptation of the original preprint, translating and formalizing its mathematical definitions, statements, examples, and proofs into Lean 4.
- **Non-Endorsement Notice**: No endorsement by the original author (Dali Zangurashvili) or affiliated institutions is implied.
