# Description Complexity of Unary Structures in First-Order Logic with Links to Entropy (`arXiv:2406.02108`)

Complete Lean 4 formalization of Reijo Jaakkola, Antti Kuusisto, and Miikka Vilander, *Description Complexity of Unary Structures in First-Order Logic with Links to Entropy* (`arXiv:2406.02108`, June 2024; source `uusi_arxiv.tex`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems and zero open-conjecture hypotheses.

## Source & Attribution

- **Title**: *Description Complexity of Unary Structures in First-Order Logic with Links to Entropy*
- **Author(s)**: Reijo Jaakkola, Antti Kuusisto, Miikka Vilander
- **Copyright**: Copyright © 2024 Reijo Jaakkola, Antti Kuusisto, Miikka Vilander (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.02108v1 (`arXiv:2406.02108v1`); arXiv math.LO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

- **Canonical carriers**: Monadic vocabularies and models are represented directly as Mathlib `FirstOrder.Language` structures (`unaryLang τ` and `UnaryModel τ n := (unaryLang τ).Structure (Fin n)`), linked to `FirstOrder.Language.Formula` and `FirstOrder.Language.Sentence` via `UnaryFormula.toFormula` / `UnaryFormula.toSentence`. Probabilistic and information-theoretic proofs build on `Mathlib.Probability.Distributions.Bernoulli`, `TauCeti.Probability.Distributions.Binomial.Basic`, `PaperLib.Probability.Concentration.MultiplicativeChernoff`, `PaperLib.InformationTheory.Entropy.Shannon`, `Mathlib.Analysis.SpecialFunctions.Stirling`, and `PaperLib.Probability.CentralLimitTheorem.BinomialLocal`.
- **Standing conventions made explicit**: The paper assumes finite nonempty monadic vocabularies `τ = {P_1, ..., P_k}` (`[Fintype τ] [Nonempty τ]`), positive domain size `n ≥ 1` where `1/n` or `H_S(M)` normalization appears, and positive quantifier-rank bound `d ≥ 1`.
- **Non-theorem figures**: Figures `fig:entropy` and `fig:d-entropy` (`uusi_arxiv.tex:1172–1290`) are illustrative TikZ plots of the proved bounds in Section 6 and contain no additional mathematical definitions or claims.
- **Errata**: Three compiled-source discrepancies (one-sided phrasing of `≡_d` in Section 2, scaling of `δ(n)` in the proof of Lemma `lemma:random-model-is-balanced` in Section 5, and the missing feasibility condition `2^{|τ|} h ≤ n + 1` in Theorem `thm:d-lower` in Section 6) are documented with compiling Lean counterexamples and sharp repairs in [Formalization Notes](#formalization-notes).

## Module Structure

| Module | Paper Section | Key Contents |
| :--- | :--- | :--- |
| `Papers/arxiv-2406.02108/Syntax.lean` | Section 2 (`sec:preliminaries`) | `unaryLang`, `UnaryModel`, `UnaryIso`, `Isomorphic`, NNF syntax `UnaryFormula`, `size`, `quantifierRank`, `Realize`, `SatSentence`, translation to Mathlib `Formula`/`Sentence`, size-preserving `toPrenex`. |
| `Papers/arxiv-2406.02108/TypesAndEntropy.lean` | Section 2 (`sec:preliminaries`) | `UnaryType`, `typeOf`, `typeCount`, multinomial isomorphism-class cardinality, `equivD` and `equivD_iff_fo_d`, `equivDTuple`, `IsValidEquivDTuple`, `descriptionComplexity` `C(M)`, `dDescriptionComplexity` `C_d(M)`, `shannonEntropy` `H_S(M)`, `boltzmannEntropy` `H_B(M)`, `dBoltzmannEntropy` `H_B^d(M)`, counterexample `exists_equivDOneSided_not_symm`. |
| `Papers/arxiv-2406.02108/UpperBounds.lean` | Section 3 (`sec:upperbounds`, Part 1) | `cTau`, `sortedTypes`, `realizedTypes`, `maxTypeCount`, `secondMaxTypeCount`, `realizedSupportFormula`, parallel lower-bound counting sentence `phiLower` (`φ(T, m)`). |
| `Papers/arxiv-2406.02108/UpperBoundsMain.lean` | Section 3 (`sec:upperbounds`, Part 2) | Parallel upper-bound counting sentence `chiUpper` (`χ(T, m)`), defining sentences `phiModel` / `psiModel`, `descriptionComplexity_le_min`, `descriptionComplexity_le_two_mul_add_cTau`, `dDescriptionComplexity_le_general`, `dDescriptionComplexity_le_of_secondLargest_lt`, `dDescriptionComplexity_le_six_mul_sub_three_add_cTau`. |
| `Papers/arxiv-2406.02108/FormulaSizeGame.lean` | Section 4 (`sec:lower-bounds`) | Two-phase prenex formula size game `SamsonStrategy` / `SamsonWins` / `DelilahWins`, `game_characterizes_separation`, `quantifiers_ge_of_one_point_shift`, `delilahWins_atomicPhase_of_lt_two_mul_atomSet`, connected-component variable-graph argument, `three_mul_secondLargestTypeCount_sub_three_le_descriptionComplexity`, `three_mul_secondLargestTruncated_sub_three_le_classDescriptionComplexity`, `three_mul_secondLargestTruncated_sub_three_le_dDescriptionComplexity`. |
| `Papers/arxiv-2406.02108/ExpectedComplexity.lean` | Section 5 (`sec:expected-description-complexity`) | `expectedDescriptionComplexity`, `uniformModelProb`, `multiplicative_chernoff_two_sided_of_iIndepFun`, exact binomial marginal `uniformModelProb_typeCount_eq_binomial`, `IsBalancedAt`, `prob_balanced_ge`, `prob_balanced_chernoffRadius_ge`, `literalScaling_counterexample_random_model_is_balanced`, `expectedDescriptionComplexity_isEquivalent`. |
| `Papers/arxiv-2406.02108/Entropy.lean` | Section 6 (`sec:entropy`) | `boltzmannEntropy_div_le_shannonEntropy`, `shannonEntropy_sub_boltzmannEntropy_div_lt`, `shannonEntropy_isEquivalent_boltzmannEntropy_div`, `descriptionComplexity_gt_and_lt_of_shannonEntropy_gt`, `descriptionComplexity_lt_of_shannonEntropy_lt`, `evenTailMultinomial`, `exists_counterexample_d_lower`, `three_mul_sub_three_lt_dDescriptionComplexity_of_dBoltzmannEntropy_gt`, `dDescriptionComplexity_lt_of_dBoltzmannEntropy_lt`. |
| `Papers/arxiv-2406.02108.lean` | Umbrella | Re-exports all seven modules. |

## Paper-to-Lean Result Index

All declarations live in `namespace Papers.arxiv_2406_02108`.

| Paper Result (`uusi_arxiv.tex`) | Lean Declaration(s) | Status |
| :--- | :--- | :--- |
| Section 2: `M ≡_d M' ↔` same `FO_d` sentences (L587) | `equivD_iff_fo_d`, `equivD_iff_boundedRankEquiv` (`exists_equivDOneSided_not_symm`) | Formalized (symmetric repair; see [Formalization Notes](#formalization-notes)) |
| Section 2: Tuple characterization of `≡_d`-classes (L591) | `isValidEquivDTuple_iff`, `isomorphic_class_of_sum_eq_n` | Formalized |
| Theorem `thm:upper-bound` (L636): `C(M) ≤ min(3|π_ℓ| + c_τ, 6|π_{ℓ-1}| + c_τ)` | `descriptionComplexity_le_min` | Formalized |
| Corollary `cor:maximum-description-complexity` (L761): `C(M) ≤ 2n + c_τ` | `descriptionComplexity_le_two_mul_add_cTau` | Formalized |
| Theorem `thm:d-upper-bound` (L776): `C_d(M) ≤ 3d + 3m_r + c_τ`; `C_d(M) ≤ 6m_{t-1} + c_τ` (`m_{t-1} < d`) | `dDescriptionComplexity_le_general`, `dDescriptionComplexity_le_of_secondLargest_lt` | Formalized |
| Corollary (L819): `C_d(M) ≤ 6d - 3 + c_τ` | `dDescriptionComplexity_le_six_mul_sub_three_add_cTau` | Formalized |
| Theorem `thm:gameworks` (L856): Prenex formula size game characterization | `game_characterizes_separation`, `samsonWins_iff_exists_prenex`, `samsonWins_iff_exists_formula` | Formalized |
| Lemma `lem:quantifiers` (L886): `≥ |π_{ℓ-1}|` quantifiers needed | `quantifiers_ge_of_one_point_shift` | Formalized |
| Lemma `lem:qfreephase` (L904): Delilah wins atomic phase when `r < 2|Γ| - 1` | `delilahWins_atomicPhase_of_lt_two_mul_atomSet` | Formalized |
| Theorem `thm:lower-bound` (L938): `C(M) ≥ 3|π_{ℓ-1}| - 3` | `three_mul_secondLargestTypeCount_sub_three_le_descriptionComplexity` | Formalized |
| Corollary `cor:d-lower-bound` (L976): `C(M_{m}) ≥ 3m_{t-1} - 3` (and `C_d(M) ≥ 3m_{t-1} - 3`) | `three_mul_secondLargestTruncated_sub_three_le_classDescriptionComplexity`, `three_mul_secondLargestTruncated_sub_three_le_dDescriptionComplexity` | Formalized |
| Proposition `prop:chernoff-bound` (L995): Two-sided multiplicative Chernoff bound | `multiplicative_chernoff_two_sided_of_iIndepFun`, `binomial_two_sided_chernoff` | Formalized |
| Lemma `lemma:random-model-is-balanced` (L1005): `Pr[balanced] ≥ 1 - 2^{|τ|+1}/n` | `prob_balanced_ge`, `prob_balanced_chernoffRadius_ge`, `isLittleO_balancedRadius`, `literalScaling_counterexample_random_model_is_balanced` | Formalized (scaling repaired; see [Formalization Notes](#formalization-notes)) |
| Theorem (L1032): `𝔼_n[C] ~ 3n / 2^{|τ|}` | `expectedDescriptionComplexity_isEquivalent` | Formalized |
| Theorem `thm:entropy-connection` (L1081): Quantitative `H_S(M) - H_B(M)/n` bound | `shannonEntropy_sub_boltzmannEntropy_div_lt`, `boltzmannEntropy_div_le_shannonEntropy` | Formalized |
| Corollary (L1120): `H_S(M_n) ~ (1/n) H_B(M_n)` | `shannonEntropy_isEquivalent_boltzmannEntropy_div` | Formalized |
| Theorem `thm:entropy-lower-upper` (L1132): Two-sided `C(M)` bounds from high `H_S(M)` | `descriptionComplexity_gt_and_lt_of_shannonEntropy_gt` | Formalized |
| Theorem `thm:entropy-upper` (L1160): `C(M) < 6np + c_τ` from low `H_S(M)` | `descriptionComplexity_lt_of_shannonEntropy_lt` | Formalized |
| Theorem `thm:d-lower` (L1328): Lower bound on `C_d(M)` from `H_B^d(M)` | `three_mul_sub_three_lt_dDescriptionComplexity_of_dBoltzmannEntropy_gt`, `exists_counterexample_d_lower` | Repaired under `2^{|τ|} h ≤ n + 1` (see [Formalization Notes](#formalization-notes)) |
| Theorem `thm:d-upper` (L1338): `C_d(M) < 6h + c_τ` from `H_B^d(M) < log₂ binom(n, h)` | `dDescriptionComplexity_lt_of_dBoltzmannEntropy_lt` | Formalized |

## Formalization Notes

Source preprint: Reijo Jaakkola, Antti Kuusisto, and Miikka Vilander, *Description Complexity of Unary Structures in First-Order Logic with Links to Entropy*, `arXiv:2406.02108` (`uusi_arxiv.tex`, submitted 2024-06-04; the staged source records no separate arXiv version suffix).

All items below concern compiled text in `uusi_arxiv.tex` and are accompanied by compiling Lean 4 counterexamples on genuine `UnaryModel τ n` structures (`FirstOrder.Language.Structure (Fin n)` over `unaryLang τ`) together with sharp repaired theorems.

### 1. Section 2 (`uusi_arxiv.tex`, line 587): One-sided phrasing of `≡_d`

- **Compiled statement**: Section 2 defines the bounded-rank equivalence relation `≡_d` over `τ`-models of size `n` as: "`M ≡_d M'` iff for each `τ`-type `π` with `|π|_M < d`, we have that `|π|_M = |π|_{M'}`", and states that `M ≡_d M'` iff `M` and `M'` satisfy the same sentences of `FO_d[τ]`.
- **Discrepancy**: Taken literally as a one-sided implication (`|π|_M < d → |π|_M = |π|_{M'}`), the relation is neither symmetric nor equivalent to `FO_d`-elementary equivalence. For `τ = Unit` (`|τ| = 1`), `n = 2`, and `d = 1`, let `M` have type counts `(1, 1)` (one element satisfying `P` and one satisfying `¬P`) and `M'` have type counts `(2, 0)` (both elements satisfying `P`). Every type satisfies `|π|_M ≥ 1 = d`, so the one-sided condition holds vacuously for `(M, M')`, while `|∅|_{M'} = 0 < 1 = |∅|_M` violates it for `(M', M)`, and the `FO_1`-sentence `∃ x, ¬ P(x)` separates `M` from `M'`.
- **Formalization & repair**:
  - Counterexample: `Papers.arxiv_2406_02108.equivDOneSided` and `Papers.arxiv_2406_02108.exists_equivDOneSided_not_symm` (`Papers/arxiv-2406.02108/TypesAndEntropy.lean`).
  - Repaired definition: `Papers.arxiv_2406_02108.equivD` uses the intended symmetric characterization `(∀ π, |π|_M < d → |π|_M = |π|_{M'}) ∧ (∀ π, |π|_{M'} < d → |π|_{M'} = |π|_M)` (equivalently `min (|π|_M) d = min (|π|_{M'}) d` for every `π`), matching the tuple characterization in line 591 and `FO_d`-equivalence (`equivD_iff_fo_d`).

### 2. Section 5, proof of Lemma `lemma:random-model-is-balanced` (`uusi_arxiv.tex`, lines 1009–1014): Scaling of `δ(n)`

- **Compiled statement**: In the proof of Lemma `lemma:random-model-is-balanced`, for `μ := n / 2^{|τ|}` the proof sets `δ(n) := √(3 / 2^{|τ|} · ln(n) / n)` and asserts `2 e^{-δ(n)^2 μ / 3} = 2 n^{-1}` and `δ(n) μ = (√3 / (2^{|τ|} √(2^{|τ|}))) √(n ln n)`.
- **Discrepancy**: With `μ = n / 2^{|τ|}` and `δ(n) = √(3 ln(n) / (2^{|τ|} n))`, one obtains `δ(n)^2 μ / 3 = ln(n) / 2^{2|τ|}` rather than `ln(n)`, so `2 e^{-δ(n)^2 μ / 3} = 2 n^{-2^{-2|τ|}} > 2 n^{-1}` (and on `τ = Bool`, `n = 4`, `μ = 1`, `δ = √(3 ln 4 / 16) < 1`, we have `2 e^{-δ^2 μ / 3} > 2/4` while `Pr[|typeCount M ∅ - 1| ≥ δ μ] ≥ 37/64 > 2/4`). Moreover, even with the intended scaling `δ(n) = √(3 · 2^{|τ|} · ln(n) / n)`, the multiplicative Chernoff condition `δ(n) < 1` from Proposition `prop:chernoff-bound` holds only once `3 · 2^{|τ|} · ln(n) < n`.
- **Formalization & repair**:
  - Counterexample: `Papers.arxiv_2406_02108.literalScaling_counterexample_random_model_is_balanced` (`Papers/arxiv-2406.02108/ExpectedComplexity.lean`).
  - Under the corrected scaling `δ(n) = √(3 · 2^{|τ|} · ln(n) / n)`, the deviation radius is `chernoffRadius τ n = √(3 n ln(n) / 2^{|τ|}) = o(n)` (`isLittleO_chernoffRadius`), and the exact bound `1 - 2^{|τ|+1} / n` holds whenever `3 · 2^{|τ|} · ln(n) < n` (`prob_balanced_chernoffRadius_ge`).
  - Adding the sublinear term `(2/3) ln(n)` yields `balancedRadius τ n = √(3 n ln(n) / 2^{|τ|}) + (2/3) ln(n) = o(n)` (`isLittleO_balancedRadius`), for which the unrestricted upper-tail binomial Chernoff bound establishes the exact probability bound `1 - 2^{|τ|+1} / n` uniformly for all `n ≥ 1` (`prob_balanced_ge` in `Papers/arxiv-2406.02108/ExpectedComplexity.lean`). The main asymptotic theorem `𝔼_n[C] ~ 3n / 2^{|τ|}` (`expectedDescriptionComplexity_isEquivalent`) is unaffected.

### 3. Section 6, Theorem `thm:d-lower` (`uusi_arxiv.tex`, lines 1328–1334): Missing feasibility condition `2^{|τ|} h ≤ n + 1`

- **Compiled statement**: Theorem `thm:d-lower` states: "Let `h ∈ {1, ..., d - 1}`. If `H_B^d(M) > log binom(n; h, ..., h, n - (t - 1) h)`, then `C_d(M) > 3h - 3`." (Here `t = 2^{|τ|}`.)
- **Discrepancy**: The proof assumes that the tuple `(h, ..., h, d)` corresponds to a class whose largest type has count `n - (t - 1) h ≥ d` (or at least `≥ h`) and maximizes the multinomial coefficient among tuples whose second largest coordinate is at most `h`. Even when `(t - 1) h ≤ n` so the multinomial coefficient is well-defined and `d ≤ n`, the statement fails whenever `n < t h - 1`: the last entry `n - (t - 1) h` falls below `h - 1`, so a more balanced model with second largest coordinate strictly below `h` has strictly larger Boltzmann entropy than `log₂ binom(n; h, ..., h, n - (t - 1) h)`.
  Specifically, for `τ = Unit` (`t = 2`), `n = 12`, `d = 12`, and `h = 11` (so `1 ≤ h ≤ d - 1`, `d ≤ n`, and `(t - 1) h = 11 ≤ 12 = n`), the balanced `(6, 6)` model `M : UnaryModel Unit 12` has `≡_{12}`-class equal to its isomorphism class of size `binom(12, 6) = 924`, so
  `H_B^{12}(M) = log₂ 924 > log₂ 12 = log₂ binom(12; 11, 1)`,
  while `M`'s `≡_{12}`-class is defined by an explicit `FO_6` sentence of size `29`, giving `C_{12}(M) ≤ 29 < 30 = 3h - 3`.
- **Formalization & repair**:
  - Counterexample: `Papers.arxiv_2406_02108.exists_counterexample_d_lower` (`Papers/arxiv-2406.02108/Entropy.lean`).
  - Sharp repair: `Papers.arxiv_2406_02108.three_mul_sub_three_lt_dDescriptionComplexity_of_dBoltzmannEntropy_gt` proves Theorem `thm:d-lower` under the sharp condition `2^{|τ|} * h ≤ n + 1` (and `three_mul_sub_three_lt_dDescriptionComplexity_of_dBoltzmannEntropy_gt_of_le` states the immediate corollary under `2^{|τ|} * h ≤ n`).

### Note on Section 6, proof of Theorem `thm:entropy-connection` (`uusi_arxiv.tex`, lines 1098–1110)

The statement of Theorem `thm:entropy-connection` (`H_S(M) - H_B(M)/n < ((t - 1) log₂ √(2πn))/n - log₂(e)/(12n²) + t log₂(e)/(12n² + n)`) holds unconditionally for every nonempty finite vocabulary `τ`, every `n ≥ 1`, and every `M : UnaryModel τ n`, and is proved as stated in `shannonEntropy_sub_boltzmannEntropy_div_lt`. In the preprint's proof sketch, lines 1098–1101 apply Robbins' upper bound to `n!` and lower bound to `n_i!` (bounding `H_B(M)` from above rather than below) before inverting the direction in line 1110; the Lean proof applies Robbins' lower bound to `n!` and upper bound to each positive `n_i!`, together with the monotonicity of `(1/2) ln x + 1/(12 x)` on `[1, ∞)` and a direct check for monochromatic models.
