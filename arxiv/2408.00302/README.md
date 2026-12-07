# New and General Type Meromorphic $1$-Forms on Curves (`arXiv:2408.00302`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Partha Kumbhakar, *New and General Type Meromorphic $1$-forms on Curves* (`arXiv:2408.00302v2`, `NGADE.tex`).

## Source & Attribution

- **Title**: *New and General Type Meromorphic $1$-forms on Curves*
- **Author(s)**: Partha Kumbhakar
- **Copyright**: Copyright © 2024–2025 Partha Kumbhakar (retained under CC BY 4.0; 2024 arXiv preprint, 2025 journal publication).
- **Source**: https://arxiv.org/abs/2408.00302v2 (`arXiv:2408.00302v2`, 2024 preprint); published 2025 in *Communications in Algebra*, DOI: https://doi.org/10.1080/00927872.2025.2569453
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every formalized theorem and lemma in `Papers.arxiv_2408_00302` (as well as the supporting Kähler-differential divisor and residue infrastructure in `PaperLib.FieldTheory.FunctionField.KaehlerDivisor`) is proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero open-conjecture hypotheses.
- All declarations for this paper live strictly inside `namespace Papers.arxiv_2408_00302` on canonical curve, function-field, Kähler-differential, Riemann–Roch, and elliptic/hyperelliptic carriers.
- **Section 2.1 and Section 5.1 scope**: Section 2.1 summarizes literature results on the Hurwitz realization problem for $\mathbb{P}^1$ (polynomial realizability `[RT65]`, Laurent realizability `[PF09]`, and degree tables `[Zhe06]`), while Section 5.1 states Algorithm 5.1 as an informal 8-step procedure consulting realizability tables. In Lean, we formalize the exact mathematical structure of `AbstractBranchData` and its realizability (`branchData_degree_two_isRealizable`, `branchDataFourThree_not_isRealizable`), all necessary conditions for general-type pullbacks (`algorithm_pullback_necessary`, `algorithm_pullback_necessary_p1`), Step 2 divisibility and single-zero strict exclusion (`algorithm_step2_single_zero`, `algorithm_step2_single_higherPole_divides`), Laurent-polynomial applicability (`laurentPoly_applicable_cases`, `not_isWeierstrassType_on_p1`), and all worked applications (Examples 5.1–5.3, declared as `example_5_2`–`example_5_4`), rather than an executable global decision procedure relying on external Hurwitz classification tables.
- Statements where `NGADE.tex` requires side-condition refinements or repairs are accompanied by compiling counterexamples and repaired theorems documented in [Formalization Notes](#formalization-notes).

## Module Map

- `Papers/arxiv_2408_00302.lean` (`Papers.arxiv_2408_00302`): entry module re-exporting all submodules below.
- `Papers/arxiv_2408_00302/Defs.lean`: core definitions for `kdiv`, `kord`, `kres`, `omegaDivisor`, zero/pole finsets, `pullbackDifferential`, `restrictPlace`, `ramificationIndex`, `IsOld`, `IsNew`, `IsExactType`, `IsExponentialType`, `IsWeierstrassType`, `IsGeneralType`, `IsEllipticCurve`, `IsHyperellipticCurve`, and `hurwitzSet`.
- `Papers/arxiv_2408_00302/RatFuncBridge.lean`: function-field bridge for `projectiveLineCurve C`, `p1OfRatFunc`, `p1X`, `p1Dx`, `p1Point`, `p1Infty`, partial-fraction existence, `Ω(D)` divisor realization on `ℙ¹`, and Hurwitz `AbstractBranchData`.
- `Papers/arxiv_2408_00302/Pullback.lean`: Lemmas 3.1–3.2, Proposition 3.3, Propositions 3.5–3.6, Lemma 4.1, repaired Remark 4.2, and Lemma 4.10.
- `Papers/arxiv_2408_00302/EllipticHyperelliptic.lean`: `OddModel`, existence of odd-degree models for arbitrary elliptic (`g = 1`) and hyperelliptic (`g ≥ 2`) curves, explicit models `E₀` and `H₀`, uniformizers, hyperelliptic involution, and Section 2.2 differential divisor and residue formulas.
- `Papers/arxiv_2408_00302/HigherPoleFamilies.lean`: Theorem 1.1 (`main_higher_poles` and its `ℙ¹`, elliptic, and hyperelliptic cases).
- `Papers/arxiv_2408_00302/RatFuncForms.lean`: Corollary 3.4 (with constant-case fix and counterexample), degree-2 realizability, and `{{3, 1}, {2, 2}, {2, 2}}` non-realizability.
- `Papers/arxiv_2408_00302/CurveExamples.lean`: Remark 4.2 counterexample, Examples 4.3, and Remark 4.8 elliptic `Ω(D)` witness.
- `Papers/arxiv_2408_00302/CurveExamplesHyperelliptic.lean`: Examples 4.4 (elliptic) and Examples 4.5 (hyperelliptic).
- `Papers/arxiv_2408_00302/Applications.lean`: Section 5.1 algorithm soundness, Step 2 divisibility/strictness, and Laurent-polynomial applicability.
- `Papers/arxiv_2408_00302/ApplicationsExamples.lean`: Examples 5.1–5.3 (declared as `example_5_2`–`example_5_4`) and Step 2 single higher-pole counterexample.
- `Papers/arxiv_2408_00302/SimplePoleCriteria.lean`: Proposition 2.2, Theorem 1.2 (plus residue-value-set counterexample and hyperelliptic sharpness), Corollary 1.3, Remark 4.6, and Example 4.7.
- `Papers/arxiv_2408_00302/ExplicitCriteria.lean`: Propositions 5.4 and 5.6 and Examples 5.5 and 5.7 (declared as `proposition_5_5`, `proposition_5_7`, `example_5_6_*`, and `example_5_8_*`, including counterexamples and repaired criteria).
- `Papers/arxiv_2408_00302/DimensionCounterexamples.lean`: Section 4.2 explicit divisor families (`p1DivisorForm`, `oddModelDivisorForm`) and counterexamples (`ℙ¹` and elliptic) refuting Theorem 4.11's `n ⌊m/2⌋` lower bound.
- `Papers/arxiv_2408_00302/DimensionBounds.lean`: Proposition 4.9 (complete `ℙ¹` classification for `Ω(D)`) and sharp repaired Theorem 4.11 (`dim_thm_repaired_general` and `ℙ¹`/elliptic/hyperelliptic specializations attaining `min n (m / 2)`).
- Supporting library module: `PaperLib.FieldTheory.FunctionField.KaehlerDivisor` (`PaperLib/FieldTheory/FunctionField/KaehlerDivisor.lean`).
- **Path / naming note**: The Lean 4 module directory and namespace use underscores (`Papers/arxiv_2408_00302/`, `Papers.arxiv_2408_00302`) to conform to Lean 4 identifier rules, whereas the package identifier and attribution headers in the `.lean` source files use the hyphenated arXiv slug (`arxiv-2408.00302`); both refer to this `README.md` at the package root.

## Source-to-Lean Correspondence

| `NGADE.tex` reference | Module | Lean declaration(s) |
| :--- | :--- | :--- |
| §1 (L67–85) Type & new/old defs | `Defs.lean` | `IsPullback`, `IsOld`, `IsNew`, `IsExactType`, `IsExponentialType`, `IsWeierstrassType`, `IsGeneralType` |
| Theorem 1.1 (L116–118, L430–434) | `HigherPoleFamilies.lean` | `main_higher_poles_p1`, `main_higher_poles_oddModel`, `main_higher_poles_elliptic`, `main_higher_poles_hyperelliptic`, `main_higher_poles` |
| Theorem 1.2 & sharpness (L123–133, L474–483) | `SimplePoleCriteria.lean` | `isNew_and_isGeneralType_of_simplePoles_residues`, `main_simple_poles_sharpness_oddModel`, `main_simple_poles_sharpness`, `main_simple_poles_set_counterexample` |
| Corollary 1.3 & `[0]+[∞]` ex. (L136–142, L500–501) | `SimplePoleCriteria.lean`, `DimensionBounds.lean` | `corollary_1_3_i`, `corollary_1_3_ii`, `not_exists_isGeneralType_omegaDivisor_p1_two_simple` |
| §2.1 Hurwitz branch data (L172–195) | `RatFuncBridge.lean`, `RatFuncForms.lean` | `AbstractBranchData`, `branchDataOfHom`, `branchData_degree_two_isRealizable`, `branchDataFourThree_not_isRealizable` |
| §2.2 Prop. 2.2 & Miranda existence (L205–210, L500) | `RatFuncBridge.lean`, `SimplePoleCriteria.lean` | `exists_omega_div_eq_on_p1`, `exists_differential_simplePoles_residue`, `exists_differential_single_double_pole` |
| §2.2 Models & formulas (L214–257) | `EllipticHyperelliptic.lean` | `OddModel`, `exists_oddModel_of_isEllipticCurve`, `exists_oddModel_of_isHyperellipticCurve`, `OddModel.meromorphicForm`, `OddModel.kord_meromorphicForm_ordinary_eq`, `OddModel.kord_meromorphicForm_ordinary_simplePole`, `OddModel.kord_meromorphicForm_ordinary_higherPole`, `isOld_meromorphicForm_of_even` |
| Lemma 3.1 (L270–277) | `Pullback.lean` | `ord_pullbackDifferential_add_one` |
| Lemma 3.2 (L279–295) | `Pullback.lean` | `obv_simple_pole`, `obv_higher_pole`, `obv_zero`, `obv_fiber_mul`, `obv_fiber_div`, `obv_fiber_kord_eq`, `obv_residue` |
| Proposition 3.3 (L309–319) | `Pullback.lean` | `key_proposition_exact`, `key_proposition_exponential`, `key_proposition_weierstrass`, `isGeneralType_of_higherPole_kres_ne_zero`, `isGeneralType_of_higherPole_of_simplePole` |
| Corollary 3.4 (L323–337) | `RatFuncForms.lean` | `isExactType_p1_iff_partialFraction`, `isExactType_and_isNew_p1_iff`, `isExponentialType_p1_iff_partialFraction`, `rat_aut_exact_new_constant_counterexample` |
| Proposition 3.5 (L340–344) | `Pullback.lean` | `isGeneralType_of_pullback`, `zerosFinset_nonempty_of_isGeneralType` |
| Proposition 3.6 (L345–353) | `Pullback.lean` | `degree_le_of_isGeneralType`, `degree_le_of_isGeneralType_rat` |
| §4.1 Riemann–Hurwitz & `𝔇(n)` (L368–373) | `Pullback.lean`, `Defs.lean` | `sum_ramificationIndex_sub_one_le_riemann_hurwitz`, `ramificationIndex_le_two_mul_genus_sub_one`, `hurwitzSet` |
| Lemma 4.1 (L379–414) | `Pullback.lean` | `isNew_and_isGeneralType_of_simplePoles_nonempty`, `isNew_and_isGeneralType_of_no_simplePoles` |
| Remark 4.2 `(i)^*` (L416–418) | `CurveExamples.lean`, `Pullback.lean` | `remark_zeros_hurwitz_counterexample`, `isNew_and_isGeneralType_of_zeros_hurwitz` |
| Examples 4.3 (L442–451) | `CurveExamples.lean` | `example_4_3_i`, `example_4_3_ii` |
| Examples 4.4 (L455–461) | `CurveExamplesHyperelliptic.lean` | `example_4_4_i`, `example_4_4_ii` |
| Examples 4.5 (L463–471) | `CurveExamplesHyperelliptic.lean` | `example_4_5_i`, `example_4_5_ii` |
| Remark 4.6 (L484–486) | `SimplePoleCriteria.lean` | `remark_4_6_counterexample`, `remark_4_6_repaired`, `remark_4_6_repaired_witness`, `remark_4_6_smul_rat` |
| Example 4.7 (L487–495) | `SimplePoleCriteria.lean` | `example_4_7_i`, `example_4_7_ii_counterexample`, `example_4_7_ii_duplicate_point_counterexample`, `example_4_7_ii_pairwise_counterexample`, `example_4_7_ii_repaired` |
| Remark 4.8 (L503–505) | `CurveExamples.lean` | `remark_omegaDivisor_elliptic_witness` |
| Proposition 4.9 (L508–537) | `DimensionBounds.lean` | `omegaDivisor_p1_zero_eq_bot`, `omegaDivisor_p1_ofPoint_eq_bot`, `not_exists_isGeneralType_omegaDivisor_p1_two_simple`, `not_exists_isGeneralType_omegaDivisor_p1_single_higher`, `exists_isNew_isExactType_omegaDivisor_p1_single_higher`, `exists_isNew_and_isGeneralType_omegaDivisor_p1` |
| Lemma 4.10 (L544–551) | `Pullback.lean` | `isNew_and_isGeneralType_dim_count`, `isNew_and_isGeneralType_dim_count_of_ne_rat_mul` |
| §4.2 Families (1)–(3) (L556–567) | `DimensionCounterexamples.lean` | `p1DivisorForm`, `p1DivisorForm_mem_omegaDivisor`, `p1DivisorForm_unguarded_z0_one_not_mem_omegaDivisor`, `kres_p1DivisorForm_S`, `kres_p1DivisorForm_R`, `OddModel.oddModelDivisorForm`, `OddModel.oddModelDivisorForm_mem_omegaDivisor`, `OddModel.kres_oddModelDivisorForm_S_add`, `OddModel.kres_oddModelDivisorForm_S_add_sq`, `OddModel.kres_oddModelDivisorForm_S_eq`, `OddModel.kord_oddModelDivisorForm_leading_inftyPlace` |
| Theorem 4.11 (L575–585) | `DimensionCounterexamples.lean`, `DimensionBounds.lean` | `dim_thm_p1_counterexample`, `dim_thm_elliptic_counterexample`, `dim_thm_repaired_general`, `dim_thm_p1_repaired`, `dim_thm_elliptic_repaired`, `dim_thm_hyperelliptic_repaired` |
| §5.1 Algorithm & Laurent forms (L609–635) | `Applications.lean`, `ApplicationsExamples.lean` | `algorithm_pullback_necessary`, `algorithm_pullback_necessary_p1`, `algorithm_step2_single_zero`, `algorithm_step2_single_higherPole_divides`, `algorithm_step2_single_higherPole_counterexample`, `IsLaurentPolynomial`, `not_isWeierstrassType_on_p1`, `laurentPoly_applicable_cases` |
| Examples 5.1–5.3 (L639–721) | `ApplicationsExamples.lean` | `example_5_2`, `example_5_3`, `example_5_4` |
| Proposition 5.4 (L737–741) | `ExplicitCriteria.lean` | `proposition_5_5` |
| Example 5.5 (L743–748) | `ExplicitCriteria.lean` | `example_5_6_i`, `example_5_6_ii_counterexample`, `example_5_6_ii_repaired`, `example_5_6_iii` |
| Proposition 5.6 (L749–756) | `ExplicitCriteria.lean` | `proposition_5_7` |
| Example 5.7 (L757–768) | `ExplicitCriteria.lean` | `example_5_8_counterexample`, `example_5_8_repaired` |

## Formalization Notes

This document records statement discrepancies and precision refinements observed while formalizing Partha Kumbhakar, *New and General Type Meromorphic $1$-forms on Curves* (`arXiv:2408.00302v2`, `NGADE.tex`, 2024 preprint; published 2025, DOI `10.1080/00927872.2025.2569453`). Each mathematical discrepancy below is backed by a compiling counterexample and a repaired formulation in the Lean development.

### 1. Theorem 1.2: Place-Indexed vs. Value-Set Residue Independence (`NGADE.tex:123–125`)

- **Statement in source**: Theorem 1.2 asks that "no subset with $2g + 2$ distinct elements of the set of nonzero residues is linearly dependent over $\mathbb{Q}$."
- **Formalization note**: Reading "the set of nonzero residues" as a set of scalar values collapses repeated residues at distinct poles. On $\mathbb{P}^1$ ($g = 0$), $\omega = \left(\frac{2x}{x^2 - 1} + \sqrt{2}\,\frac{2x}{x^2 - 4}\right) dx$ has $5$ simple poles ($1, -1, 2, -2, \infty$) with nonzero residues, and its *value set* $\{1, \sqrt{2}, -2 - 2\sqrt{2}\}$ has every $2$-element subset $\mathbb{Q}$-linearly independent, yet $\omega$ is old (pulling back from $\frac{dx}{x-1} + \sqrt{2}\,\frac{dx}{x-4}$ along $x \mapsto x^2$). Requiring $\mathbb{Q}$-linear independence on every $(2g + 2)$-element subset of the *places* with nonzero residues (`nonzeroResFinset`) yields the valid theorem.
- **Lean witnesses**: `main_simple_poles_set_counterexample` and `isNew_and_isGeneralType_of_simplePoles_residues` in `SimplePoleCriteria.lean`.

### 2. Corollary 3.4(i): Missing Constant Case for Exact and New Forms (`NGADE.tex:327`)

- **Statement in source**: Corollary 3.4(i) states that $(\mathbb{P}^1, dx/g(x))$ is exact and new if and only if $1/g(x) = d/(x - c)^2$ for some $c, d \in C$.
- **Formalization note**: The nonzero constant differential $\omega = d\,dx$ ($d \in C \setminus \{0\}$) corresponds to $h(x) = d$ with empty pole part; it is exact ($\omega = d(dx)$) and new (having a single double pole at $\infty$), even though $d$ is not of the form $d'/(x - c)^2$ (and $d \neq 0$ is needed for non-degeneracy).
- **Lean witnesses**: `rat_aut_exact_new_constant_counterexample` and `isExactType_and_isNew_p1_iff` in `RatFuncForms.lean`.

### 3. Remark 4.2 (`(i)^*`): Hurwitz Threshold and Index Set (`NGADE.tex:416–418`)

- **Statement in source**: Remark 4.2 asserts that Lemma 4.1(i) remains valid when replacing the higher-pole condition by $u_i + 1 \in \mathfrak{D}(2g_X + r + n - 1)$ and $u_i \neq u_j$ ($1 \leq i \neq j \neq i \leq m$).
- **Formalization note**: Bounding $e_{P_i}$ via Riemann–Hurwitz requires tracking fibers over simple poles and higher poles (not zeros), yielding the threshold $2g_X + n + m - 1$ rather than $2g_X + r + n - 1$, and distinctness must hold on zeros ($r$ rather than $m$). On $\mathbb{P}^1$, pulling back $\eta = \frac{y^2\,dy}{(y + 27)^3}$ along $\phi(x) = x^4 - 4x^3$ gives $\omega = \frac{4 x^8 (x - 4)^2\,dx}{(x - 3)^5 (x^2 + 2x + 3)^3}$, which has $r = 2$ zeros of distinct orders $8, 2$ with $9, 3 \in \mathfrak{D}(2) = \mathfrak{D}(2g_X + r + n - 1)$, $n = 1$ simple pole ($\infty$), and $m = 3$ higher poles, yet is of general type and old.
- **Lean witnesses**: `remark_zeros_hurwitz_counterexample` in `CurveExamples.lean` and the sharp criterion `isNew_and_isGeneralType_of_zeros_hurwitz` in `Pullback.lean`.

### 4. Examples 4.4(ii) and 4.5(i)–(ii): Divisor and Pole-Count Mismatches (`NGADE.tex:459, 465–470`)

- **Example 4.4(ii) (`NGADE.tex:459`)**: On $E : y^2 = x^3 - 4x$, $\omega = \frac{(x-3)^2 x^{30}}{(x+2)^{10}(x-2)^{13}(x-5)^{12}} y\,dx$ has divisor $2[(3,\sqrt{15})] + 2[(3,-\sqrt{15})] + 62[(0,0)] - 24[(2,0)] - 18[(-2,0)] - 12[(5,\sqrt{105})] - 12[(5,-\sqrt{105})]$; the source swaps the coefficients $-24$ and $-18$ between $(2,0)$ and $(-2,0)$, and prints $(5, \sqrt{105})$ twice in place of $(5, -\sqrt{105})$. Verified in `example_4_4_ii` (`CurveExamplesHyperelliptic.lean`).
- **Example 4.5(i) (`NGADE.tex:465`)**: On $H : y^2 = x(x+1)(x+2)(x-2)(x-3)$, $\omega = \frac{(x-2)^3 (x+4)^{36} (x+5)^{36}}{x^{13} (x-1) (x-4)^{30} (x-5)^{32}} y\,dx$ also has zeros of order $2$ at the special points $(-1,0)$, $(-2,0)$, $(3,0)$ and a pole of order $6$ at $\infty$, giving $(r, n, m) = (8, 2, 6)$ rather than $(5, 2, 5)$. Verified in `example_4_5_i` (`CurveExamplesHyperelliptic.lean`).
- **Example 4.5(ii) (`NGADE.tex:468–469`)**: $\omega = \frac{x^{14}(x-1)^2}{(x+2)^8(x-2)^{10}} y\,dx$ also has zeros of order $2$ at $(-1,0), (3,0)$ and a pole of order $4$ at $\infty$, giving $(r, n, m) = (5, 0, 3)$ rather than $(3, 0, 2)$. Verified in `example_4_5_ii` (`CurveExamplesHyperelliptic.lean`).

### 5. Remark 4.6: $\mathbb{Q}$-Linear Combinations of Theorem 1.2 Forms (`NGADE.tex:484–486`)

- **Statement in source**: Remark 4.6 states that any $\mathbb{Q}$-linear combination $r_1\omega_1 + \cdots + r_n\omega_n$ ($r_i \in \mathbb{Q}$) of forms satisfying Theorem 1.2 is again new and of general type.
- **Formalization note**: Nonzero $\mathbb{Q}$-linear combinations can cancel residues at shared poles or admit new $\mathbb{Q}$-linear relations among residues (for instance, summing forms with disjoint poles whose residues span overlapping $\mathbb{Q}$-subspaces, such as $\omega_1(x) + \omega_1(-x)$ pulling back along $x \mapsto x^2$). On $\mathbb{P}^1$, taking $\omega_1, \omega_2$ with identical simple poles $\{1, 2, 3, \infty\}$ and Theorem 1.2 residues $(1, \alpha, \beta, -1-\alpha-\beta)$ and $(1, -\alpha, -\beta, -1+\alpha+\beta)$ (with $1, \alpha, \beta$ linearly independent over $\mathbb{Q}$) gives $\omega_1 + \omega_2 = \frac{2\,dx}{x - 1}$, which is of exponential type and old. The statement holds for a single nonzero rational scalar multiple (`remark_4_6_smul_rat`), or when the rational coefficients are not all zero and the residue $\mathbb{Q}$-subspaces $\mathrm{span}_{\mathbb{Q}}\{\mathrm{Res}_P(\omega_i)\}$ on the nonzero-coefficient summands are $\mathbb{Q}$-linearly independent (`iSupIndep` in `remark_4_6_repaired`, accompanied by the non-vacuity witness `remark_4_6_repaired_witness`).
- **Lean witnesses**: `remark_4_6_counterexample`, `remark_4_6_repaired`, `remark_4_6_repaired_witness`, and `remark_4_6_smul_rat` in `SimplePoleCriteria.lean`.

### 6. Example 4.7: Term Count, Distinct Points, and Residue Independence (`NGADE.tex:491–495`)

- **Statement in source**: Example 4.7 asserts that $\sum_{i=1}^n c_i \frac{du_i}{u_i} + dv$ with $u_i = a_i(x - b_i)^n$ ($n \in \mathbb{Z} \setminus \{0\}$, overloaded with the sum upper bound) and pairwise non-rational-multiple $c_i, c_j$ ($i \neq j$) is new and of general type, without requiring $n \geq 2$, distinct $b_i$, or full $\mathbb{Q}$-linear independence of $(c_i)$.
- **Formalization note**:
  1. *Term count ($n = 1$)*: For $n = 1$ and $v = 0$, $c_1 \frac{du_1}{u_1} = \frac{c_1 m_1}{x - b_1}\,dx$ has only two simple poles ($b_1$ and $\infty$) and is of exponential type and old.
  2. *Duplicate points ($n = 2$, $b_1 = b_2$)*: Even with $\mathbb{Q}$-linearly independent $c_1, c_2$, taking $b_1 = b_2$, $m_1 = m_2 = 1$, and $v = 0$ collapses $\omega$ to $\frac{c_1 + c_2}{x - b_1}\,dx$, which is again of exponential type and old.
  3. *Pairwise vs. full $\mathbb{Q}$-linear independence ($n \geq 2$, distinct $b_i$)*: Even with $n = 3$, distinct points $b = (1, -1, 0)$, $a_i = m_i = 1$, $v = 0$, and $c = (1, \alpha, -(1 + \alpha)/2)$ ($\alpha^2 = 2$, so every pair $c_i, c_j$ with $i \neq j$ is not a rational multiple), $\omega = \left(\frac{1}{x - 1} + \frac{\alpha}{x + 1} - \frac{1 + \alpha}{2x}\right) dx$ pulls back from $\eta = \left(\frac{1/2}{y - 2} + \frac{\alpha/2}{y + 2}\right) dy$ along the degree-$2$ morphism $\phi(x) = x + x^{-1}$, so $\omega$ is of general type and old.
  Requiring $n \geq 2$, distinct $b_i$, nonzero $a_i, m_i$, and full $\mathbb{Q}$-linear independence of $(c_i)$ yields a valid theorem (`example_4_7_ii_repaired`).
- **Lean witnesses**: `example_4_7_ii_counterexample`, `example_4_7_ii_duplicate_point_counterexample`, `example_4_7_ii_pairwise_counterexample`, and `example_4_7_ii_repaired` in `SimplePoleCriteria.lean`.

### 7. Proposition 4.9: Omitted Trivial Divisors on $\mathbb{P}^1$ (`NGADE.tex:508–510`)

- **Statement in source**: Proposition 4.9 states that $\Omega(\mathrm{D})$ on $\mathbb{P}^1$ contains a new and general type $1$-form for all effective $\mathrm{D}$ except $\mathrm{D} = R_1 + R_2$ and $\mathrm{D} = wS$ ($w \geq 2$).
- **Formalization note**: Since every nonzero $1$-form on $\mathbb{P}^1$ has $\deg(\mathrm{div}(\omega)) = -2$, $\Omega(0) = \{0\}$ and $\Omega([P]) = \{0\}$ also contain no new or general type $1$-forms. Including these two degree-$\leq 1$ exceptions makes the classification complete.
- **Lean witnesses**: `omegaDivisor_p1_zero_eq_bot`, `omegaDivisor_p1_ofPoint_eq_bot`, and `exists_isNew_and_isGeneralType_omegaDivisor_p1` in `DimensionBounds.lean`.

### 8. Section 4.2 Constructions: Polynomial Term, Residues, and $\infty$-Order (`NGADE.tex:557–567`)

- **Item (1) (`NGADE.tex:557`)**: For $z_0 = 1$ and $c \neq 0$, $c x^{z_0 - 2} = c x^{-1}$ introduces a simple pole at $0$ not bounded by $\mathrm{D}$ whenever $0 \notin \{R_i\} \cup \{S_j\}$; the polynomial term should appear only when $z_0 \geq 2$ (guarded in `p1DivisorForm`, with unguarded failure proved in `p1DivisorForm_unguarded_z0_one_not_mem_omegaDivisor` and `p1DivisorForm_unguarded_z0_one_counterexample`).
- **Items (2)–(3) (`NGADE.tex:562, 566`)**: For $\omega = (\cdots + \sum_{j=1}^{w_i} \frac{d_{ij}}{(x - x_{S_i})^j} + \cdots)\frac{dx}{y}$ at an ordinary point $S_i = (x_{S_i}, y_{S_i})$ ($y_{S_i} \neq 0$), the residue $\mathrm{Res}_{S_i}(\omega)$ carries the factor $y_{S_i}^{-1}$ from $dx/y$ and receives contributions from higher polar terms $d_{ij}$ ($j \geq 2$) via the Taylor expansion of $y^{-1}$ at $S_i$. Thus $\mathrm{Res}_{S_i}(\omega)$ is affine-linear in $d_{i1}$ with slope $y_{S_i}^{-1}$ (`OddModel.kres_oddModelDivisorForm_S_add`), receives an explicit contribution from $d_{i2}$ (`OddModel.kres_oddModelDivisorForm_S_add_sq`), equals $d_{i1} y_{S_i}^{-1}$ when $d_{ij} = 0$ for $j \geq 2$ (`OddModel.kres_oddModelDivisorForm_S_eq`), and refutes $\mathrm{Res}_{S_i}(\omega) = d_{i1}$ in both failure modes on $E_0$ (`OddModel.oddModelDivisorForm_res_counterexample`).
- **Item (3) (`NGADE.tex:566`)**: On a hyperelliptic curve $H$ of genus $g$, the order of $(x - x_P)^u \frac{dx}{y}$ at $\infty$ is $2g - 2 - 2u$ (so the pole order is at most $2u - 2g + 2 \leq 2u + 2g - 2$ for $g \geq 1$, rather than $2u + 2g - 2$), proved in `OddModel.kord_oddModelDivisorForm_leading_inftyPlace` and `OddModel.oddModelDivisorForm_mem_omegaDivisor`, with `OddModel.oddModelDivisorForm_infty_order_counterexample` refuting $v_{2g+2} = 2u + 2g - 2$ on $H_0$ at $g = 2, u = 0$ ($\mathrm{ord}_\infty(\omega) = 2 \neq -2$).
- **Lean witnesses**: `p1DivisorForm_unguarded_z0_one_not_mem_omegaDivisor`, `p1DivisorForm_unguarded_z0_one_counterexample`, `OddModel.kres_oddModelDivisorForm_S_add`, `OddModel.kres_oddModelDivisorForm_S_add_sq`, `OddModel.kres_oddModelDivisorForm_S_eq`, `OddModel.oddModelDivisorForm_res_counterexample`, `OddModel.kord_oddModelDivisorForm_leading_inftyPlace`, and `OddModel.oddModelDivisorForm_infty_order_counterexample` in `DimensionCounterexamples.lean`.

### 9. Theorem 4.11: Dimension Lower Bound $n\lfloor m/2 \rfloor$ and Uniform Threshold (`NGADE.tex:575–585`)

- **Statement in source**: For $\mathrm{D}$ on $\mathbb{P}^1$, $E$, or $H$ with $n \geq 1$, $m \geq 2$, and $w_i \geq s$ (the third element of $\mathfrak{D}(n + m + 1)$), Theorem 4.11 asserts the existence of a subspace $W \subseteq \Omega(\mathrm{D})$ of dimension at least $n \lfloor m/2 \rfloor$ whose nonzero elements are all new and of general type.
- **Formalization note**:
  1. *Dimension overclaim*: Linear combinations sharing higher poles $S_{2b-1}, S_{2b}$ across distinct simple poles $R_a$ do not keep residues at $\infty$ or simple poles bounded in a space of dimension $n \lfloor m/2 \rfloor$. On $\mathbb{P}^1$, the residue map to $\mathrm{Supp}(\mathrm{D})$ has image of dimension at most $\lvert \mathrm{Supp}(\mathrm{D}) \rvert - 1 = n + m$, so every subspace $W \subseteq \Omega(\mathrm{D})$ with $\dim W \geq n + m + 1$ intersects $\ker(\mathrm{Res})$ in a nonzero exact (hence non-general-type) form; for instance, for $n = 5, m = 4, z_0 = 1, w_i = 13$ (meeting the third element of $\mathfrak{D}(10)$), $n\lfloor m/2 \rfloor = 10$ equals the threshold where every $10$-dimensional subspace of $\Omega(\mathrm{D})$ contains a nonzero exact form. Analogously on $E_0 : y^2 = x^3 - 4x$ with $n = 10, m = 10, w = v = 32$, $\mathrm{Im}(d : \mathcal{L}(\mathrm{D}') \to \Omega(\mathrm{D}))$ has codimension at most $2n + 2m + 5 = 45 < 50 = n\lfloor m/2 \rfloor$, forcing every $50$-dimensional subspace to contain a nonzero exact form.
  2. *Threshold refinement*: Taking $\min(n, \lfloor m/2 \rfloor)$ pairs $(R_t, S_{2t}, S_{2t+1})$ with strictly increasing primes $q_t > 2g + n + m + 2$ satisfying $q_t + 1 \leq w_{2t+1}$ ensures disjoint supports and distinct pole orders across arbitrary nonzero linear combinations, giving a $\min(n, \lfloor m/2 \rfloor)$-dimensional subspace of new and general type $1$-forms.
- **Lean witnesses**: `dim_thm_p1_counterexample{,_nonvacuous}` and `dim_thm_elliptic_counterexample{,_nonvacuous}` in `DimensionCounterexamples.lean`; sharp repaired theorems `dim_thm_repaired_general`, `dim_thm_p1_repaired`, `dim_thm_elliptic_repaired`, and `dim_thm_hyperelliptic_repaired` in `DimensionBounds.lean`.

### 10. Algorithm 5.1 Step 2 and Examples 5.1–5.3 (`NGADE.tex:621, 665, 679, 684, 690, 717`)

- **Step 2 higher-pole exclusion (`NGADE.tex:621`)**: Step 2 states that when $\omega$ is general type with either a single zero or a single pole of order $\geq 2$ at $P$, the degree $d = \lvert \mathrm{ord}_P(\omega) + 1 \rvert$ can be excluded. This holds for a single *zero* (`algorithm_step2_single_zero`), where $\mathrm{ord}_Q(\eta) \geq 1$, but fails for a single *pole of order $\geq 2$*, because $\eta$ may have a double pole ($\mathrm{ord}_Q(\eta) = -2$, $\mathrm{ord}_Q(\eta) + 1 = -1$). Example 5.2 (declared as `example_5_3`) itself provides a counterexample: $\omega = \frac{2\,dx}{x^3(x^2 - 1)}$ has a unique higher pole at $0$ of order $-3$ and pulls back from $\frac{dx}{x^3 - x^2}$ along $\phi(x) = x^2$ of degree $d = 2 = \lvert -3 + 1 \rvert$.
- **Place and table typos in Examples 5.1–5.3 (`example_5_2`–`example_5_4`)**: Table 1 (`NGADE.tex:665`) writes $5$ instead of $2$ for the pole at $x = 2$; Example 5.2 (`example_5_3`, `NGADE.tex:679, 684`) writes $[i], [-i]$ and $\phi(\pm i) = 1$ in place of the roots $[1], [-1]$ of $x^2 - 1 = 0$; Example 5.3 (`example_5_4`) omits $dx$ (`NGADE.tex:690`) and writes $\mathrm{ord}_{a_2} = \mathrm{ord}_{a_2}$ for $\mathrm{ord}_{a_2} = \mathrm{ord}_{a_3}$ (`NGADE.tex:717`).
- **Lean witnesses**: `algorithm_step2_single_zero`, `algorithm_step2_single_higherPole_divides` (`Applications.lean`), `algorithm_step2_single_higherPole_counterexample`, `example_5_2`, `example_5_3`, `example_5_4` (`ApplicationsExamples.lean`).

### 11. Example 5.5(ii): Insufficient Nonzero-Coefficient Hypothesis (`NGADE.tex:745`)

- **Statement in source**: Example 5.5(ii) (declared as `example_5_6_ii_*`) asserts that $y' = a_2 y^2 + \cdots + a_n y^n$ with $(a_2, a_3) \neq (0, 0)$ is of general type and is new when $n - 1$ is prime.
- **Formalization note**: For $n = 3, a_2 = 0, a_3 = 1$, we have $(a_2, a_3) \neq (0, 0)$ and $n - 1 = 2$ prime, yet $y' = y^3$ corresponds to $\omega = \frac{dx}{x^3} = d\!\left(-\frac{1}{2x^2}\right)$, which is exact and old (pulling back from $\frac{dx}{2x^2}$ along $x \mapsto x^2$). Requiring $a_n \neq 0$ and at least one intermediate nonzero coefficient $a_k \neq 0$ ($2 \leq k < n$) with $n \geq 3$ and $n - 1$ prime yields a new and general type differential.
- **Lean witnesses**: `example_5_6_ii_counterexample` and `example_5_6_ii_repaired` in `ExplicitCriteria.lean`.

### 12. Example 5.7: Existential vs. Universal Divisor Condition (`NGADE.tex:762`)

- **Statement in source**: Example 5.7 (declared as `example_5_8_*`) introduces $M = \sum_{i,j} m_{ij}$, lets $s$ be a proper divisor of $M$, and states that $y' = (y - R)\prod_{i,j}(y - S_{ij})^{m_{ij}}$ is new and of general type if $s$ does not divide all multiplicity counts $r_i$.
- **Formalization note**: Failing to divide all $r_i$ for a single proper divisor $s$ does not exclude pullbacks of another proper-divisor degree $s' \mid M$. Taking $y' = y (y^2 - 1)^2 (y^2 - 4)^4$ gives $M = 12$ and multiplicity counts $r_1 = r_2 = 2$; although the proper divisor $s = 3$ does not divide $2$, the associated form $\omega$ is of general type and old, pulling back from $\frac{dy}{2y(y-1)^2(y-4)^4}$ along $x \mapsto x^2$ (degree $2 \mid 2$). Requiring that *every* proper divisor $1 < s < M$ of $M$ fails to divide some multiplicity count $r_k$ gives the valid criterion.
- **Lean witnesses**: `example_5_8_counterexample` and `example_5_8_repaired` in `ExplicitCriteria.lean`.
