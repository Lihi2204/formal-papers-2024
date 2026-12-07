# Formalization of *Polynomial Divided Difference Operators Satisfying the Braid Relations*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Shaul Zemel's paper *"Polynomial Divided Difference Operators Satisfying the Braid Relations"* (`arXiv:2404.19395`), proving every compiled definition, lemma, proposition, theorem, corollary, and remark in `namespace Papers.arxiv_2404_19395` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems.

## Formalization Notes

**Source**: Shaul Zemel, *"Polynomial Divided Difference Operators Satisfying the Braid Relations"*, `arXiv:2404.19395v1` (`main.tex`, DOI `10.1007/s10801-026-01552-5`).

All discrepancies below refer strictly to the compiled LaTeX source (`main.tex`). Each item is paired with a formal counterexample and an adjusted formulation proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2404_19395`.

---

### 1. Second Introductory Theorem (`main.tex`:87–89)

- **Printed statement**:
  > *"Assume that $n \ge 4$, and that some of the $\pi_i$'s have vanishing $Q_0$ polynomials. Then all the non-degenerate $\pi_i$'s are $\mu\operatorname{Id}$ for some non-zero constant $\mu$, the consecutive intervals are as in the non-degenerate case with a Hecke algebra $\mathcal{H}_{\mu,0}$ (for some smaller value of $n$), and the isolated operators are of the form $f \mapsto \varphi_i \partial_i(\psi_i f)$ where $\partial_i(\varphi_i\psi_i) = \mu$."*
- **Note**: The word *"non-degenerate"* in the first clause is inverted: operators of the form $\mu \operatorname{Id}$ have $Q_0 = 0$ and are therefore *degenerate*, whereas the non-degenerate operators are precisely the isolated and interval operators. In addition, the standing hypotheses from Theorem 31 (that all $\pi_i$ are non-zero and satisfy the braid relations) are omitted from the introductory display.
- **Counterexample**: `Papers.arxiv_2404_19395.intro_thm2_literal_counterexample` (`ErrataAndNonVacuity.lean`) constructs over $\mathbb{Q}$ with $n = 4$ the non-zero braid-satisfying family $\pi = (\operatorname{Id},\; f \mapsto \partial_1(x_2 f),\; \operatorname{Id})$, which has $Q_0(\pi_0) = 0$ while $\pi_1$ is non-degenerate and not a scalar multiple of $\operatorname{Id}$.
- **Formalization**: `Papers.arxiv_2404_19395.intro_thm2_repaired` (`ErrataAndNonVacuity.lean`) and `Papers.arxiv_2404_19395.withvanQ0` (`HeckeClassification.lean`) prove the full equivalence under the non-vanishing and braid-relation hypotheses, where every operator with $Q_0 = 0$ (i.e., outside the non-scalar index set $I$) equals $\mu \operatorname{Id}$.

---

### 2. Remark 26, Case (2) Rows 3–4 and Characteristic-3 Reduction (`main.tex`:440)

- **Printed statement**: In Case (2) of Remark 26 (where $Q_0 = 0$ and $\widetilde{Q}_0 \neq 0$, with $\pi f = -a(y+b)f$ and $\widetilde{T}_{yz} = a(z+b)^2$), the third and fourth options for $\varpi f$ are printed with leading factor $a(z+b)$ instead of $a(y+b)$:
  $$a(z+b)(\zeta y + \overline{\zeta} z + b)\partial f - a\bigl(\zeta y + z + (1 + \zeta)b\bigr)f, \qquad a(z+b)(\overline{\zeta} y + \zeta z + b)\partial f - a\bigl(\overline{\zeta} y + z + (1 + \overline{\zeta})b\bigr)f,$$
  and the second characteristic-3 formula is printed as $a(z+b)(b-y-z)\partial f + a(y-z)f$.
- **Note**: The product $\widetilde{Q}_0(y,z)\widetilde{Q}_0(z,y) = a^2(y+b)(z+b)(y^2 - yz + z^2 + by + bz + b^2)$ yields two options with factor $a(z+b)$ (rows 1–2) and two options with factor $a(y+b)$ (rows 3–4). Using $a(z+b)$ in rows 3–4 fails the identity $\widetilde{T}_{yz} = \widetilde{Q}_0(y,z) + (y-z)\widetilde{R}_0(y,z)$ and violates the cubic braid relation $\pi\varpi\pi = \varpi\pi\varpi$.
- **Counterexamples**:
  - `Papers.arxiv_2404_19395.Qdegen_printed_row34_counterexample_zmod3` (`VanishingQ0.lean`) verifies over $\mathbb{F}_3$ ($a = 1, b = 0$) that the printed characteristic-3 formula $z(-y-z)\partial f + (y-z)f$ fails the cubic braid relation with $\pi f = -yf$.
  - `Papers.arxiv_2404_19395.Qdegen_printed_row3_counterexample_zmod7` (`VanishingQ0.lean`) verifies over $\mathbb{F}_7$ ($a = 1, b = 0, \zeta = 3$, where $\zeta^2 - \zeta + 1 = 0$) that the printed row 3 formula fails the cubic braid relation with $\pi f = -yf$.
- **Formalization**: `Papers.arxiv_2404_19395.Qdegen`, `Papers.arxiv_2404_19395.Qdegen_converse`, and `Papers.arxiv_2404_19395.Qdegen_charThree` (`VanishingQ0.lean`) prove both directions of Remark 26 with the sharp factor $a(y+b)$ in rows 3–4 and the characteristic-3 reduction $a(y+b)(b-y-z)\partial f + a(y-z)f$.

---

### 3. Proposition 33, Case (2) Formula (`main.tex`:535)

- **Printed statement**: Case (2) prints
  $$\pi f = \bigl(axy + (c+e)x + (b-e)x + d\bigr)\partial f + (b-c-e)f$$
  and $\widehat{\pi}f$ as a scalar multiple of $\bigl(axy + (c+e)x + (b-e)x + d\bigr)\partial f - ef$.
- **Note**: The coefficient $(b-e)$ multiplies $x$ instead of $y$ (comparing with the formula $Q_0(x,y) = axy + (c+e)x + (b-e)y + d$ in Remark 20 and the proof at `main.tex`:545). As literally printed, both directions of the equivalence fail: valid commuting pairs in Case (2) are missed, and operators formed from the printed formula fail both to belong to Theorem 19 and to satisfy the cubic braid relation.
- **Counterexamples**:
  - `Papers.arxiv_2404_19395.sameindex_printed_case2_forward_counterexample` (`ErrataAndNonVacuity.lean`) exhibits over $\mathbb{Q}$ ($n = 3$) a non-collinear commuting pair of Theorem 19 operators ($\pi f = y\partial_0 f + f$, $\widehat{\pi} f = y\partial_0 f$) excluded by all four literal cases.
  - `Papers.arxiv_2404_19395.sameindex_printed_case2_converse_counterexample` (`ErrataAndNonVacuity.lean`) exhibits at $(a,b,c,d,e,\lambda) = (1,2,1,2,0,1)$ over $\mathbb{Q}$ that the literal printed formula violates `IsMainOp` and fails the cubic braid relation on $n = 3$.
- **Formalization**: `Papers.arxiv_2404_19395.sameindex` (`SameIndexCommuting.lean`) proves the full characterization with the sharp polynomial $axy + (c+e)x + (b-e)y + d$ in Case (2).

---

### 4. Remarks Following Proposition 33 (`main.tex`:549, 551, 553)

Three prose remarks at the end of Section 5 omit edge cases:

1. **Invertibility in Case (1) in characteristic 2 (`main.tex`:549)**:
   - *Printed prose*: *"The operators from the first case in Proposition 32, which thus all commute with one another, are invertible in this sense when $b \neq c$ (since then $e$ equals neither $0$ nor $b-c$), and not otherwise."*
   - *Discrepancy*: While accurate when $\operatorname{char} K \neq 2$ (where $c - b + 2e = 0$ forces $e = 0$ when $b = c$), in characteristic $2$ the condition $c - b + 2e = 0$ holds for arbitrary $e$ whenever $b = c$; choosing $e \neq 0$ produces an invertible operator with $b = c$ and $\pi^2 = e^2 \operatorname{Id}$.
   - *Counterexample & sharp theorems*: `Papers.arxiv_2404_19395.remark_L549_char2_invertible_counterexample` (`ErrataAndNonVacuity.lean`, over $\mathbb{F}_2$ with $b = c = 0, e = 1$) and `Papers.arxiv_2404_19395.sameindex_case1_hecke_params_iff_of_two_ne_zero` / `sameindex_charTwo_iff` (`SameIndexCommuting.lean`).

2. **Commutation between Theorem 19 operators and vanishing-$T$ operators (`main.tex`:551)**:
   - *Printed prose*: *"As for commuting with the operators from Proposition 12, with vanishing $T$-polynomials, they can only commute with the operators from the first case in Proposition 32 (by the symmetry of $Q_0$ and the vanishing of $\partial R_0$), and they indeed commute if and only if the associated polynomial $R_i$ from that proposition is symmetric as well."*
   - *Discrepancy*: For a vanishing-$T$ operator $\widehat{\pi}f = \widehat{R}_0 s f$, the canonical polynomial is $\widehat{Q}_0 = -(x-y)\widehat{R}_0$, so $\partial \widehat{Q}_0 = -(\widehat{R}_0 + s\widehat{R}_0)$. When $\operatorname{char} K \neq 2$, the first criterion of Corollary 32 becomes $-Q_0(\widehat{R}_0 + s\widehat{R}_0) = -(x-y)\widehat{R}_0 \partial Q_0$; if $\partial Q_0 = 0$ and $\widehat{R}_0$ is symmetric and non-zero, then $-2 Q_0 \widehat{R}_0 = 0$, which is impossible for $Q_0 \neq 0$. Thus when $\operatorname{char} K \neq 2$, **no** non-zero vanishing-$T$ operator commutes with any Theorem 19 operator. Conversely, in characteristic $2$, both Extended Case (1) operators (with symmetric $\widehat{R}_0$) and Strict Case (2) operators (with suitable non-symmetric $\widehat{R}_0$) can commute with vanishing-$T$ operators.
   - *Counterexamples & sharp theorems*: `Papers.arxiv_2404_19395.degenT_commute_prose_counterexample_rat` (over $\mathbb{Q}$) and `Papers.arxiv_2404_19395.degenT_commute_strictCase2_zmod2` (over $\mathbb{F}_2$) in `ErrataAndNonVacuity.lean`; sharp characterizations `not_commute_main_degenT_of_two_ne_zero`, `commute_extCase1_degenT_charTwo_iff`, and `commute_strictCase2_degenT_charTwo_iff` in `SameIndexCommuting.lean`.

3. **Globally commuting families in Theorem 31 (`main.tex`:553)**:
   - *Printed prose*: The final paragraph states that from $\pi_i \varpi_j = \varpi_j \pi_i$ for consecutive indices, *"either $Q^0_{xy}$ with $\widetilde{Q}^0_{yz}$ vanish. Then, via Corollary 27, we obtain the case where one family only involved multiples of $\operatorname{Id}$, which trivially commute with all operators."*
   - *Discrepancy*: The consecutive-index condition implies only the *disjunction* $Q_0(\pi_i) = 0 \lor Q_0(\varpi_j) = 0$ for every adjacent pair $|i - j| = 1$. When both families belong to Theorem 31 with $n \ge 4$, the indices where $Q_0 \neq 0$ can be placed at distance $\ge 2$ in the two families, giving globally commuting families neither of which consists solely of scalar multiples of $\operatorname{Id}$. The conclusion that one family is scalar holds when at least one family has everywhere non-vanishing $Q_0$ (e.g., belongs to Theorem 19).
   - *Counterexample & sharp theorem*: `Papers.arxiv_2404_19395.commuting_withvanQ0_families_counterexample_n4` (`ErrataAndNonVacuity.lean`, over $\mathbb{Q}$ with $n = 4$) and `Papers.arxiv_2404_19395.exists_scalar_family_of_commute_of_ngeq4_of_forall_opQ0_ne_zero` (`SameIndexCommuting.lean`).

---

### 5. Minor Editorial / Cross-Reference Notes (Non-Mathematical)

For completeness, the compiled source contains a few minor typographical slips that do not affect any formalized theorem statement:
- `main.tex`:201 (Remark 9): cites Equation (2) where Equation (3) is intended.
- `main.tex`:549, 551, 553: cite Proposition 32 (referring to Corollary 32) where Proposition 33 is intended.
- `main.tex`:449 (proof of Corollary 27): prints $\pi_i f = r(x_{i-1}) f$ where $r(x_i) f$ is intended (the variable shared with $\pi_{i+1}$ is $x_{i+1}$, leaving $x_i$ as the left variable of $\pi_i$).

## Source & Attribution

- **Title**: *Polynomial Divided Difference Operators Satisfying the Braid Relations*
- **Author(s)**: Shaul Zemel
- **Copyright**: Copyright © 2026 Shaul Zemel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.19395 (`arXiv:2404.19395`); DOI: https://doi.org/10.1007/s10801-026-01552-5; Journal of Algebraic Combinatorics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Canonical carriers**: Multivariate polynomial rings `MvPolynomial (Fin n) K`, `MvPolynomial (Fin 2) K`, `MvPolynomial (Fin 3) K`, and univariate polynomials `Polynomial K` over arbitrary fields `[Field K]` (and `[CommRing R]` / `[IsDomain R]` where applicable); adjacent transpositions from `TauCeti.BraidGroup`; divided difference operators `MvPolynomial.adjDividedDiff` from `PaperLib.RepresentationTheory.QuiverHecke.DividedDifference`; and two-parameter type-$A$ Hecke algebras `TwoParameterHeckeAlgebra` from `PaperLib.RepresentationTheory.HeckeAlgebra.TwoParameterHecke`.
- **Formalization notes**: Several local printed typos and edge-case omissions in the compiled LaTeX (`main.tex`) are documented in [Formalization Notes](#formalization-notes) with formal counterexamples and sharp amended theorems, including Introductory Theorem 2 (`main.tex`:87–89), Remark 26 (`main.tex`:440), Proposition 33 Case (2) (`main.tex`:535), and the closing remarks of Section 5 (`main.tex`:549–553).
- **Joint non-vacuity**: `ErrataAndNonVacuity.lean` includes explicit witnesses on `Fin 4` and `Fin 5` over `ℚ` confirming that the hypotheses of `NonDegMainSpec` (Case (1) and Case (2)), `WithVanQ0Spec` (simultaneously exhibiting scalar complement, isolated index, and maximal interval), and `degenT` are jointly inhabited by non-degenerate families.

## Module Structure

| Module | Summary |
|:--- |:--- |
| `PaperLib.RepresentationTheory.HeckeAlgebra.TwoParameterHecke` | Paper-independent two-parameter Hecke algebra $\mathcal{H}_{\mu,\nu}(M)$ associated with any Coxeter matrix $M$ over a commutative ring $R$, with universal property `.lift` and type-$A$ specializations. |
| `Papers.arxiv_2404_19395.Defs` | Bivariate swap/divided-difference API, `pairEmbed`, `polDivDiffMap`, `IsPolDivDiffOp`, `∂ᵢ`-positivity (Definition 2), variable degree (Remark 3), and the bijection `divDiff2_bijOn_isPos2` (Lemma 4). |
| `Papers.arxiv_2404_19395.CanonicalForms` | Modified Leibniz rule (Lemma 1), the three canonical normalizations (Proposition 5), uniqueness of `T` (Corollary 6), quadratic braid commutation (Proposition 7), and univariate embeddings `univar0`/`univar1`. |
| `Papers.arxiv_2404_19395.CubicAndDegenerateT` | Triple embeddings, cubic braid expansion (Lemma 8), degeneracy criteria (Remark 9), `AlmostEqual` (Definition 10), Lemma 11, and vanishing-`T` classification (Proposition 12). |
| `Papers.arxiv_2404_19395.BivariateCriteria` | Lemma 14, Lemma 16, Lemma 17, Remark 18, Lemma 23, Lemma 24, and quadratic symmetric polynomial factorization over arbitrary fields. |
| `Papers.arxiv_2404_19395.NonDegenerate` | Proposition 13, Proposition 15, Theorem 19 (`main`, `main_spec`, `main_braid`), Remark 20, Remark 21, and Introductory Theorem 1 (`intro_thm1`). |
| `Papers.arxiv_2404_19395.VanishingQ0` | Lemma 22, Proposition 25 (forward, converse, char 3), repaired Remark 26 + printed-formula counterexamples over `ZMod 3` and `ZMod 7`, and Corollary 27. |
| `Papers.arxiv_2404_19395.HeckeAndProduct` | Operator composition (Lemma 28), Hecke quadratic criterion (Corollary 29), same-index commutation criterion (Corollary 32), and `TwoParameterHeckeAlgebra` lifts. |
| `Papers.arxiv_2404_19395.HeckeClassification` | Proposition 30, Theorem 31 (`withvanQ0`, `withvanQ0_hecke`), `n = 3` Hecke classification, and vanishing-`T` Hecke characterization (`degenT_hecke_iff`, `degenT_heckeLift`). |
| `Papers.arxiv_2404_19395.SameIndexCommuting` | Repaired Proposition 33 and sharp characterizations for the closing remarks of Section 5 (characteristic-2 behavior, commuting with isolated/vanishing-`T` operators, and globally commuting families). |
| `Papers.arxiv_2404_19395.ErrataAndNonVacuity` | `P = R = 0` canonical form (Remark after Corollary 6), counterexamples and repairs for compiled discrepancies in `## Formalization Notes`, and joint non-vacuity witnesses. |
| `Papers.arxiv_2404_19395` | Root umbrella re-exporting all 10 paper modules. |

## Paper-to-Lean Index

| Paper Item (`main.tex`) | Primary Lean Declaration(s) in `Papers.arxiv_2404_19395` |
|:--- |:--- |
| Intro Theorem 1 (L71–73) | `intro_thm1` |
| Intro Theorem 2 (L87–89) | `intro_thm2_literal_counterexample`, `intro_thm2_repaired` |
| Lemma 1 (L105–107) | `adjDividedDiff_mul`, `adjDividedDiff_mul_of_rename_transposition_eq` |
| Definition 2 (L114–116) | `IsPairPos`, `IsPos2`, `IsDivDiffPos`, `unique_pos_add_sym` |
| Remark 3 (L119–121) | `varDeg`, `degreeOf_one_eq_degreeOf_zero_of_isSymmetric`, `homog_le_two_mul_varDeg` |
| Lemma 4 (L124–126) | `divDiff2_bijOn_isPos2`, `existsUnique_isPos2_divDiff2_eq` |
| Proposition 5 (L138–140) | `existsUnique_firstForm`, `existsUnique_secondForm`, `existsUnique_thirdForm` |
| Corollary 6 & Remark (L160–167) | `polyT_eq_of_polDivDiffMap_eq`, `polDivDiffMap_zero_opT_zero_opR0`, `existsUnique_zero_P_R_form` |
| Proposition 7 (L172–174) | `commute_of_isPolDivDiffOp_of_dist_ge_two` |
| Lemma 8 (L186–188) | `mul_cubic_comp_left_eq`, `mul_cubic_comp_right_eq`, `cubicBraid_iff_coeffs_eq` |
| Remark 9 (L200–202) | `opQ0_eq_zero_iff_forall_eq_mul`, `opT_eq_zero_iff_forall_eq_mul_rename` |
| Definition 10 (L205–207) | `AlmostEqual`, `almostEqual_iff_exists_mul_eq` |
| Lemma 11 (L211–213) | `Qneq0` |
| Proposition 12 (L225–227) | `degenT`, `degenT_witness_n4` |
| Proposition 13 (L244–246) | `sfsigmaf` |
| Lemma 14 (L259–261) | `vanprod` |
| Proposition 15 (L276–278) | `lastcoeff` |
| Lemma 16 (L302–304) | `coeffT` |
| Lemma 17 & Remark 18 (L311–323) | `restonQR`, `valofnu`, `valofnu_cases` |
| Theorem 19 (L328–334) | `main`, `main_spec`, `main_braid`, `nonDegMainSpec_case1_witness_n4`, `nonDegMainSpec_case2_witness_n4` |
| Remarks 20, 21 (L346–358) | `otherforms_case1`, `otherforms_case2`, `lesselts_symm`, `lesselts_coincidences` |
| Lemma 22 (L363–365) | `Q0univ_right`, `Q0univ_left` |
| Lemma 23 (L380–382) | `fromsym`, `fromsym_right` |
| Lemma 24 (L395–397) | `eqsymprod` |
| Proposition 25 (L410–417) | `degenQ`, `degenQ_converse`, `degenQ_charThree` |
| Remark 26 (L439–441) | `Qdegen`, `Qdegen_converse`, `Qdegen_charThree`, `Qdegen_printed_row34_counterexample_zmod3`, `Qdegen_printed_row3_counterexample_zmod7` |
| Corollary 27 (L444–446) | `ngeq4sc` |
| Lemma 28 (L465–467) | `polDivDiffMap_firstForm_comp_firstForm`, `isPolDivDiffOp_comp`, `opQ0_comp`, `opR0_comp` |
| Corollary 29 (L475–477) | `hecke_iff_of_opQ0_ne_zero` |
| Proposition 30 & Remarks (L486–495) | `Hecke`, `hecke_factored_zero`, `hecke_inv_mul`, `hecke_mul_inv`, `isUnit_of_hecke_ne`, `hecke_zero_iff_cubicBraid_scalar` |
| Theorem 31 & Remarks (L498–517) | `withvanQ0`, `withvanQ0_hecke`, `case2_eq_factorOp`, `n3_hecke_classification`, `degenT_hecke_iff`, `degenT_heckeLift`, `withVanQ0Spec_witness_n5` |
| Corollary 32 (L522–524) | `commute_iff_of_isPolDivDiffOp` |
| Proposition 33 & Remarks (L531–553) | `sameindex`, `sameindex_translations`, `sameindex_case2_inv`, `sameindex_case1_hecke_params_iff_of_two_ne_zero`, `sameindex_charTwo_iff`, `commute_extCase1_factorOp_iff`, `not_commute_main_degenT_of_two_ne_zero`, `commute_extCase1_degenT_charTwo_iff`, `commute_strictCase2_degenT_charTwo_iff`, `exists_scalar_family_of_commute_of_ngeq4_of_forall_opQ0_ne_zero`, plus counterexamples in `ErrataAndNonVacuity.lean` |
