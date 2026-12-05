# Goppa Codes: Key to High Efficiency and Reliability in Communications (`arXiv:2404.08132v1`)

Lean 4 formalization of Behrooz Mosallaei, Farzaneh Ghanbari, Sepideh Farivar, and Vahid Nourozi, *Goppa Codes: Key to High Efficiency and Reliability in Communications*, `arXiv:2404.08132v1` (`access.tex`).

All declarations live in `namespace Papers.arxiv_2404_08132` and are verified strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope & Summary

- **Formalized in full (with repaired statements where needed)**:
  - Curve construction over finite fields `k` of cardinality `q ^ 2` (`Odd q`), pole orders at `P_∞`, genus `g = (q - 1) ^ 2 / 4`, different divisor, and canonical divisor `div(dx) = (2g - 2) P_∞` (`Curve.lean`).
  - Bijective classification and counting of `k`-rational places (`n_aff = (q ^ 3 + q) / 2`, `#𝒳(𝔽_{q^2}) = (q ^ 3 + q + 2) / 2`), Hasse–Weil maximality, principal divisor relation `div(x ^ ((q ^ 2 + 1) / 2) - x) = D - n_aff P_∞`, and disproofs of the stated upper bound `n ≤ (3 / 2)(q ^ 2 + 1)` (`RationalPoints.lean`).
  - Section 2.1 algebraic geometry codes `C_L(D, G)` and duals `C_Ω(D, G)`, designed distances, Hermitian inner product and dual wrappers, Weierstrass semigroup `H(P_∞) = ⟨q, (q + 1) / 2⟩`, disproof and sharp bases repairing `Lemma 3.1`, repairs and disproofs for `Proposition 3.4` `(1)–(5)`, and code equivalence (`Proposition 3.5`) (`RiemannRochBasis.lean`).
  - Section 4 `Lemma 4.1` (Ashikhmin–Knill quantum stabilizer construction from Hermitian self-orthogonal codes) in arbitrary characteristic (`p = 2` and `Odd p`) with a `q = 2` witness (`QuantumStabilizer.lean`).
- **Formally refuted key claims & omitted downstream results**:
  - `Lemma 3.2`, `Theorem 3.3`, and `Theorem 3.6` (`access.tex:214-220`) do not hold as stated and are formally refuted under standard Lean axioms in `HermitianRefutation.lean` (paired with a joint standing-hypothesis non-vacuity witness).
  - Downstream `Theorem 4.2`, `Example 4.3`, and `Example 4.4` rely strictly on `Theorem 3.3` and `Lemma 3.2` and are therefore **not formalized**.
  - Section 5 (`Conclusion`, `access.tex:351-357`) consists solely of application commentary with no mathematical claims; lines `222-320` in `access.tex` are `%`-commented out and excluded from the compiled manuscript.

## Formalization Notes

- `access.tex:141` writes `\mathbb{F}^n_{q^n}` in place of `\mathbb{F}_{q^2}^n`.
- `access.tex:153-157` defines `<a, b>_T` (`∑ a_i b_i^q`) and then refers to `<υ, c>_H` in `C^{⊥ T}`; `hermitianInnerT_eq_zero_iff` confirms equivalence of orthogonality with `CodingTheory.hermitianInner`.
- `access.tex:192` states "where `m` is a positive integer", yet item `(1)` of `Proposition 3.4` at `access.tex:194` considers `m < 0`; all dimension formulas are formalized over `m : ℤ`.
- `access.tex:211` writes `G' = G + (x^m)` in the proof of `Proposition 3.5` (whose support intersects `D` at points `(0, b)`); `isMonomialEquivalent_goppaEvalCode_sub_principal` formalizes the general monomial equivalence for principal shifts whose divisor avoids `supp(D)`.

Source: Behrooz Mosallaei, Farzaneh Ghanbari, Sepideh Farivar, Vahid Nourozi, *Goppa Codes: Key to High Efficiency and Reliability in Communications*, `arXiv:2404.08132v1` (`access.tex`).

All counterexamples and disproofs below are formalized in Lean 4 inside `namespace Papers.arxiv_2404_08132` strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), retaining every standing hypothesis of Section 3 (`k` finite of order `q ^ 2`, `Odd q`, irreducible curve equation `y ^ q + y = x ^ ((q + 1) / 2)`).

### 1. Rational Point-Count Upper Bound (`access.tex:161, 173, 344, 348`)

- **Compiled statement**: `access.tex:161` and `access.tex:173` assert `n = #𝒳(F_{q^2}) ≤ (3 / 2)(q^2 + 1)` (repeated as `n ≤ 15` for `q = 3` in `Example 4.3` at `access.tex:344` and `n ≤ 39` for `q = 5` in `Example 4.4` at `access.tex:348`), while simultaneously taking `D = P_1 + ⋯ + P_n` disjoint from `m P_∞`.
- **Note**: The curve `y ^ q + y = x ^ ((q + 1) / 2)` is Hasse–Weil maximal of genus `g = (q - 1) ^ 2 / 4` over `𝔽_{q^2}`, so `#𝒳(𝔽_{q^2}) = q ^ 2 + 1 + 2 g q = (q ^ 3 + q + 2) / 2`, and the number of affine `𝔽_{q^2}`-rational places (disjoint from `P_∞`) is `n_aff = (q ^ 3 + q) / 2`. Thus `#𝒳(𝔽_{q^2}) > (3 / 2)(q ^ 2 + 1)` holds for **every** odd prime power `q ≥ 3` (e.g. `16 > 15` at `q = 3`), and even `n_aff > (3 / 2)(q ^ 2 + 1)` holds for every odd `q ≥ 5` (e.g. `65 > 39` at `q = 5`). Moreover, because `supp(D) ∩ supp(m P_∞) = ∅`, `D` sums the `n_aff` affine rational places rather than all `#𝒳(𝔽_{q^2})` rational places.
- **Formal disproofs & repair**:
  - `Papers.arxiv_2404_08132.natCard_affinePoint_eq` (`= (q ^ 3 + q) / 2`)
  - `Papers.arxiv_2404_08132.natCard_degree_one_places` (`= (q ^ 3 + q + 2) / 2`)
  - `Papers.arxiv_2404_08132.not_natCard_rationalPlaces_le_three_halves`
  - `Papers.arxiv_2404_08132.not_natCard_affinePoint_le_three_halves`
  - `Papers.arxiv_2404_08132.witness_q3_points_and_genus`

### 2. Monomial Basis of `L(m P_∞)` — `Lemma 3.1` (`access.tex:165-171`)

- **Compiled statement**: `Lemma 3.1` claims that `{x^i y^j | i q + j (q + 1) / 2 ≤ m, 0 ≤ i, 0 ≤ j ≤ (q - 1) / 2}` is a basis of `L(m P_∞)`.
- **Note**: Because `(y)_∞ = ((q + 1) / 2) P_∞` while `[k(x, y) : k(x)] = q`, the linearly independent monomials modulo `y ^ q + y = x ^ ((q + 1) / 2)` require `0 ≤ j ≤ q - 1` (or symmetrically `0 ≤ i ≤ (q - 1) / 2` with `j ≥ 0`). Restricting `j ≤ (q - 1) / 2` omits `y ^ ((q + 1) / 2)` at `m = ((q + 1) / 2) ^ 2` for every odd prime power `q ≥ 3` (already at `q = 3, m = 4`, where `y ^ 2 ∈ L(4 P_∞)` gives `dim L(4 P_∞) = 4`, whereas only `3` restricted monomials `{1, x, y}` exist).
- **Formal disproofs & adjusted formulations**:
  - `Papers.arxiv_2404_08132.not_mem_span_paperMonomial_at_sq` (proves `y ^ ((q + 1) / 2)` lies outside the span of the restricted monomials for all odd `q ≥ 3`)
  - `Papers.arxiv_2404_08132.card_paperMonomialIdx_lt_dim`
  - `Papers.arxiv_2404_08132.trueRiemannRochBasis` (`0 ≤ j < q`) and `Papers.arxiv_2404_08132.symRiemannRochBasis` (`0 ≤ i < (q + 1) / 2`)

### 3. `Proposition 3.4` `(3)` and `(4)` (`access.tex:191-200`)

- **Compiled statements**:
  - Item `(3)` (`access.tex:196`) claims `k_m = m + 1 - g` whenever `q < m < n`.
  - Item `(4)` (`access.tex:197`) claims `k_m = n - #{i q + j (q + 1) / 2 ≤ n + 2g - 2 - m | 0 ≤ i, 0 ≤ j ≤ (q - 1) / 2}` for `n ≤ m ≤ n + 2g - 2`.
- **Discrepancies**:
  - In `(3)`, `2g - 2 = (q - 1) ^ 2 / 2 - 2 ≥ q + 1` whenever `q ≥ 5`, so `q < m < n` does not imply `m > 2g - 2`. Specifically, for every odd `q ≥ 5` at `m = q + 1`, one has `q < m < n_aff` and `k_{q+1} = 4 ≠ q + 2 - g` (e.g. `q = 5, m = 6` gives `k_6 = 4 ≠ 3`). Replacing `q < m` by `2g - 2 < m < n_aff` repairs `(3)`.
  - In `(4)`, using `0 ≤ j ≤ (q - 1) / 2` inherits the `Lemma 3.1` omission whenever `n_aff + 2g - 2 - m ≥ ((q + 1) / 2) ^ 2`, which occurs for every odd `q ≥ 7` at `m = n_aff + 2g - 2 - ((q + 1) / 2) ^ 2` (e.g. `q = 7, m = 175` gives `dim C_175 = 166 ≠ 167`). Replacing `paperMonomialIdx` with `trueMonomialIdx` (`0 ≤ j < q`) repairs `(4)`.
- **Formal disproofs & adjusted formulations**:
  - `Papers.arxiv_2404_08132.not_finrank_agCode_eq_of_q_lt`, repaired by `Papers.arxiv_2404_08132.finrank_agCode_of_nonspecial`
  - `Papers.arxiv_2404_08132.not_finrank_agCode_eq_paper_sub_of_seven_le`, repaired by `Papers.arxiv_2404_08132.finrank_agCode_of_card_le_add_two_mul_genus_sub_two`
  - Joint concrete witness `Papers.arxiv_2404_08132.witness_case1_discrepancies` (`q = 3, 5, 7`)

### 4. Hermitian Dual Identity — `Lemma 3.2` (`access.tex:175-181`)

- **Compiled statement**: `Lemma 3.2` asserts that the Hermitian dual of `C_L(D, m P_∞)` equals `C_L(D, D - m P_∞ + (η))` for a canonical divisor `(η)`.
- **Note**: `C_L(D, D - m P_∞ + (η))` corresponds to Euclidean duality (`C_L(D, G)^⊥ = C_Ω(D, G)`) when `(η)` is chosen with local residue `1` at every point of `D`, rather than Hermitian duality (`C^{⊥_H}`), which requires `q`-th powering of codewords. Over `𝔽_9` (`q = 3`, where `g = 1` and `div(dx) = 0`) at `m = 2`, the Hermitian dual of `C_L(D, 2 P_∞)` differs from `C_L(D, D - 2 P_∞ + W)` for **every** canonical divisor `W` linearly equivalent to `div(dx)` (and in fact for every Riemann–Roch canonical divisor `W`), as well as from the Euclidean dual `C_L(D, 2 P_∞)^⊥` and differential Goppa code `C_Ω(D, 2 P_∞)`.
- **Formal disproofs**:
  - `Papers.arxiv_2404_08132.not_lemma32_q3_m2`
  - `Papers.arxiv_2404_08132.not_lemma32_q3_m2_of_isRiemannRochDivisor`
  - `Papers.arxiv_2404_08132.hermitianDual_agCode_q3_m2_ne_euclideanDual`
  - `Papers.arxiv_2404_08132.hermitianDual_agCode_q3_m2_ne_goppaDiffCode`
  - Joint standing-hypothesis witness: `Papers.arxiv_2404_08132.nonvacuity_joint_refutation`

### 5. Hermitian Self-Orthogonality Criterion — `Theorem 3.3` (`access.tex:183-189`) and `Theorem 3.6` (`access.tex:214-220`)

- **Compiled statements**: `Theorem 3.3` asserts that `C_L(D, m P_∞)` is Hermitian self-orthogonal whenever `2m ≤ n + 2g - 2`, and `Theorem 3.6` (`access.tex:214-220`) restates the same claim as `m ≤ (n + 2g - 2) / 2`.
- **Note**: For Hermitian self-orthogonality, codewords `f^q g` (not `f g`) must pair trivially against the differential residues, so `2m ≤ n + 2g - 2` (derived in `access.tex:188` by applying Euclidean inclusion `C_L(D, m P_∞) ⊆ C_L(D, D - m P_∞ + (η))` via `Lemma 3.2`) is insufficient. For **every** odd prime power `q ≥ 3` and `m = (q ^ 2 - 1) / 2`, both `0 < m` and `2m ≤ n + 2g - 2` hold (for both `n = n_aff = (q ^ 3 + q) / 2` and `n = #𝒳(𝔽_{q^2}) = (q ^ 3 + q + 2) / 2`), yet `1, y ^ (q - 1) ∈ L(m P_∞)` have Hermitian inner product `⟨ev(1), ev(y ^ (q - 1))⟩_H = (q ^ 2 + 1) / 2 ≠ 0` in `𝔽_{q^2}`. Concrete counterexamples include `q = 3, m = 2` (where `⟨ev(y), ev(y)⟩_H = 1 ≠ 0`), `q = 3, m = 4` (`Example 4.3` parameter), `q = 5, m = 12`, and `q = 5, m = 18` (`Example 4.4` parameter).
- **Formal disproofs**:
  - `Papers.arxiv_2404_08132.not_theo33_general`
  - `Papers.arxiv_2404_08132.not_thm214_general`
  - `Papers.arxiv_2404_08132.not_theo33_q3_m2`
  - `Papers.arxiv_2404_08132.not_theo33_q3_m4`
  - `Papers.arxiv_2404_08132.not_theo33_q5_m12`
  - `Papers.arxiv_2404_08132.not_theo33_q5_m18`
  - Joint standing-hypothesis witness: `Papers.arxiv_2404_08132.nonvacuity_joint_refutation`
- **Affected downstream claims (omitted from formalization)**:
  - `Theorem 4.2` (`access.tex:335-341`), `Example 4.3` (`access.tex:343-345`), and `Example 4.4` (`access.tex:347-349`) directly invoke `Theorem 3.3` and `Lemma 3.2` and are omitted.

## Source & Attribution

- **Title**: *Goppa Codes: Key to High Efficiency and Reliability in Communications*
- **Author(s)**: Behrooz Mosallaei, Farzaneh Ghanbari, Sepideh Farivar, Vahid Nourozi
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2404.08132 (`arXiv:2404.08132v1`); arXiv cs.IT (2024)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

- **`Lemma 3.2`** (`access.tex:175-181`, `arXiv:2404.08132v1`): claims `(C_L(D, m P_∞))^{⊥_H} = C_L(D, D - m P_∞ + (η))` for a canonical divisor `(η)`. Refuted at `q = 3, m = 2` over any field of order `9` for every canonical divisor linearly equivalent to `div(dx)` in `Papers.arxiv_2404_08132.not_lemma32_q3_m2` and for every Riemann–Roch canonical divisor in `Papers.arxiv_2404_08132.not_lemma32_q3_m2_of_isRiemannRochDivisor`, with Euclidean dual comparisons `Papers.arxiv_2404_08132.hermitianDual_agCode_q3_m2_ne_euclideanDual` and `Papers.arxiv_2404_08132.hermitianDual_agCode_q3_m2_ne_goppaDiffCode`. See `## Formalization Notes`.
- **`Theorem 3.3`** (`access.tex:183-189`, `arXiv:2404.08132v1`): claims `C_L(D, m P_∞)` is Hermitian self-orthogonal whenever `2m ≤ n + 2g - 2`. Refuted for every odd prime power `q ≥ 3` at `m = (q^2 - 1)/2` (covering both `n = n_aff = (q^3 + q)/2` and `n = #𝒳(𝔽_{q^2}) = (q^3 + q + 2)/2`) in `Papers.arxiv_2404_08132.not_theo33_general`, and concretely at `q = 3, m = 2` (`Papers.arxiv_2404_08132.not_theo33_q3_m2`), `q = 3, m = 4` (`Papers.arxiv_2404_08132.not_theo33_q3_m4`), `q = 5, m = 12` (`Papers.arxiv_2404_08132.not_theo33_q5_m12`), and `q = 5, m = 18` (`Papers.arxiv_2404_08132.not_theo33_q5_m18`). Joint standing-hypothesis inhabitation is witnessed in `Papers.arxiv_2404_08132.nonvacuity_joint_refutation`. See `## Formalization Notes`.
- **`Theorem 3.6`** (`access.tex:214-220`, `arXiv:2404.08132v1`): restates `Theorem 3.3` with `m ≤ (n + 2g - 2)/2`. Refuted for every odd prime power `q ≥ 3` at `m = (q^2 - 1)/2` in `Papers.arxiv_2404_08132.not_thm214_general`. See `## Formalization Notes`.

Downstream results not formalized (depend on refuted Theorem 3.3 and Lemma 3.2): Theorem 4.2 (access.tex:335-341), Example 4.3 (access.tex:343-345), Example 4.4 (access.tex:347-349).

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2404_08132.lean` | Root umbrella re-exporting all five paper modules |
| `Papers/arxiv_2404_08132/Curve.lean` | Trace-zero subgroup, curve `y^q + y = x^((q+1)/2)`, valuations, genus `(q-1)^2/4`, different, canonical divisor `(2g-2) P_∞` |
| `Papers/arxiv_2404_08132/RationalPoints.lean` | Affine and degree-`1` places, exact count `(q^3+q+2)/2`, Hasse–Weil maximality, `div(x^((q^2+1)/2) - x)`, bound refutations |
| `Papers/arxiv_2404_08132/RiemannRochBasis.lean` | Section 2.1 AG codes/duals/distances, Hermitian inner/dual API, `H(P_∞)`, repaired `Lemma 3.1` bases, `Proposition 3.4` `(1)–(5)` repairs/disproofs, `Proposition 3.5` equivalence |
| `Papers/arxiv_2404_08132/HermitianRefutation.lean` | General-`q` & concrete refutations of `Theorem 3.3`, `Theorem 3.6`, and `Lemma 3.2`, plus joint non-vacuity witness |
| `Papers/arxiv_2404_08132/QuantumStabilizer.lean` | Ashikhmin–Knill quantum stabilizer construction (`Lemma 4.1`) in odd and characteristic-`2` fields, plus `q = 2` witness |

## Formalization Correspondence

| Source Reference (`access.tex`) | Status | Lean Declaration(s) in `Papers.arxiv_2404_08132` |
|:--- |:--- |:--- |
| §1 (`lines 90-105`, Equation `(1.1)`) | Proved | `equationPolynomial`, `FunctionField`, `genus_eq`, `isHasseWeilMaximal_curve` |
| §2.1 (`lines 127-157`, Def `C_L(D, G)`) | Proved | `TauCeti.Divisor.goppaEvalCode`, `finrank_goppaEvalCode_curve`, `euclideanDual_goppaEvalCode_curve`, `designedDistance_goppaEvalCode_curve`, `hermitianInnerT`, `mem_hermitianDual_iff_hermitianInnerT` |
| §3 (`lines 161, 173`, `n ≤ 3/2 (q^2 + 1)`) | Refuted (`## Formalization Notes`) | `natCard_degree_one_places`, `not_natCard_rationalPlaces_le_three_halves`, `not_natCard_affinePoint_le_three_halves`, `affineEvalDivisor`, `principal_genX_pow_sub_genX` |
| §3 `Lemma 3.1` (`lines 165-171`) | Disproved & Repaired | `not_mem_span_paperMonomial_at_sq`, `card_paperMonomialIdx_lt_dim`, `trueRiemannRochBasis`, `symRiemannRochBasis`, `weierstrassSemigroup_inftyPlace` |
| §3 `Lemma 3.2` (`lines 175-181`) | Refuted | `not_lemma32_q3_m2`, `not_lemma32_q3_m2_of_isRiemannRochDivisor`, `hermitianDual_agCode_q3_m2_ne_euclideanDual` |
| §3 `Theorem 3.3` (`lines 183-189`) & `Theorem 3.6` (`lines 214-220`) | Refuted | `not_theo33_general`, `not_thm214_general`, `not_theo33_q3_m2`, `not_theo33_q3_m4`, `not_theo33_q5_m12`, `not_theo33_q5_m18`, `nonvacuity_joint_refutation` |
| §3 `Proposition 3.4` `(1)–(5)` (`lines 191-204`) | `(1), (2), (5)` Proved; `(3), (4)` Disproved & Repaired | `finrank_agCode_of_neg`, `finrank_agCode_of_nonneg_le_q`, `finrank_agCode_of_nonspecial`, `not_finrank_agCode_eq_of_q_lt`, `finrank_agCode_of_card_le_add_two_mul_genus_sub_two`, `not_finrank_agCode_eq_paper_sub_of_seven_le`, `finrank_agCode_of_high_degree` |
| §3 `Proposition 3.5` (`lines 206-212`) | Proved (with general principal shift) | `agCode_eq_onePointCode`, `isMonomialEquivalent_goppaEvalCode_sub_principal`, `isMonomialEquivalent_agCode_sub_principal` |
| §4 `Lemma 4.1` (`lines 330-332`) | Proved (all characteristics) | `ashikhminKnill_odd`, `ashikhminKnill_lemma4_1`, `ashikhminKnill_q2_witness` |
| §4 `Theorem 4.2`, `Example 4.3`, `Example 4.4` (`lines 335-349`) | Omitted (depend on refuted §3 claims) | Not formalized |

## Verification

Verified on one frozen `HEAD` commit with scoped `lake build`, `lake exe runLinter --no-build`, `lake exe module-system Papers.arxiv_2404_08132`, and `lake exe axioms --module Papers.arxiv_2404_08132` (strictly `{propext, Classical.choice, Quot.sound}`).
