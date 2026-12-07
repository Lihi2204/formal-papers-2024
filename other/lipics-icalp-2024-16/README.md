# NP-Hardness of Testing Equivalence to Sparse Polynomials and to Constant-Support Polynomials

> This formalization is of the published version of the paper (DOI `10.4230/LIPIcs.ICALP.2024.16`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *NP-Hardness of Testing Equivalence to Sparse Polynomials and to Constant-Support Polynomials* by Omkar Baraskar, Agrim Dewan, Chandan Saha, and Pulkit Sinha (LIPIcs ICALP 2024).

## Source & Attribution

- **Title**: *NP-Hardness of Testing Equivalence to Sparse Polynomials and to Constant-Support Polynomials*
- **Author(s)**: Omkar Baraskar, Agrim Dewan, Chandan Saha, and Pulkit Sinha
- **Copyright**: Copyright © Omkar Baraskar, Agrim Dewan, Chandan Saha, and Pulkit Sinha (retained under CC BY 4.0).
- **Source**: `lipics-icalp-2024-16`; DOI: https://doi.org/10.4230/LIPIcs.ICALP.2024.16; LIPIcs ICALP 2024
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The formalization establishes all complexity-theoretic hardness results of the paper directly against `Cslib.Complexity` (`NPHard`, `PromiseProblem.NPHard`, `PolyTimeReducible`, `ComputableInPolyTime`) and multi-tape Turing-machine encodings (`encSparsePolyUnary`, `encSparsePolyBinary`, `encETsparse`, `encETsupport`):

1. **Equivalence to Sparse Polynomials (`ETsparse` and `HomETsparse`, Theorem 2):**
   - `theorem2_part1`: `ETsparse F` is `NP`-hard over **every** field `F` (including arbitrary positive characteristics).
   - `theorem2_part2`: Homogeneous restriction `HomETsparse F` is `NP`-hard over every field `F` of characteristic `0`.
2. **Inapproximability of Sparse-Orbit Complexity (`GapETsparse` and `HomGapETsparse`, Theorem 8 & Corollary 11):**
   - `theorem8_part1` / `theorem8_part2`: For every `0 < ε < 1 / 3`, deciding the promise gap problem `GapETsparse F ε` (any field `F`) and `HomGapETsparse F ε` (characteristic `0`) is `NP`-hard.
   - `corollary11_part1` / `corollary11_part2`: For every `0 < ε < 1 / 3`, no polynomial-time algorithm can approximate `sparseOrbitComplexity` within an `s^{1/3 - ε}` factor (on `s ≥ 2` instances) unless `P = NP` (stated as `NP`-hardness of the induced threshold decision languages `etGapApproxSet` and `homEtGapApproxSet`).
3. **Equivalence to Constant-Support Polynomials (`ETsupport` and `ETsupportStep`, Theorem 16):**
   - `theorem16_ETsupport`: For every constant `σ ≥ 6` and every field `F` with `ringChar F = 0 ∨ σ + 1 < ringChar F`, `ETsupport F` is `NP`-hard under `encETsupport` (binary-encoded exponents per Remark 17).
   - `theorem16_ETsupportStep`: Under the same hypotheses, the step restriction `(σ + 1)-to-σ ETsupport` (`ETsupportStep F σ`) is `NP`-hard under `encSparsePolyBinary`.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Preliminaries` | `sparsity`, `polySupport`, `affineSubst`, `LinEquivPoly`, `AffEquivPoly`, `sparseOrbitComplexity`, `DegreeSeparated`; Remark 15, Observations 19–21. |
| `LinearPowers` | Multinomial/Lucas full-sparsity lower bounds for `(ℓ + c)^d`: Observations 22–23 and Claim 24. |
| `DivisibilitySupport` | Divisibility sparsity bound in char `0` (Claim 25) and support lower bound for `(∏ ℓᵢ)^d` (Claim 26). |
| `Problems` | `SparsePoly`, unary/binary TM encodings, `ETsparse`, `HomETsparse`, `GapETsparse`, `HomGapETsparse`, `ETsupport`, `ETsupportStep`, and poly-time `normalize3CNF`. |
| `ETsparseBase` | Characteristic-aware `nextPowSubOne` (`p^k - 1`), non-homogeneous `etSparsePolyAnyField`, and shared linear-form helpers. |
| `ETsparse` | Forward completeness and reverse soundness trichotomy for non-homogeneous `ETsparse`. |
| `ETsparseHom` | Homogeneous gadget `homEtSparsePoly`, homogeneity, divisibility, and Proposition 36. |
| `ETsparseCompiler` | Polynomial-time compiler to `encSparsePolyUnary` and `theorem2_part1`. |
| `ETsparseHomCompiler` | Reverse trichotomy for `homEtSparsePoly` (Lemmas 37–41) and `theorem2_part2`. |
| `GapETsparse` | Gap parameter construction, `theorem8_part1`, `theorem8_part2`, `corollary11_part1`, and `corollary11_part2`. |
| `ETsupport` | Section 5 gadget `etSuppPoly` for `σ ≥ 6` (even/odd) and Observation 48 (`polySupport = σ + 1`). |
| `ETsupportForward` | Forward sparsifying matrix `supForwardMatrix` and Proposition 49 (`etSuppPoly_forward`). |
| `ETsupportReverse` | Combinatorial extension lemma, Lemmas 50–51, and reverse Proposition 52 (`etSuppPoly_reverse`). |
| `ETsupportCompiler` | Binary-exponent compiler `compileETSupport` (`encSparsePolyBinary`), `theorem16_ETsupport`, and `theorem16_ETsupportStep`. |

## Main Source-to-Lean Mapping

- **Problem 1 (`ETsparse`, `HomETsparse`)**: `ETsparse`, `HomETsparse` (`Problems.lean`).
- **Theorem 2**: `theorem2_part1` (`ETsparseCompiler.lean`), `theorem2_part2` (`ETsparseHomCompiler.lean`).
- **Problem 7 (`GapETsparse`, `HomGapETsparse`)**: `GapETsparse`, `HomGapETsparse` (`Problems.lean`).
- **Theorem 8**: `theorem8_part1`, `theorem8_part2` (`GapETsparse.lean`).
- **Corollary 11**: `corollary11_part1`, `corollary11_part2` (`GapETsparse.lean`).
- **Definition 12 (`Supp(f)`) & Remark 15**: `polySupport`, `polySupport_shift_eq` (`Preliminaries.lean`).
- **Problems 13 & 14 (`ETsupport`, `(σ+1)-to-σ ETsupport`)**: `ETsupport`, `ETsupportStep` (`Problems.lean`).
- **Theorem 16 & Remark 17**: `theorem16_ETsupport`, `theorem16_ETsupportStep` (`ETsupportCompiler.lean`).
- **Observations 19–21**: `degreeSet_eq_of_linEquiv`, `not_linEquiv_of_degreeSeparated`, `sparsity_add_of_degreeSeparated`, `sparsity_add_of_degreeSeparatedIn`, `sparsity_add_of_degreeSeparated_linEquiv` (`Preliminaries.lean`).
- **Observations 22–23 & Claims 24–26**: `sparsity_linearForm_pow_two_vars`, `sparsity_linearForm_pow_ge_three_vars_charZero`, `pow_three_le_sq_sparsity_linearForm_pow_three_vars`, `sparsity_affineForm_pow_ge_d_add_one`, `pow_three_le_sq_sparsity_affineForm_pow_two_vars` (`LinearPowers.lean`), `sparsity_ge_of_linearForm_pow_dvd`, `polySupport_prod_linearForm_pow_ge` (`DivisibilitySupport.lean`).
- **Observations 30–35 & Proposition 36 & Lemmas 37–41**: `etSparsePolyAnyField_forward`, `etSparsePolyAnyField_sparsity_bounds`, `etSparsePolyAnyField_reverse_trichotomy` (`ETsparse.lean`), `homEtSparsePoly_forward`, `homEtSparsePoly_sparsity_bounds` (`ETsparseHom.lean`), `homEtSparsePoly_reverse_trichotomy` (`ETsparseHomCompiler.lean`).
- **Observation 48, Proposition 49, Lemmas 50–51, Proposition 52**: `etSuppPoly_polySupport_eq` (`ETsupport.lean`), `etSuppPoly_forward` (`ETsupportForward.lean`), `etSuppPoly_reverse_zx`, `etSuppPoly_reverse_y`, `etSuppPoly_reverse` (`ETsupportReverse.lean`).

## Formalization Notes

- **Odd-`σ` `z₀` term in `supQPoly` (Section 5, Lemma 51 & Proposition 52):** When `σ ≥ 7` is odd, each `Q_T` summand in `etSuppPoly` carries an extra factor `z₀^{d}` alongside the `(σ - 5)/2` variable pairs `(x_i y_i)^{d}`. Because `z₀` also appears in every `R_k` clause factor, an invertible linear map `A ∈ GL` achieving `Supp(f(Ax)) ≤ σ` can legally mix a small multiple of `z₀` into the linear image `L(y_i)` without pushing the support of any `Q_T` or `R_k` term above `σ`. Lemma 51 (`etSuppPoly_reverse_y`) states this sharp containment explicitly:
  `(L (supVarY σ n i)).vars ⊆ {ρ i, π (zxRight i)} ∪ (if Even σ then ∅ else {π (zxLeft ⟨0, _⟩)})`,
  and Proposition 52 (`etSuppPoly_reverse`) projects away any `π (zxLeft 0)` term via the algebra homomorphism `evalZeroAt oddZSet` before extracting the satisfying assignment from a falsified clause.
- **Explicit characteristic & binary-exponent hypotheses for Theorem 16 (Remark 17):** Theorem 16 holds over any field `F` satisfying `ringChar F = 0 ∨ σ + 1 < ringChar F` (`(2 : F) ≠ 0` and Claim 26 applies with `d = ringChar F ^ (2 + idx) - 1`). To faithfully capture Remark 17 in finite characteristic, `compileETSupport` uses binary-encoded exponents (`encSparsePolyBinary` / `encETsupport`) computable in time polynomial in the input size and `log p`.
