# Formalization of `arXiv:2409.01747`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yisheng Song, *"Positive definiteness of a class of cyclic symmetric
tensors"* (`arXiv:2409.01747`, submitted `2024-09-03`).

## Formalization Notes

Notes on statement discrepancies between the compiled LaTeX source
`main.tex` (Yisheng Song, *"Positive definiteness of a class of
cyclic symmetric tensors"*, `arXiv:2409.01747`, submitted `2024-09-03`) and the Lean 4
formalization in `Papers.arxiv_2409_01747`.

1. **Lemma 2.1 (`\label{lem:21}`, `main.tex:65-82`): missing positive diagonal assumptions `t_{1111} > 0` and `t_{2222} > 0` for sufficiency.**
   - **Note**: Both the positive-definite and positive-semidefinite criteria in Lemma 2.1 omit
     explicit positivity of the diagonal entries `t_{1111}` and `t_{2222}` (while later Corollary
     2.4 applies Lemma 2.1 to tensors with `t_{1111} = 0` or `t_{2222} = 0`). When a diagonal
     entry vanishes, the stated algebraic conditions no longer imply positive (semi)definiteness.
   - **Counterexamples**:
     - Positive definiteness (`BinaryQuarticCriterion.lean`, `lem21_posDef_zero_diag_counterexample`):
       the symmetric 4th-order 2-dimensional tensor `symmBinaryQuarticTensor 0 1 1 (-1) 0` satisfies
       `Lem21PosDefCond`, yet `T ![0, 0, 0, 0] = 0`, so `T` is not positive definite.
     - Positive semidefiniteness (`BinaryQuarticCriterion.lean`,
       `lem21_posSemidef_zero_diag_counterexample`): the symmetric 4th-order 2-dimensional tensor
       `symmBinaryQuarticTensor 0 0 0 1 1` satisfies `Lem21PosSemidefCond`, yet evaluates to
       `-3 < 0` at `(-1, 1)`.
   - **Formalization**: `lem21_posDef_iff` and `lem21_posSemidef_iff` establish the equivalences
     under `0 < T ![0, 0, 0, 0]` and `0 < T ![1, 1, 1, 1]`; unconditional forward necessity
     (`isPosSemidef_imp_lem21PosSemidefCond`) and the exact degenerate boundary criterion when
     `t_{1111} = 0 ∨ t_{2222} = 0` (`lem21_posSemidef_boundary_iff`) are proved separately.

2. **Corollary 2.1 (i) (`\label{cor:21}`, `main.tex:84-87`): strict lower bound `-1/3 < t_{1122}` instead of `-1/3 ≤ t_{1122}`.**
   - **Note**: The statement of Corollary 2.1 (i) writes `-1/3 < t_{1122} ≤ 1`, whereas the
     proof (`main.tex:97`) uses `-1 ≤ 3 t_{1122} ≤ 3`, i.e., `-1/3 ≤ t_{1122} ≤ 1`.
   - **Counterexample** (`BinaryCorollaries.lean`, `cor21_strict_counterexample`): the symmetric
     tensor `symmBinaryQuarticTensor 1 0 (-(1 / 3)) 0 1` satisfies `t_{1111} = t_{2222} = 1`,
     `|t_{ijkl}| ≤ 1` for all entries, and `T.homogForm x = (x₁² - x₂²)² ≥ 0` (so `T` is positive
     semidefinite), while `-(1 / 3) < t_{1122}` fails.
   - **Formalization**: `cor21_posSemidef_iff` proves the equivalence with `-(1 / 3 : ℝ) ≤ T ![0, 0, 1, 1]`.

3. **Section 3 quartic tensor binomial expansion (`main.tex:203`): coefficient `3` instead of `4` on `x ⊗ y^{\otimes 3}`.**
   - **Note**: Line `203` writes
     `(\alpha x + \beta y)^{\otimes 4} = ... + 3 \alpha \beta^3 x \otimes y^{\otimes 3} + \beta^4 y^{\otimes 4}`
     (even though the scalar polarization immediately below at `main.tex:207` uses the true
     coefficient `4 \alpha \beta^3`).
   - **Counterexample** (`TensorBasics.lean`, `section3_four_coeff_counterexample`): in dimension
     `n = 1` with `α = 2`, `β = 1`, `x = y = ![1]`, the two sides differ (`81 ≠ 73`).
   - **Formalization**: `symOuterPow_four_add_smul` proves the exact four-permutation expansion,
     and `homogForm_add_smul_four` proves the corresponding quartic polarization formula.

4. **Section 3 cubic polarization identity (`main.tex:208`): leading exponent `\alpha^4` instead of `\alpha^3`.**
   - **Note**: Line `208` writes `\mathcal{A}(\alpha x + \beta y)^3 = \alpha^4 \mathcal{A} x^3 + ...`
     with `\alpha^4` in place of `\alpha^3`.
   - **Counterexample** (`TensorBasics.lean`, `section3_three_coeff_counterexample`): for the
     all-ones 3rd-order 1-dimensional symmetric tensor, `α = 2`, `β = 1`, `x = y = ![1]`, the
     two sides differ (`27 ≠ 43`).
   - **Formalization**: `homogForm_add_smul_three` proves the identity with `\alpha^3`.

## Source & Attribution

- **Title**: *Positive definiteness of a class of cyclic symmetric tensors*
- **Author(s)**: Yisheng Song
- **Copyright**: Copyright © 2024 Yisheng Song (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.01747 (`arXiv:2409.01747v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, theorems, corollaries, remarks, and Section 3 tensor product/contraction
identities in `main.tex` are formalized inside namespace
`Papers.arxiv_2409_01747` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`s and zero extra axioms.

Four compiled-source statement discrepancies are documented with compiling counterexamples and
amended statements in `## Formalization Notes` (`lem:21` positive-diagonal hypotheses,
`cor:21` (i) non-strict `-1/3 ≤ t₁₁₂₂` lower bound, and Section 3 coefficients at `main.tex:203`
and `main.tex:208`). In `thm:41`, the standard non-zero dimension assumption `0 < n` (`n ≥ 1`) is
made explicit on `Fin n → ℝ`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2409_01747.lean` | Root export module for `Papers.arxiv_2409_01747` |
| `Papers/arxiv_2409_01747/TensorBasics.lean` | Symmetry helpers, `eq:f` expansion, Section 3 contractions & polarization |
| `Papers/arxiv_2409_01747/BinaryQuarticDefs.lean` | `quarticEta`, `quarticChi`, `quarticDelta`, `lem:21` predicates, polynomial bridge |
| `Papers/arxiv_2409_01747/BinaryQuarticNormalized.lean` | Algebraic PD/PSD equivalence for normalized binary quartics |
| `Papers/arxiv_2409_01747/BinaryQuarticCriterion.lean` | Repaired `lem:21`, degenerate boundaries, unconditional necessity, counterexamples |
| `Papers/arxiv_2409_01747/BinaryCorollaries.lean` | Corollaries 2.1--2.5 (`cor:21`--`cor:25`) and `cor:21` (i) counterexample |
| `Papers/arxiv_2409_01747/TernaryCyclicDefs.lean` | 15-term ternary quartic expansion, `def:14`, Theorem 4.1 (`thm:41`) |
| `Papers/arxiv_2409_01747/TernaryQuarticSOS.lean` | Rational `LDLᵀ` sum-of-squares certificates for ternary quartic forms |
| `Papers/arxiv_2409_01747/CyclicSymmetricTheorems.lean` | Theorems 4.2--4.4, Corollary 4.5, sharp `-5 / 36` extension (`rem:42`) |
| `Papers/arxiv_2409_01747/NonCyclicAndInequalities.lean` | Theorem 4.6, Remarks 4.1--4.2, and Corollaries 4.7--4.8 |

## Upstream Canonical Carriers

The formalization builds directly on canonical shared tensor and polynomial carriers from `Mathlib`
and `PaperLib`:

- `CubicTensor`, `IsSymmetric`, `homogForm`, `vecContract`, `IsPosSemidef`, `IsPosDef`,
  `principalSubtensor`, `symOuterPow` from `PaperLib.LinearAlgebra.StructuredTensor.*`.
- `Matrix.outerProd`, `Matrix.frobeniusInner`, `Matrix.frobeniusNorm` from
  `PaperLib.LinearAlgebra.TensorProduct.OuterProduct`.
- `Polynomial.quarticDisc`, `quarticPoly`, `IsNonnegRealPoly`, `IsPosRealPoly` from
  `PaperLib.Algebra.Polynomial.{QuarticDiscriminant,RealNonnegative}` and
  `PaperLib.FieldTheory.IsRealClosed.Polynomial`.

## Results Formalized (`namespace Papers.arxiv_2409_01747`)

| Source Result | Lean Declaration(s) |
|:--- |:--- |
| Section 2 Def. (symmetric, PSD, PD) | `CubicTensor.IsSymmetric`, `CubicTensor.IsPosSemidef`, `CubicTensor.IsPosDef` |
| Eq. `(2.1)` (`eq:f`) | `isSymm4_homogForm_two` |
| `lem:21` (repaired) + boundaries | `lem21_posDef_iff`, `lem21_posSemidef_iff`, `lem21_posSemidef_boundary_iff`, `isPosSemidef_imp_lem21PosSemidefCond` |
| `cor:21` (`cor:21` (i) repaired, (ii)) | `cor21_posSemidef_iff`, `cor21_strict_counterexample`, `cor21_posDef_iff` |
| `cor:22`, `cor:23` | `cor22_posSemidef_iff`, `cor22_posDef_iff`, `cor23_posSemidef_iff`, `cor23_posDef_iff` |
| `cro:24`, `cor:25` | `cro24_part1`, `cro24_part2`, `cro24_part3`, `cor25_zero_diag_imp` |
| Section 3 inner/outer products & polarization | `homogForm_eq_frobeniusInner_symOuterPow`, `vecContract_eq_frobeniusInner_symOuterPow`, `outerProd_two_*`, `symOuterPow_{three,four}_add_smul`, `homogForm_add_smul_{four,three}` |
| Section 4 ternary expansion & `def:14` | `isSymm4_homogForm_three`, `IsCyclicSymmetric3`, `IsTotallySymmetric3` |
| `thm:41` (`0 < n`) | `thm41_posDef_iff` |
| `thm:42`, `thm:43` | `thm42_entry_ge_neg_seven_twelfths`, `thm43_posSemidef_iff` |
| `thm:44`, `cor:45`, `rem:42` sharp | `thm44_posDef_iff`, `thm44_posDef_sharp_iff`, `cor45_posSemidef_and_posDef`, `cor45_posSemidef_and_posDef_sharp` |
| `thm:46`, `rem:41` | `thm46_posDef`, `rem41_posDef`, `rem41_union_counterexamples`, `rem41_union_tensor_counterexample`, `rem41_15_14_14_pos`, `rem41_46d3_14_14_pos` |
| `rem:42` non-cyclic witness | `rem42_noncyclic_counterexample`, `rem42_noncyclic_tensor_counterexample` |
| `cor:47` (i)--(vi) & reflected | `cor47_part1`--`cor47_part6`, `cor47_part1_refl`--`cor47_part6_refl` |
| `cor:48` (i),(iii)--(vi) & reflected | `cor48_part1`, `cor48_part3`--`cor48_part6`, `cor48_part1_refl`, `cor48_part3_refl`--`cor48_part6_refl` |
