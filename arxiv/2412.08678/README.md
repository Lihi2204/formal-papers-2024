# A Picard Little Theorem for Entire Functions of Matrices (`arXiv:2412.08678`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Oleg Mushkarov and Nikolai Nikolov, *"A Picard little theorem for
entire functions of matrices"*, *Elemente der Mathematik* **81** (2026), 34–39
(`arXiv:2412.08678`, DOI `10.4171/EM/562`).

## Formalization Notes

Reference source: `main.tex` (`arXiv:2412.08678`, Oleg Mushkarov and
Nikolai Nikolov, *"A Picard little theorem for entire functions of matrices"*).

1. **Attainment condition in the definition of totally ramified values (`main.tex:90–92` vs.
   Fact 7 at `main.tex:265–266`)**
   - **Compiled statement**: Lines 90–92 define `a ∈ ℂ` to be a totally ramified value of `f` if
     all roots of `f(z) = a` have multiplicity at least `2`, without explicitly requiring `a` to
     lie in the range of `f`. Under that literal definition, any omitted value of `f` vacuously
     satisfies the condition (for example, `Complex.exp` omits `0`, so `0` satisfies
     `Complex.IsTotallyRamifiedValue Complex.exp 0`), contradicting Fact 7 (`main.tex:265–266`),
     which states that a non-constant entire function omitting a value has no totally ramified
     values.
   - **Formalized counterexample**: `Papers.arxiv_2412_08678.exp_omits_zero_yet_isTotallyRamifiedValue`
     in `Papers/arxiv_2412_08678/Auxiliary.lean` proves jointly that `Complex.exp` is entire,
     non-constant, and omits `0`, yet `Complex.IsTotallyRamifiedValue Complex.exp 0` holds while
     `Complex.IsAttainedTotallyRamified Complex.exp 0` fails.
   - **Resolution**: Throughout the formalization (Facts 6–7, Theorem 1, the `GL_n(ℂ)` Remark,
     and Examples 1–3), totally ramified values are formalized as
     `Complex.IsAttainedTotallyRamified`, requiring both `a ∈ Set.range f` and multiplicity `≥ 2`
     at all `a`-points (consistent with Example 3, `main.tex:365–366`).

2. **Generalized eigenspace in the parenthetical gloss of `S_a` (`main.tex:96–98`)**
   - **Compiled statement**: Lines 95–98 define `S_a ⊂ E_a` as the set of matrices whose Jordan
     form has at least one non-trivial Jordan block corresponding to `a`, and parenthetically add
     "(i.e. the eigenspace of `A` corresponding to `a` has non-zero codimension)" without
     specifying that codimension is taken inside the `a`-generalized eigenspace rather than in
     `ℂ^n`.
   - **Formalized counterexample**:
     `Papers.arxiv_2412_08678.eigenspace_lt_top_not_mem_nonTrivialJordanSet_counterexample` in
     `Papers/arxiv_2412_08678/JordanLoci.lean` constructs `A = diag(0, 1) ∈ M_2(ℂ)` whose
     `0`-eigenspace is a proper subspace of `ℂ^2` (`eigenspace < ⊤`, nonzero codimension in `ℂ^2`)
     even though `A ∉ S_0`.
   - **Resolution**: `nonTrivialJordanSet n a` captures the primary Jordan-form definition, and
     `mem_nonTrivialJordanSet_iff_eigenspace_lt_maxGenEigenspace` /
     `mem_nonTrivialJordanSet_iff_finrank_eigenspace_lt_maxGenEigenspace` establish equivalence with
     strict inclusion (positive codimension) of the `a`-eigenspace inside the `a`-generalized
     eigenspace `Module.End.maxGenEigenspace (Matrix.toLin' A) a`.

3. **Size assumption `n ≥ 2` in Fact 5 (`main.tex:239–243`)**
   - **Compiled statement**: Fact 5 (`\label{f5}`, `main.tex:239–243`) states without explicit
     restriction on `n` that if `A ∈ M_n(ℂ)` is upper triangular with constant first superdiagonal
     `a`, then the Jordan form of `A` has a single Jordan block `J_n(λ)` if and only if `a ≠ 0`
     and all diagonal entries of `A` equal `λ`. (Its proof on `main.tex:251–253` invokes Fact 4
     for `k = n - 1`, which assumes `1 ≤ k ≤ n - 1` at `main.tex:226, 232`.)
   - **Formalized counterexamples**: `fact5_literal_counterexample_zero` and
     `fact5_literal_counterexample_one` in `Papers/arxiv_2412_08678/Auxiliary.lean` verify at
     `n = 0` and `n = 1` that the zero matrix `A = 0` satisfies the upper-triangular and empty
     first-superdiagonal hypotheses with `a = 0`, `λ = 0` and is similar to `J_n(0)`, yet `a ≠ 0`
     is false.
   - **Resolution**: `fact5_diag_eq_of_isSimilar_upperJordanBlock` and
     `fact5_isSimilar_upperJordanBlock_of_superdiag_ne_zero` formalize the parts that hold for all
     `n : ℕ`, while `fact5_upperTriangular_similar_single_jordanBlock_iff` includes `(hn : 2 ≤ n)`
     matching the proof's regime `1 ≤ n - 1`.

4. **Non-emptiness `∅ ≠ S^f_a` at `n ≤ 1` in Theorem 1 (iii) and the `GL_n(ℂ)` Remark (iii)
   (`main.tex:111–115, 285–289, 318–322`)**
   - **Compiled statement**: Theorem 1 (iii) (`main.tex:111–115`) and the Laurent-calculus Remark
     (`main.tex:318–322`) state without a lower bound on `n` that when `f` has a single totally
     ramified value `a`, `f(M_n(ℂ)) = M_n(ℂ) \ S^f_a` (resp. `f(GL_n(ℂ)) = M_n(ℂ) \ S^f_a`)
     with `∅ ≠ S^f_a ⊂ S_a`.
   - **Formalized counterexamples**: For `n ≤ 1`, `nonTrivialJordanSet_zero` and
     `nonTrivialJordanSet_one` (`Papers/arxiv_2412_08678/JordanLoci.lean`) show `S_a = ∅`, forcing
     `S^f_a = ∅` and surjectivity onto `M_n(ℂ)`. Explicitly,
     `theorem1_part3_dim_one_empty_counterexample` (`f(z) = z^2` at `n = 1`, `a = 0` in
     `Papers/arxiv_2412_08678/MainTheorem.lean`) and
     `remark_laurent_part3_dim_one_empty_counterexample` (`f(z) = (z⁻¹ - 1)^2` at `n = 1`, `a = 0`
     in `Papers/arxiv_2412_08678/LaurentRemark.lean`) verify that all literal hypotheses hold
     while `S^f_0 = ∅` and the matrix image equals `Set.univ`.
   - **Resolution**: `theorem1_part3_one_ramified` and `remark_laurent_part3_one_ramified`
     formalize the range equality `= (S^f_a)ᶜ`, inclusion `S^f_a ⊆ S_a`, and root-multiplicity
     criterion unconditionally for all `n : ℕ`, isolating `(hn : 2 ≤ n)` strictly to `.Nonempty`
     in `theorem1_part3_nonempty` and `remark_laurent_part3_nonempty`.

## Source & Attribution

- **Title**: *A Picard little theorem for entire functions of matrices*
- **Author(s)**: Oleg Mushkarov, Nikolai Nikolov
- **Copyright**: Copyright © 2025 Oleg Mushkarov, Nikolai Nikolov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.08678 (`arXiv:2412.08678v2`); DOI:
  https://doi.org/10.4171/EM/562; *Elemente der Mathematik* **81** (2026), 34–39.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` /
  `## Formalization Notes` files are an AI-generated mathematical formalization adapted from the source
  preprint. No endorsement by or affiliation with the original authors or copyright holders is
  implied.

## Scope

All results in `Papers.arxiv_2412_08678` and all supporting modules in `PaperLib` are proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and
zero extra axioms.

Every compiled section, fact, theorem, remark, and example in `main.tex`
(`arXiv:2412.08678`) is formalized faithfully (recording four small-dimension/definition source
discrepancies with explicit compiling counterexamples in `## Formalization Notes`):

- **Eigenvalue and Jordan loci (`Papers/arxiv_2412_08678/JordanLoci.lean`)**:
  - Eigenvalue locus `E_a` (`eigenvalueMatrixSet`) and non-trivial Jordan locus `S_a`
    (`nonTrivialJordanSet`), built directly on `PaperLib.LinearAlgebra.JordanNormalForm`
    (`Matrix.upperJordanBlock`, `Matrix.jordanNormalMatrix`, `Matrix.IsSimilar`,
    `Matrix.finrank_ker_jordanNormalMatrix_sub_pow`), including equivalence with strict eigenspace
    inclusion and positive codimension inside the generalized eigenspace (`## Formalization Notes` #2).
- **Section 2 (`Papers/arxiv_2412_08678/Auxiliary.lean`)**:
  - Algebraic Facts 1–5 rebased on `Matrix.entireEval` (`PaperLib.Analysis.Matrix.EntireCalculus`
    and `EntireCalculusComposition`), `Matrix.upperJordanBlock`, and `Matrix.IsSimilar`, with
    literal `n = 0, 1` counterexamples for Fact 5 (`## Formalization Notes` #3).
  - Nevanlinna analytic Facts 6–7 (`Complex.IsAttainedTotallyRamified`, with the `Complex.exp`
    witness for `## Formalization Notes` #1) and Section 3 Jordan-block preimage / obstruction bridges.
- **Section 3 Theorem 1 (`Papers/arxiv_2412_08678/MainTheorem.lean`)**:
  - Complete four-case classification (`theorem1_part1_omits`, `theorem1_part2_surjective`,
    unconditional `theorem1_part3_one_ramified`, `theorem1_part3_nonempty` for `2 ≤ n`,
    `theorem1_part3_dim_two`, `theorem1_part4_two_ramified`, `theorem1_part4_ge_three`,
    `theorem1_part4_dim_two`), plus `theorem1_part3_dim_one_empty_counterexample` (`## Formalization Notes` #4)
    and joint non-vacuity (`theorem1_joint_nonvacuity`).
- **Section 3 `GL_n(ℂ)` Remark (`Papers/arxiv_2412_08678/LaurentRemark.lean`)**:
  - Full `GL_n(ℂ)` Laurent functional calculus analog (`laurent_evalUnitMatrix_range_eq`,
    `remark_laurent_part1_omits` through `remark_laurent_part4_dim_two`, `remark_laurent_part3_nonempty`
    for `2 ≤ n`, `remark_laurent_part3_dim_one_empty_counterexample` for `## Formalization Notes` #4, and
    `remark_laurent_joint_nonvacuity`) built on `Complex.evalUnitMatrix` (`TauCeti.circleLaurentCoeff`)
    and `Matrix.exists_exp_eq_of_isUnit_complex`.
- **Section 4 (`Papers/arxiv_2412_08678/Examples.lean`)**:
  - Example 1 (i)–(iii): quadratic critical-point and ramification analysis,
    `P(z) = z^k(z - 1)` (`k ≥ 2`), and the derivative root-multiplicity sum inequality implying
    that non-constant polynomials have at most one attained totally ramified value.
  - Example 2: sinusoidal functions with two attained totally ramified values and the
    order-`≤ 1` (`TauCeti.OrderLE _ 1`) classification theorem.
  - Example 3: Picard's Great Theorem finite-fiber uniqueness, the `a + P * exp g` normal form,
    characterization of its attained totally ramified values (`_eq_singleton`, `_eq_empty`), and
    deduction of Fact 7.

## Supporting Reusable Infrastructure (`PaperLib`)

Paper-independent matrix, functional calculus, and Nevanlinna value-distribution prerequisites
used alongside upstream `PaperLib.Analysis.Matrix.EntireCalculus`,
`PaperLib.LinearAlgebra.JordanNormalForm.{Basic,Decomposition}`, and
`PaperLib.Analysis.MeromorphicDifference.MatrixExponential`:

- `PaperLib/LinearAlgebra/JordanNormalForm/SuperdiagonalSimilarity.lean`
- `PaperLib/Analysis/Matrix/EntireCalculusComposition.lean`
- `PaperLib/Analysis/Complex/LaurentMatrixCalculus.lean`
- `PaperLib/Analysis/Nevanlinna/AttainedRamification.lean`
- `PaperLib/Analysis/Nevanlinna/ExponentialPolynomial.lean`
- `PaperLib/Analysis/Nevanlinna/SineClassification.lean`

## Build & Verification

Run from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2412_08678'
lake exe axioms --module 'Papers.arxiv_2412_08678'
```
