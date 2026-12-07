# Positive Definiteness of Fourth-Order Three-Dimensional Symmetric Tensors (`arXiv:2406.04010`)

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the definitions, lemmas, theorems, corollaries, and ternary quartic
homogeneous polynomial inequalities in Yisheng Song, *Positive definiteness of fourth order three
dimensional symmetric tensors* (`arXiv:2406.04010`).

## Formalization Notes

Below are the statement discrepancies identified while formalizing Yisheng Song, *Positive
definiteness of fourth order three dimensional symmetric tensors* (`arXiv:2406.04010`,
`main.tex`), together with Lean counterexamples on canonical
`CubicTensor` carriers and the corresponding sharp characterizations proved in Lean with standard
axioms.

### 1. Lemma 2.1 (`main.tex` lines 195–212): Omitted Diagonal Positivity Hypotheses

- **Source location (`arXiv:2406.04010`)**: Section 2, Lemma 2.1 (lines 195–212).
- **Description**: Lemma 2.1 states analytic necessary and sufficient conditions `(I)` and `(II)`
  for positive definiteness and positive semidefiniteness of an arbitrary 4th-order 2-dimensional
  symmetric tensor $\mathcal{T} = (t_{ijkl})$ without requiring $t_{1111} > 0$ and $t_{2222} > 0$.
  In the underlying univariate quartic positivity criteria of Qi, Song, and Zhang (2022) and Song
  and Qi (2024), positivity of the leading and constant coefficients is part of the setup (and holds
  automatically in Lemma 2.2, where $t_{1111} = t_{2222} = 1$). When $t_{1111} = 0$ or
  $t_{2222} = 0$, all square-root expressions in `(I)` and `(II)` are real square roots of $0$
  ($\sqrt{0} = 0$), yet `(I)` and `(II)` no longer imply positive (semi-)definiteness. (On line 201,
  `t_{1221}` and `v_{2222}` are minor typographical variants for $t_{1122}$ — equal to $t_{1221}$ by
  symmetry — and $t_{2222}$.)
- **Counterexample (`Papers/arxiv_2406_04010/BinaryQuartic.lean`)**:
  `Papers.arxiv_2406_04010.zeroDiagCounterexample` defines the symmetric 4th-order 2-dimensional
  tensor with $(t_{1111}, t_{1112}, t_{1122}, t_{1222}, t_{2222}) = (0, -1, 1, 1, 0)$, whose
  associated homogeneous polynomial is $\mathcal{T}x^4 = -4 x_1^3 x_2 + 6 x_1^2 x_2^2 + 4 x_1 x_2^3$.
  Here $t_{1111} = t_{2222} = 0 \ge 0$, $I = 7$, $J = -3$, and $I^3 - 27 J^2 = 100 > 0$, so both
  `BinaryQuarticPosDefCond` `(I)` and `BinaryQuarticPosSemidefCond` `(II)` hold, while
  $\mathcal{T}(3, 1)^4 = -42 < 0$ (`zeroDiagCounterexample_properties`).
- **Amended statements**:
  - `Papers.arxiv_2406_04010.isPosDef_four_two_iff` proves that a symmetric `T : CubicTensor 4 2 ℝ`
    is positive definite if and only if `0 < T ![0, 0, 0, 0] ∧ 0 < T ![1, 1, 1, 1] ∧
    BinaryQuarticPosDefCond T`.
  - `Papers.arxiv_2406_04010.isPosSemidef_four_two_iff_of_diag_pos` proves `T.IsPosSemidef ↔
    BinaryQuarticPosSemidefCond T` when `0 < T ![0, 0, 0, 0]` and `0 < T ![1, 1, 1, 1]`, and
    `Papers.arxiv_2406_04010.isPosSemidef_four_two_iff` gives the complete characterization across
    all symmetric `T : CubicTensor 4 2 ℝ` including the boundary cases $t_{1111} = 0$ and
    $t_{2222} = 0$.

### 2. Theorem 3.1 Parts (i)–(iii) (`main.tex` lines 240–254): Coordinate Sign-Flip Orbit of Condition `(III)`

- **Source location (`arXiv:2406.04010`)**: Section 3, Theorem 3.1 parts (i), (ii), and (iii)
  (lines 240–254; necessity proofs on lines 269–293, 306–330, and 339–351).
- **Description**: Under the standing assumptions $|t_{iiij}| = |t_{iijk}| = t_{iiii} = 1$ and
  $t_{ijjj} t_{iiij} = -1$ for distinct $i, j, k \in \{1, 2, 3\}$, parts (i) and (ii) state that
  Condition `(III)` ($t_{1222} = t_{2333} = t_{1113}$, $t_{1112} = t_{1333} = t_{2223}$, and
  $t_{1123} = t_{1223} = t_{1233} = -1$) is both sufficient and necessary for positive
  semidefiniteness when $t_{iijj} = 11/6$ and for positive definiteness when $t_{iijj} = 2$, and
  part (iii) states that Condition `(IV)` is both sufficient and necessary for positive definiteness
  when $t_{iijj} = 2.5$. While sufficiency of `(III)` and `(IV)` holds as stated, the necessity
  proofs normalize signs via coordinate reflections $(x_1, x_2, x_3) \mapsto (\varepsilon_1 x_1,
  \varepsilon_2 x_2, \varepsilon_3 x_3)$ ($\varepsilon_i \in \{\pm 1\}$). Such reflections preserve
  all standing assumptions, $t_{iijj}$, positive semidefiniteness, and positive definiteness, while
  multiplying $(t_{1123}, t_{1223}, t_{1233})$ by $(\varepsilon_2 \varepsilon_3,
  \varepsilon_1 \varepsilon_3, \varepsilon_1 \varepsilon_2)$ and $(t_{1112}, t_{1113}, t_{2223})$ by
  $(\varepsilon_1 \varepsilon_2, \varepsilon_1 \varepsilon_3, \varepsilon_2 \varepsilon_3)$. Taking
  one $\varepsilon_i = -1$ and the other two $+1$ maps the 2 tensors satisfying `(III)` to 6
  additional tensors that have exactly one $-1$ in $(t_{1123}, t_{1223}, t_{1233})$ and satisfy
  $t_{1233} t_{1112} = t_{1123} t_{2223} = t_{1223} t_{1333}$. In Case 2 of parts (i) and (ii)
  (lines 277, 314) and Case 1 of part (iii) (line 341), fixing the representative $t_{1112} =
  t_{2333} = t_{1113} = 1$ with $t_{1123} = t_{1233} = 1, t_{1223} = -1$ tests only the non-aligned
  sign orbit and leaves out these 6 coordinate sign-flip images of `(III)`.
- **Counterexample (`Papers/arxiv_2406_04010/TernarySymmetric.lean`)**:
  `Papers.arxiv_2406_04010.signFlipCounterexample c` defines the symmetric 4th-order 3-dimensional
  tensor with $t_{iiii} = 1$, $t_{1112} = t_{1113} = t_{2223} = 1$, $t_{1222} = t_{1333} = t_{2333}
  = -1$, $t_{1123} = 1, t_{1223} = -1, t_{1233} = 1$, and $t_{iijj} = c$ for $i \ne j$ (obtained
  from Condition `(III)` by reflecting $x_2 \mapsto -x_2$). It satisfies all standing hypotheses
  (`isSignedTernaryQuartic_signFlipCounterexample`) and violates both `(III)` and `(IV)`
  (`not_isPaperCyclicNegConfig_signFlipCounterexample`,
  `not_isPaperFiveHalvesConfig_signFlipCounterexample`), yet is positive semidefinite at $c = 11/6$
  (`isPosSemidef_signFlipCounterexample_eleven_sixths`) and positive definite at $c = 2$
  (`isPosDef_signFlipCounterexample_two`) and $c = 5/2$
  (`isPosDef_signFlipCounterexample_five_halves`).
- **Amended statements**:
  - Sufficiency of the paper's conditions `(III)` and `(IV)` is proved directly in
    `isPosSemidef_eleven_sixths_of_isPaperCyclicNegConfig`,
    `isPosDef_two_of_isPaperCyclicNegConfig`, and `isPosDef_five_halves_of_isPaperFiveHalvesConfig`.
  - Exact coordinate-sign-invariant necessary and sufficient characterizations across all 64 signed
    tensors are proved in `isPosSemidef_eleven_sixths_iff` and `isPosDef_two_iff` via
    `IsSignAlignedCyclicNeg` ($t_{1123} t_{1223} t_{1233} = -1$ and $t_{1233} t_{1112} =
    t_{1123} t_{2223} = t_{1223} t_{1333}$, shown in
    `isSignAlignedCyclicNeg_iff_exists_signFlip_isPaperCyclicNegConfig` to be the exact
    $\{\pm 1\}^3$ coordinate-reflection orbit of `(III)`), and in `isPosDef_five_halves_iff` via
    `IsFiveHalvesPosDefConfig` ($t_{1123} t_{1223} t_{1233} = 1$ or $t_{1233} t_{1112} =
    t_{1123} t_{2223} = t_{1223} t_{1333}$, the exact $\{\pm 1\}^3$ coordinate-reflection orbit of
    `(IV)`).

## Source & Attribution

- **Title**: *Positive definiteness of fourth order three dimensional symmetric tensors*
- **Author(s)**: Yisheng Song
- **Copyright**: Copyright © 2024 Yisheng Song (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.04010 (`arXiv:2406.04010v5`); arXiv math.CA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`s and zero external `megatheorem` axioms. Real order-`m`
dimension-`n` tensors are formalized on the canonical carrier
`CubicTensor m n ℝ := (Fin m → Fin n) → ℝ` (`PaperLib.LinearAlgebra.StructuredTensor`), using
`CubicTensor.IsSymmetric`, `CubicTensor.homogForm`, `CubicTensor.IsPosSemidef`, and
`CubicTensor.IsPosDef`. Paper-specific declarations reside under
`namespace Papers.arxiv_2406_04010`.

Two statement discrepancies in the preprint — omitted diagonal positivity $t_{1111} > 0, t_{2222} >
0$ in Lemma 2.1 and coordinate sign-flip orbit completeness in the necessity directions of Theorem
3.1 parts (i)–(iii) — are documented in `## Formalization Notes` alongside explicit counterexamples on
canonical `CubicTensor` carriers and complete repaired `↔` characterizations.

## Section-to-Module Mapping

| Source section | Mathematical content | Lean module |
|:--- |:--- |:--- |
| Section 1 (Definition 1.1) & Section 2 (Eq. (2.1), invariants $I, J, \Delta$, Lemma 2.1, Lemma 2.2) | Positive (semi-)definiteness of even-order symmetric tensors, binary quartic expansion, discriminant identity $\Delta = 4 \cdot 12^3 (I^3 - 27 J^2)$, Ferrari/discriminant criteria for 4th-order 2-dimensional symmetric tensors, zero-diagonal counterexample, and $\{\pm 1\}$ criteria | `Papers/arxiv_2406_04010/BinaryQuartic.lean` |
| Section 3 (Theorem 3.1 parts (i)–(iv)) | Signed 4th-order 3-dimensional symmetric tensors (`IsSignedTernaryQuartic`), coordinate sign-flip action, exact rational sum-of-squares certificates and negative-value witnesses across all 64 sign tensors at $t_{iijj} \in \{11/6, 2, 5/2\}$ and $t_{iijj} \ge 8/3$, sufficiency of `(III)` and `(IV)`, coordinate-sign-invariant `↔` characterizations, and sign-flip counterexample | `Papers/arxiv_2406_04010/TernarySymmetric.lean` |
| Section 3 (`(x_1 \pm x_2 \pm x_3)^4` identities, Corollary 3.2, Corollary 3.3) | Four algebraic decompositions of $\mathcal{T}x^4$ and ternary quartic homogeneous polynomial inequalities, equality characterization $x_1 = x_2 = x_3$, simultaneous monomer exchangeability in Corollary 3.2, and all $2^3 = 8$ independent/combined monomer exchanges in Corollary 3.3 | `Papers/arxiv_2406_04010/TernaryInequalities.lean` |
| Umbrella re-export | Public entry point re-exporting all modules of `arXiv:2406.04010` | `Papers/arxiv_2406_04010.lean` |
