# Fixed Point Theorem for Generalized Chatterjea Type Mappings

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Ovidiu Popescu and Cristina Maria Păcurar
- **Publication**: *Acta Mathematica Hungarica* **173** (2024), DOI: `10.1007/s10474-024-01455-6`
- **arXiv version formalized**: `arXiv:2404.00782v1` (`Chatterjea.tex`)
- **Mathematics Subject Classification**: Primary `47H10`; Secondary `47H09`

## Formalization Notes

The notes below record statement discrepancies identified while formalizing Ovidiu Popescu and Cristina
Maria Păcurar, *Fixed point theorem for generalized Chatterjea type mappings*
(`arXiv:2404.00782v1`, `Chatterjea.tex`).

### 1. Section 1, Definition 1.2 (lines 104–110): Printed Right-Hand Side of the Generalized Kannan Inequality

- **Source location**: `Chatterjea.tex` (`arXiv:2404.00782v1`),
  Section 1, Definition 1.2 (lines 104–108) and the immediately following paragraph (line 110),
  citing E. Petrov and R. K. Bisht, *Fixed point theorem for generalized Kannan type mappings*
  (`arXiv:2308.05419`).
- **Note**: Line 106 prints the defining inequality for a generalized Kannan type
  mapping with $\lambda \in [0, 2/3)$ as
  $$d(Tx, Ty) + d(Ty, Tz) + d(Tz, Tx) \le \lambda [d(x, y) + d(y, z) + d(z, x)]$$
  for all pairwise distinct $x, y, z \in X$, repeating the triangle-perimeter right-hand side from
  Definition 1.1 instead of Petrov and Bisht's three-point displacement sum
  $$\lambda [d(x, Tx) + d(y, Ty) + d(z, Tz)].$$
  Because $\lambda < 2/3 < 1$, every self-map satisfying the literal printed inequality on line 106
  is a mapping contracting perimeters of triangles in the sense of Definition 1.1 and is therefore
  continuous on every metric space, which is incompatible with line 110's statement that *"such
  mappings can be discontinuous as is the case of Kannan type mappings, and that the two classes of
  mappings are independent."* Later in Section 2 — in Example 2.2 (lines 356–358) and Example 2.3
  (lines 401–403) — the authors themselves evaluate the intended Petrov–Bisht right-hand side
  $d(x, Tx) + d(y, Ty) + d(z, Tz)$ when verifying that their examples are not generalized Kannan
  mappings.
- **Formalized counterexamples on genuine carriers**:
  In `Papers/arxiv_2404_00782/Defs.lean` (building on
  `Papers/arxiv_2404_00782/GeneralizedKannan.lean`), the literal printed condition on
  line 106 is formalized as `Papers.arxiv_2404_00782.IsPrintedGeneralizedKannanWith` /
  `Papers.arxiv_2404_00782.IsPrintedGeneralizedKannan`, and the following results are proved in Lean
  with standard axioms on complete metric spaces satisfying $|X| \ge 3$ (specifically
  $X = \mathbb{R}$, with `CompleteSpace ℝ` and
  `Papers.arxiv_2404_00782.three_le_enatCard_real : 3 ≤ ENat.card ℝ`):
  1. `Papers.arxiv_2404_00782.IsPrintedGeneralizedKannan.continuous` and
     `Papers.arxiv_2404_00782.not_exists_discontinuous_isPrintedGeneralizedKannan_three_le_card`:
     every self-map satisfying the literal line-106 inequality on a metric space is continuous; no
     discontinuous example exists on any complete metric space with $|X| \ge 3$.
  2. `Papers.arxiv_2404_00782.genKannanDiscontinuousMap` on $\mathbb{R}$ ($x \mapsto 1/5$ for
     $x = 1$ and $x \mapsto 0$ for $x \ne 1$): satisfies Petrov and Bisht's intended condition
     `Papers.arxiv_2404_00782.IsGeneralizedKannanWith (1 / 2)` and is discontinuous
     (`Papers.arxiv_2404_00782.exists_discontinuous_isGeneralizedKannan_three_le_card`), while
     failing `Papers.arxiv_2404_00782.IsPrintedGeneralizedKannan`
     (`Papers.arxiv_2404_00782.not_isPrintedGeneralizedKannan_genKannanDiscontinuousMap`).
  3. `fun x : ℝ ↦ x / 2` on $\mathbb{R}$: satisfies
     `Papers.arxiv_2404_00782.IsPrintedGeneralizedKannanWith (1 / 2)`
     (`Papers.arxiv_2404_00782.isPrintedGeneralizedKannan_half`), yet fails
     `Papers.arxiv_2404_00782.IsGeneralizedKannan` on $(-1, 0, 1)$
     (`Papers.arxiv_2404_00782.not_isGeneralizedKannan_half`), showing that neither the literal
     printed condition nor the intended Petrov–Bisht condition implies the other.
- **Formalized statement**: The intended Petrov–Bisht generalized Kannan predicate is formalized as
  `Papers.arxiv_2404_00782.IsGeneralizedKannanWith` /
  `Papers.arxiv_2404_00782.IsGeneralizedKannan` in `Papers/arxiv_2404_00782/GeneralizedKannan.lean`.
  Theorem 1.2 is proved both for the intended Petrov–Bisht predicate
  (`Papers.arxiv_2404_00782.exists_isFixedPt_and_encard_le_two_of_isGeneralizedKannan`) and for the
  literal printed predicate
  (`Papers.arxiv_2404_00782.exists_isFixedPt_and_encard_le_two_of_isPrintedGeneralizedKannan`), and
  Examples 2.2 and 2.3 in `Papers/arxiv_2404_00782/SeparatingExamples.lean` are verified to lie
  outside both classes.

### 2. Minor Clerical Notes (Non-Substantive)

The following minor typographical slips in `Chatterjea.tex` (`arXiv:2404.00782v1`) do not affect
the mathematical validity of any theorem or example in Section 2:

- **Definitions 1.1, 1.2, and 2.1 (lines 95, 107, 147)**: The quantifier phrase prints `all three
  pairwise distinct points x,y,x \in X` for $x, y, z \in X$.
- **Remark 2.1 (line 151)**: The opening sentence writes *"let $T : X \to X$ be a generalized
  Chatterjea type mapping on $X$"* where a classical Chatterjea mapping satisfying inequality (1) is
  intended as the hypothesis from which inequality (2) is deduced on line 163.
- **Proof of Remark 2.2 (line 259)**: After assuming $x^{**} \ne x^*$, the prose writes *"there
  exists $N \ge 1$ such that $x_n \ne x^*$ for all $n \ge N$"* as a superscript slip for
  $x_n \ne x^{**}$ (since $x_n \ne x^*$ for all $n \ge 1$ is already assumed on line 257, while
  $x_n \to x^* \ne x^{**}$ yields $x_n \ne x^{**}$ for large $n$ so that $(x_n, x^*, x^{**})$ are
  pairwise distinct on line 260).
- **Example 2.2 (line 280)**: The opening brace list prints $X = \{A, B, C, D, E\}$, omitting $F$,
  whereas the distance equations on lines 280–281, Figure 1 (`Tabcdef-2.png`), the definition of $T$
  on line 292, and all twenty three-point evaluations on lines 297–326 specify the six-point space
  $\{A, B, C, D, E, F\}$ (`Papers.arxiv_2404_00782.SixPointPrism`).

## Source & Attribution

- **Title**: *Fixed point theorem for generalized Chatterjea type mappings*
- **Author(s)**: Ovidiu Popescu, Cristina Maria Păcurar
- **Copyright**: Copyright © 2024 Ovidiu Popescu, Cristina Maria Păcurar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.00782v1 (`arXiv:2404.00782v1`); DOI: https://doi.org/10.1007/s10474-024-01455-6; Acta Mathematica Hungarica 173 2024
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Foundational Status

This directory provides a complete formalization of `arXiv:2404.00782v1` in Lean with standard
axioms (`propext`, `Classical.choice`, `Quot.sound`). Every definition, theorem, remark, and
example in the paper is proved with zero `sorry`s, zero external megatheorems, and zero conditional
or open-conjecture assumptions.

## Mathematical Overview

Popescu and Păcurar introduce a three-point analogue of Chatterjea contractions on metric spaces
$(X, d)$ of cardinality $|X| \ge 3$. For a self-map $T : X \to X$, let

$$M(x, y, z) = d(Tx, Ty) + d(Ty, Tz) + d(Tz, Tx)$$

denote the image triangle perimeter and

$$N(x, y, z) = d(x, Ty) + d(y, Tx) + d(y, Tz) + d(z, Tx) + d(z, Ty) + d(x, Tz)$$

denote the six-term cross-distance sum. A mapping $T : X \to X$ is a *generalized Chatterjea type
mapping* (`Papers.arxiv_2404_00782.IsGeneralizedChatterjeaWith`,
`Papers.arxiv_2404_00782.IsGeneralizedChatterjea`) if there exists $\lambda \in [0, 1/2)$ such that
$M(x, y, z) \le \lambda \, N(x, y, z)$ for all pairwise distinct $x, y, z \in X$.

Key results formalized across this development:

1. **Inclusion of classical Chatterjea contractions (Remark 2.1 & Example 2.1)**: Adding the
   two-point Chatterjea inequalities over $(x, y)$, $(x, z)$, and $(y, z)$ shows that every
   classical Chatterjea contraction is a generalized Chatterjea contraction with the same parameter
   $\lambda$ (`Papers.arxiv_2404_00782.IsChatterjeaContraction.isGeneralizedChatterjeaWith`), while a
   three-point equilateral space with $\lambda = 2/5$ shows that the inclusion is strict and that
   two fixed points can occur
   (`Papers.arxiv_2404_00782.isGeneralizedChatterjeaWith_equilateralTwoFixedMap`).
2. **Main fixed-point theorem (Theorem 2.1)**: On a complete metric space $(X, d)$ with $|X| \ge 3$,
   if $T : X \to X$ satisfies (i) $T(Tx) \ne x$ whenever $Tx \ne x$ (no periodic points of prime
   period $2$) and (ii) $T$ is a generalized Chatterjea mapping, then consecutive orbit perimeters
   contract with ratio $\frac{\lambda}{1 - \lambda} \in [0, 1)$, every Picard orbit converges to a
   fixed point of $T$, and $T$ has at most two fixed points
   (`Papers.arxiv_2404_00782.exists_isFixedPt_and_encard_le_two_of_isGeneralizedChatterjea`,
   `Papers.arxiv_2404_00782.exists_isFixedPt_and_ncard_le_two_of_isGeneralizedChatterjea`).
   Sharpness witnesses on $\{0, 1, 10\} \subset \mathbb{R}$ and $\mathbb{R}$ show that neither
   prime-period-$2$ exclusion nor the strict bound $\lambda < 1/2$ can be dropped.
3. **Uniqueness from a non-stationary convergent Picard orbit (Remark 2.2)**: Whenever a Picard
   orbit $x_n = T^{[n]}(x_0)$ of a generalized Chatterjea mapping converges to a fixed point $x^*$
   with $x_n \ne x^*$ for all $n \ge 1$, the fixed point $x^*$ is unique
   (`Papers.arxiv_2404_00782.existsUnique_fixedPt_of_isGeneralizedChatterjea_tendsto_iterate`).
4. **Full class separation (Examples 2.2 & 2.3)**: Both a finite six-vertex metric prism
   (`Papers.arxiv_2404_00782.SixPointPrism`, `Papers.arxiv_2404_00782.sixPointMap`, isometrically
   embedded into $(\mathrm{Fin}\, 3 \to \mathbb{R})$) and a discontinuous step map on $\mathbb{R}$
   (`Papers.arxiv_2404_00782.stepTwoMap`, $Tx = 0$ for $x < 2$ and $Tx = 1$ for $x \ge 2$) satisfy
   the generalized Chatterjea condition with $\lambda = 1/3$ and admit a unique fixed point while
   failing the Chatterjea, Petrov triangle-perimeter, Petrov–Bisht generalized Kannan, and Kannan
   contraction conditions (`Papers.arxiv_2404_00782.sixPointMap_separating_summary`,
   `Papers.arxiv_2404_00782.stepTwoMap_separating_summary`).

## Section-to-Module Mapping

Reusable theory for Petrov's triangle-perimeter contractions resides in
`PaperLib/Topology/FixedPoint/TrianglePerimeter.lean`. Section 1 Petrov–Bisht generalized
Kannan contractions and the paper's definitions, theorems, and examples are organized as follows:

| Source item (`Chatterjea.tex`, `arXiv:2404.00782v1`) | Module | Primary Lean declarations |
|:--- |:--- |:--- |
| Section 1, Definition 1.1 (lines 92–96) | `Papers/arxiv_2404_00782/Defs.lean` | `IsTrianglePerimeterContractionWith`, `IsTrianglePerimeterContraction`, `Papers.arxiv_2404_00782.isTrianglePerimeterContractionWith_iff_cyclic` |
| Section 1, Theorem 1.1 (lines 98–100) | `Papers/arxiv_2404_00782/Defs.lean` | `Papers.arxiv_2404_00782.petrov_fixedPoint_iff_and_card_le_two`, `Papers.arxiv_2404_00782.petrov_fixedPoint_iff_apply_apply_ne_and_card_le_two` |
| Section 1, Definition 1.2 & line 110 remarks (lines 104–110) | `Papers/arxiv_2404_00782/GeneralizedKannan.lean`, `Papers/arxiv_2404_00782/Defs.lean` | `Papers.arxiv_2404_00782.IsGeneralizedKannanWith`, `Papers.arxiv_2404_00782.IsGeneralizedKannan`, `Papers.arxiv_2404_00782.IsPrintedGeneralizedKannan`, `Papers.arxiv_2404_00782.IsPrintedGeneralizedKannan.continuous`, `Papers.arxiv_2404_00782.exists_discontinuous_isGeneralizedKannan_three_le_card` |
| Section 1, Theorem 1.2 (lines 112–119) | `Papers/arxiv_2404_00782/GeneralizedKannan.lean`, `Papers/arxiv_2404_00782/Defs.lean` | `Papers.arxiv_2404_00782.exists_isFixedPt_and_encard_le_two_of_isGeneralizedKannan`, `Papers.arxiv_2404_00782.exists_isFixedPt_and_encard_le_two_of_isPrintedGeneralizedKannan` |
| Section 1, Theorem 1.3 (lines 123–130) | `Papers/arxiv_2404_00782/Defs.lean` | `IsChatterjeaContraction`, `Papers.arxiv_2404_00782.existsUnique_fixedPt_of_chatterjea_bound` |
| Section 2, Definition 2.1 (lines 139–148) | `Papers/arxiv_2404_00782/Defs.lean` | `Papers.arxiv_2404_00782.chatterjeaTripleSum`, `Papers.arxiv_2404_00782.IsGeneralizedChatterjeaWith`, `Papers.arxiv_2404_00782.IsGeneralizedChatterjea` |
| Section 2, Remark 2.1 (lines 150–164) | `Papers/arxiv_2404_00782/Defs.lean` | `Papers.arxiv_2404_00782.IsChatterjeaContraction.chatterjea_triple_add`, `Papers.arxiv_2404_00782.IsChatterjeaContraction.isGeneralizedChatterjeaWith` |
| Section 2, Example 2.1 (lines 166–178) | `Papers/arxiv_2404_00782/Defs.lean` | `EquilateralThreePoint`, `equilateralTwoFixedMap`, `Papers.arxiv_2404_00782.isGeneralizedChatterjeaWith_equilateralTwoFixedMap`, `Papers.arxiv_2404_00782.not_isChatterjeaContraction_equilateralTwoFixedMap` |
| Section 2, Theorem 2.1 (lines 182–254) | `Papers/arxiv_2404_00782/FixedPointTheorem.lean` | `Papers.arxiv_2404_00782.IsGeneralizedChatterjeaWith.trianglePerimeter_iterate_succ_le`, `Papers.arxiv_2404_00782.IsGeneralizedChatterjeaWith.isFixedPt_of_tendsto_iterate`, `Papers.arxiv_2404_00782.exists_isFixedPt_and_encard_le_two_of_isGeneralizedChatterjea`, `Papers.arxiv_2404_00782.exists_isFixedPt_and_ncard_le_two_of_isGeneralizedChatterjea` |
| Section 2, Remark 2.2 (lines 256–275) | `Papers/arxiv_2404_00782/FixedPointTheorem.lean` | `Papers.arxiv_2404_00782.IsGeneralizedChatterjeaWith.eq_of_isFixedPt_of_tendsto_iterate`, `Papers.arxiv_2404_00782.existsUnique_fixedPt_of_isGeneralizedChatterjea_tendsto_iterate`, `Papers.arxiv_2404_00782.exists_complete_three_le_card_isGeneralizedChatterjea_unique_tendsto` |
| Section 2, Example 2.2 & Figure 1 (lines 279–362) | `Papers/arxiv_2404_00782/SeparatingExamples.lean` | `Papers.arxiv_2404_00782.SixPointPrism`, `Papers.arxiv_2404_00782.sixPointEmbed`, `Papers.arxiv_2404_00782.sixPointMap`, `Papers.arxiv_2404_00782.isGeneralizedChatterjeaWith_sixPointMap`, `Papers.arxiv_2404_00782.sixPointMap_separating_summary` |
| Section 2, Example 2.3 (lines 364–412) | `Papers/arxiv_2404_00782/SeparatingExamples.lean` | `Papers.arxiv_2404_00782.stepTwoMap`, `Papers.arxiv_2404_00782.isGeneralizedChatterjeaWith_stepTwoMap`, `Papers.arxiv_2404_00782.not_continuous_stepTwoMap`, `Papers.arxiv_2404_00782.stepTwoMap_separating_summary` |

## Building and Auditing

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2404_00782'
```
