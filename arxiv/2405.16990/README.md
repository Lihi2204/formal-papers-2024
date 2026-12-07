# Biframes and Some of Their Properties (`arXiv:2405.16990v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical and computational discrepancies identified in `main.tex` (`arXiv:2405.16990v1`, M. Firouzi Parizi, A. Alijani, M. A. Dehghan, *Biframes and some of their properties*, including the appended Corrigendum), together with the formal counterexamples in `Papers/arxiv_2405_16990/Counterexamples.lean` and the amended results in `Papers/arxiv_2405_16990/Examples.lean` and `Papers/arxiv_2405_16990/BRieszBases.lean`.

### 1. Conditional vs. Unconditional Convergence in Theorem 4.2(i) and Example 4.7(i)

- **Location**: `main.tex:272-285` (Theorem 4.2(i)) and `main.tex:418-431` (Example 4.7(i), in Section 4).
- **Note**:
  1. In Example 4.7(i), the authors consider an orthonormal basis $\{e_k\}_{k=1}^\infty$ of a Hilbert space $\mathcal{H}$ and define
     $$F = \{e_1, e_1, e_1, e_2, e_2, e_2, e_3, e_3, e_3, \dots\}, \qquad G = \left\{2e_1, e_1, -e_1, \frac{3}{2}e_2, e_1, -e_1, \frac{4}{3}e_3, e_1, -e_1, \dots\right\}.$$
     Grouped in blocks of three, the $m$-th block sum of $\langle x, f_k \rangle \langle g_k, x \rangle$ (using 0-indexed basis vectors $\{e_m\}_{m=0}^\infty$) telescopes to $\frac{m+2}{m+1} |\langle e_m, x \rangle|^2$, whose sum over $m$ lies in $[\|x\|^2, 2\|x\|^2]$. However, the ungrouped series $\sum_{k=0}^\infty \langle f_k, x \rangle \langle x, g_k \rangle$ is not unconditionally convergent (`Summable`): for the $\ell^2$-convergent vector $x = \sum_{m=0}^\infty \frac{1}{m+1} e_m \in \mathcal{H}$, the $(3m+1)$-indexed terms are
     $$\langle f_{3m+1}, x \rangle \langle x, g_{3m+1} \rangle = \langle e_m, x \rangle \langle x, e_0 \rangle = \frac{1}{m+1},$$
     whose sum over $m$ is the divergent harmonic series $\sum_{m=0}^\infty \frac{1}{m+1}$ (with the $(3m+2)$-indexed terms equal to $-\frac{1}{m+1}$), so the ungrouped series fails unconditional summability and diverges under general rearrangements.
  2. In Theorem 4.2(i), the proof bounds $|\langle S_i f, f \rangle - \langle S_j f, f \rangle|$ via $\sum_{k=j+1}^i |\langle f, f_k \rangle \langle g_k, f \rangle|$, which requires unconditional (absolute) convergence of the scalar series rather than merely conditional convergence of grouped partial sums; for the ordered sequences in Example 4.7(i), between index $3(m+1)$ and $3(m+1)+2$ the partial vector sum accumulates an uncancelled $\langle x, e_{m+1} \rangle e_0$ drift before the $-e_0$ term at index $3(m+1)+2$ cancels it.
- **Formalization & Repair**:
  - `Papers/arxiv_2405_16990/Counterexamples.lean`: `erratum1_not_summable_at_harmonic`, `erratum1_not_isBiframe`, `erratum1_grouped_block_sum`, and `erratum1_ordered_partial_sums_step` prove on any `HilbertBasis ℕ 𝕜 H` that the ungrouped pair fails unconditional summability (`IsBiframe`) at `erratum1X` ($x = \sum_{m=0}^\infty (m+1)^{-1} e_m$), while each 3-term block sum telescopes to `((m + 2) / (m + 1)) * ‖⟪e m, x⟫_𝕜‖ ^ 2` and its ordered partial sums exhibit the `e 0` drift step.
  - `Papers/arxiv_2405_16990/Defs.lean` & `BiframeOperator.lean`: `IsBiframeWithBounds` requires unconditional summability (`Summable`) of `k ↦ ⟪f k, x⟫_𝕜 * ⟪x, g k⟫_𝕜`, under which `biframe_summable_vec` proves unconditional vector convergence `HasSum` of `S_{F,G}(x)` (`IsBiframe.hasSum_biframeOp`, `IsBiframe.biframeOp`, Theorem 4.2(i)).
  - `Papers/arxiv_2405_16990/Examples.lean`: `example41IF` ($=\{e_0, e_0, e_1, \frac{1}{2}e_1, e_2, \frac{1}{3}e_2, \dots\}$), `example41IG` ($=\{e_0, 0, \frac{1}{2}e_1, \frac{3}{2}e_1, \dots\}$, forming a `(1, 2)`-biframe), and `example41IGParseval` ($=\{e_0, 0, \frac{1}{2}e_1, e_1, \frac{1}{3}e_2, 2e_2, \dots\}$, forming a Parseval biframe) formalize an unconditionally convergent frame/non-Bessel biframe pair.

### 2. Coefficient and Root Typos in Example 3.4

- **Location**: `main.tex:225-250` (Example 3.4).
- **Note**:
  1. For $F = \{(1, 2), (\frac{8}{7}, 4)\}$ and $G = \{(-1, \frac{175}{2}), (\frac{7}{4}, -\frac{14}{3})\}$ in $\mathbb{R}^2$, the display at `main.tex:230` prints $g_1 = (-1, \frac{175}{2})$, for which $\langle (1, 0), f_1 \rangle g_1 + \langle (1, 0), f_2 \rangle g_2 = (1, \frac{493}{6})$, whereas the operator formula $S(x, y) = (x + 5y, 3x - 2y)$ at `main.tex:236` requires $g_1' = (-1, \frac{175}{21})$.
  2. When testing the reverse pair $(G, F)$ (`main.tex:248-249`), the text writes the quadratic form as $x^2 - y^2 + 8xy$ instead of the true inner-product sum $x^2 - 2y^2 + 8xy$, and states that $x_0 = (-1 + \frac{\sqrt{6}}{2}, \frac{1}{\sqrt{2}})$ is a vanishing point (`main.tex:249`), whereas neither $x^2 - y^2 + 8xy$ nor $x^2 - 2y^2 + 8xy$ vanishes at $x_0$ (a true nonzero root of $x^2 - 2y^2 + 8xy = 0$ is $x_1 = (-4 + 3\sqrt{2}, 1)$).
- **Formalization & Repair**:
  - `Papers/arxiv_2405_16990/Counterexamples.lean`: `erratum2_printed_g1_mismatch`, `erratum2_corrected_g1_formula`, and `erratum2_printed_root_nonzero`.
  - `Papers/arxiv_2405_16990/Examples.lean`: `example37GCorrected`, `example_37_isPairFrame`, and `example_37_not_isBiframe` verify that $(F, G)$ with $g_1' = (-1, \frac{175}{21})$ is a pair frame while $(G, F)$ fails to be a biframe (vanishing at $(-4 + 3\sqrt{2}, 1)$).

### 3. Sign Discrepancy in Example 6.6(i) and Corrigendum Item 1

- **Location**: `main.tex:661-679` (Example 6.6(i)) and `main.tex:942-945` (Corrigendum Item 1).
- **Note**:
  1. In Example 6.6(i), the authors consider the Riesz basis $F = \{(-1, 2), (1, 0)\}$ of $\mathbb{R}^2$ and test only proper-rotation orthonormal bases $E^a = \{(a, \sqrt{1-a^2}), (-\sqrt{1-a^2}, a)\}$ for $a \in [0, 1]$, concluding inaccurately that $F \notin \mathcal{E}$ and $\mathcal{E} \neq \mathcal{R}$.
  2. In Corrigendum Item 1 (`main.tex:942-945`), the authors note that $a \in [0, 1]$ omits negative values, but assert that $a = -\sqrt{2/5}$ in the same rotation formula $E^a$ makes $F \in [E^a]$. In fact, for every $a \in [-1, 1]$, the biframe quadratic form for $(E^a, F)$ has discriminant $\Delta = 9 + 2a\sqrt{1-a^2} > 0$ (at $a = -\sqrt{2/5}$, the quadratic form evaluates to $\sqrt{2/5} - \sqrt{3/5} < 0$ at $v = (1, 0)$); the true orthonormal basis $\delta$ in $\mathbb{R}^2$ such that $F \in [\delta]$ is the reflection orthonormal basis $\delta = \{(\sqrt{2/5}, \sqrt{3/5}), (\sqrt{3/5}, -\sqrt{2/5})\}$ (where $\det[\delta_1, \delta_2] = -1$).
- **Formalization & Repair**:
  - `Papers/arxiv_2405_16990/Counterexamples.lean`: `erratum3_corrigendum_a_fails` proves `(erratum3RotONB (-Real.sqrt (2 / 5)), erratum3F)` is not a biframe in `EuclideanSpace ℝ (Fin 2)`, while `erratum3_reflection_onb_witness` proves `Orthonormal ℝ erratum3ReflONB ∧ IsBiframe ℝ erratum3ReflONB erratum3F` (with bounds `1 / 10` and `5`).
  - `Papers/arxiv_2405_16990/BRieszBases.lean`: `proposition_6_8_corrigendum` proves the corrected general theorem $\mathcal{E} = \mathcal{R}$ on any complete complex Hilbert space via `exists_hilbertBasis_isStrictlyPositive_of_isRieszBasis`.

### 4. Pair-Frame Classes `[E]'` Over Complex Hilbert Spaces in Corrigendum Item 3

- **Location**: `main.tex:955-957` (Corrigendum Item 3).
- **Note**: Corrigendum Item 3 states that because $\mathcal{E} = \mathcal{R} = \mathcal{E}'$, the pair-frame subsets $[E]' = \{F \mid (E, F) \text{ is a pair frame}\}$ are pairwise disjoint and form a partition of $\mathcal{R}$ in a complex Hilbert space (claiming that non-disjointness in Example 6.9 is specific to real Hilbert spaces). In fact, the exact same vectors $e = \{(1, 0), (0, 1)\}$, $\delta = \{(0, 1), (1, 0)\}$, and $f = \{(0, 1), (1, 1)\}$ in $\mathbb{C}^2$ (`EuclideanSpace ℂ (Fin 2)`) yield invertible pair-frame operators $\begin{pmatrix} 0 & 1 \\ 1 & 1 \end{pmatrix}$ and $\begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}$ over $\mathbb{C}$, so $f \in [e]' \cap [\delta]'$ with $e \neq \delta$.
- **Formalization**:
  - `Papers/arxiv_2405_16990/Counterexamples.lean`: `erratum4_complex_pairframe_not_partition` proves `IsPairFrame ℂ erratum4E erratum4F`, `IsPairFrame ℂ erratum4Delta erratum4F`, and `erratum4E ≠ erratum4Delta` in `EuclideanSpace ℂ (Fin 2)`.

### 5. Coordinate-Order Typo in Example 6.13

- **Location**: `main.tex:804-806` (Example 6.13).
- **Note**: For $E = \{(1, 0), (0, 1)\}$ and $G = \{(0, \frac{1}{5}), (-1, \frac{13}{5})\}$ in $\mathbb{R}^2$, the text evaluates the quadratic form as $-\frac{4}{5}xy + \frac{13}{5}y^2$ and writes $(x, y) = (1, \frac{13}{4})$ as a vanishing point (`main.tex:806`). At $(1, \frac{13}{4})$, $-\frac{4}{5}(1)(\frac{13}{4}) + \frac{13}{5}(\frac{13}{4})^2 = \frac{13}{5}(\frac{169}{16} - 1) = \frac{1989}{80} \neq 0$; the true nonzero vanishing point is $(x, y) = (\frac{13}{4}, 1)$ (or $(13, 4)$).
- **Formalization & Repair**:
  - `Papers/arxiv_2405_16990/Counterexamples.lean`: `erratum5_printed_point_nonzero` proves the quadratic form at $(1, \frac{13}{4})$ equals $\frac{1989}{80} \neq 0$.
  - `Papers/arxiv_2405_16990/Examples.lean`: `example_72_not_isBiframe_eg` proves `¬ IsBiframe ℝ example72E example72G` using the valid vanishing point $(13, 4)$, and `example_72_isBiframeWithBounds_fg` verifies `IsBiframeWithBounds ℝ example72F example72G (1 / 6) 7`.

## Source & Attribution

- **Title**: *Biframes and some of their properties*
- **Author(s)**: M. Firouzi Parizi, A. Alijani, M. A. Dehghan
- **Copyright**: Copyright © 2024 M. Firouzi Parizi, A. Alijani, M. A. Dehghan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.16990 (`arXiv:2405.16990v1`); DOI: https://doi.org/10.1186/s13660-022-02844-7; arXiv math.FA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes M. Firouzi Parizi, A. Alijani, and M. A. Dehghan, *Biframes and some of their properties* (`main.tex`, `arXiv:2405.16990v1`, incorporating the published article and its appended Corrigendum), entirely inside `namespace Papers.arxiv_2405_16990` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

A **biframe** `(F, G) = ({f_k}, {g_k})` in a Hilbert space `H` over `𝕜` (`[RCLike 𝕜]`) generalizes frames, controlled frames, and dual frame pairs via the two-sided quadratic-form inequality
$$A \|x\|^2 \le \sum_k \langle f_k, x \rangle \langle x, g_k \rangle \le B \|x\|^2 \qquad (0 < A \le B).$$
Unconditional convergence (`HasSum`) of the scalar series `k ↦ ⟪f k, x⟫_𝕜 * ⟪x, g k⟫_𝕜` for all `x ∈ H` implies unconditional vector summability of `k ↦ ⟪f k, x⟫_𝕜 • g k`, defining the bounded invertible **biframe operator** `S_{F,G} : H →L[𝕜] H`.

## Module Map

| Module | Paper Coverage | Key Declarations (`Papers.arxiv_2405_16990`) |
|:--- |:--- |:--- |
| `Papers/arxiv_2405_16990/Defs.lean` | Sections 2–3 (`main.tex:82-229`) | `IsBiframeWithBounds`, `IsBiframe`, `IsParsevalBiframe`, `IsPairFrame`, `IsUControlledFrame`, `IsTUControlledFrame`, `IsBiorthogonal`, `IsGDualFrame`, `IsPosBoundedBelow`, `remark_3_1_i`, `remark_3_1_ii`, `remark_3_1_iii`, `prop_4_rpow_factorization`, `biframe_summable_vec`, `exists_hilbertBasis_isStrictlyPositive_of_isRieszBasis` |
| `Papers/arxiv_2405_16990/BiframeOperator.lean` | Section 4 (`main.tex:255-354, 395-519`) | `IsBiframe.biframeOp`, `IsBiframeWithBounds.re_inner_biframeOp_bounds`, `IsBiframe.isPositive_biframeOp`, `IsBiframe.isUnit_biframeOp`, `IsBiframe.adjoint_biframeOp`, `theorem_31_ii`, `corollary_44`, `theorem_43_left`, `theorem_43_right`, `theorem_43_complex`, `theorem_32`, `theorem_39`, `theorem_29_i`, `theorem_29_ii`, `theorem_29_parseval`, `corollary_46_i`, `corollary_46_ii`, `corollary_46_hilbertBasis` |
| `Papers/arxiv_2405_16990/Characterization.lean` | Section 5 (`main.tex:520-605`) | `exists_clm_eq_of_isBesselFamily`, `theorem_33`, `corollary_5_2_iff`, `corollary_5_2_isDualFramePair`, `theorem_69_tfae`, `theorem_69_i_iff_ii`, `theorem_69_ii_iff_iii`, `theorem_5_4_iff`, `theorem_5_4_isRieszBasis` |
| `Papers/arxiv_2405_16990/BRieszBases.lean` | Section 6 & Corrigendum (`main.tex:606-847, 947-957`) | `biframeClass`, `proposition_48`, `proposition_49`, `IsBRieszBasis`, `theorem_73_tfae`, `proposition_6_8_corrigendum`, `biframeRel`, `biframeSetoid`, `biframeClass_pairwiseDisjoint`, `iUnion_biframeClass_eq`, `pairFrameClass`, `IsPairFrameONB`, `proposition_53`, `proposition_57`, `theorem_59`, `corollary_61`, `corollary_62_dual`, `corollary_62_canonicalDual`, `corollary_62_biorthogonal` |
| `Papers/arxiv_2405_16990/Examples.lean` | Sections 3–6 (`main.tex:157-250, 355-393, 418-441, 680-811`) | `example_35_i_isBiframeWithBounds` through `example_35_v_not_isBiframe`, `example_37_isPairFrame`, `example_37_not_isBiframe`, `example_42_op_not_isSelfAdjoint`, `example_41_i_isParsevalBiframe`, `example_41_ii_isParsevalBiframe`, `example_71_ii_isBiframeWithBounds`, `example_54_isPairFrame_e`, `example_q4_not_isBiframe_fg`, `example_58_isParsevalBiframe`, `example_72_isBiframe_ef` |
| `Papers/arxiv_2405_16990/Counterexamples.lean` | Formalization notes witnesses & repairs | `erratum1_not_isBiframe`, `erratum2_printed_g1_mismatch`, `erratum3_corrigendum_a_fails`, `erratum3_reflection_onb_witness`, `erratum4_complex_pairframe_not_partition`, `erratum5_printed_point_nonzero` |

## Scope & Verification

All definitions, lemmas, propositions, theorems, corollaries, and concrete examples in `main.tex` are formalized on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`InnerProductSpace`, `HilbertBasis`, `ContinuousLinearMap`, `IsBesselFamily`, `IsHilbertFrame`, `IsRieszBasis`, `IsDualFramePair`, `IsStrictlyPositive`, `CFC.sqrt`) under standard Lean axioms. For mathematical and computational discrepancies in `arXiv:2405.16990v1` (including conditional series ordering, arithmetic/sign typos, and Corrigendum Items 1 and 3), formal counterexamples and repairs are documented in `## Formalization Notes` and proved in `Papers/arxiv_2405_16990/Counterexamples.lean`.
