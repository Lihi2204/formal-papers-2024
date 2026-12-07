# Formalization of `arxiv-2406.06206`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: Oliver Roche-Newton, *"A Lower Bound for the Number of Pinned Angles Determined by a Cartesian Product Set"*, `arXiv:2406.06206v1` (`main.tex`).

---

### 1. Theorem 1 (`main.tex`, Section 1, lines 129–138): Ambient Dimension Typo $B \subset \mathbb{R}^2$ vs $B \subset \mathbb{R}$ and Singleton Case $|B| = 1$

- **Source location**: `main.tex`, Section 1, lines 129–138 (Theorem 1):
  > *"For any finite set $B \subset \mathbb R^2$, $|\mathcal A(B \times B)| \gg |B|^{2+\frac{1}{14}}$. Moreover, there exists $q \in B \times B$ such that $|\{ \mathcal A(p,q,r) : p,r \in B \times B \}| \gg |B|^{2+\frac{1}{14}}$."*
- **Mathematical note**:
  1. Line 130 writes $B \subset \mathbb{R}^2$ (which would place $B \times B$ in $\mathbb{R}^4$), whereas $\mathcal{A}(p, q, r)$ is defined for planar points $p, q, r \in \mathbb{R}^2$ (`main.tex:58`), the abstract (`main.tex:49`) states *"for any $B \subset \mathbb{R}$, the Cartesian product set $B \times B$"*, and Section 3 (`main.tex:341–350`) orders $B \subset \mathbb{R}$ and embeds $B \times B \subset \mathbb{R}^2$.
  2. Footnote 1 (`main.tex:66–67`) defines $X \gg Y$ literally as $X \ge c Y$ for some absolute constant $c > 0$. When $|B| = 1$, $B \times B$ is a singleton in $\mathbb{R}^2$, and since $\mathcal{A}(p, q, r)$ is defined on triples of pairwise distinct points (`main.tex:58`), $\mathcal{A}(B \times B) = \emptyset$ has cardinality $0 < c \cdot 1^{2 + 1/14} = c$ for every $c > 0$ (and when $B = \emptyset$, no $q \in B \times B$ exists).
- **Lean 4 counterexample & amended statements**:
  - `Papers.arxiv_2406_06206.not_card_angleSet_euclideanProd_ge_of_card_eq_one` (`Papers/arxiv_2406_06206/MainTheorem.lean:412`) and `Papers.arxiv_2406_06206.not_exists_mem_euclideanProd_empty` (`MainTheorem.lean:427`).
  - `Papers.arxiv_2406_06206.exists_mem_euclideanProd_card_pinnedAngleSet_ge` (`MainTheorem.lean:251`), `Papers.arxiv_2406_06206.card_angleSet_euclideanProd_ge` (`MainTheorem.lean:363`), and `Papers.arxiv_2406_06206.exists_const_card_angleSet_and_pinnedAngleSet_euclideanProd_ge` (`MainTheorem.lean:371`), proved for all finite $B \subseteq \mathbb{R}$ with `2 ≤ B.card`.

---

### 2. Section 2 Convexity Remark and Lemma 1 (`main.tex:245–266`)

- **Source location**: `main.tex`, Section 2, lines 245–266:
  - Line 245: *"To apply Theorem 4 with the function $f(x)= \arctan(e^x)$, we need to verify the technical condition that the parametrically defined curve (4) is concave."*
  - Lines 247–253 (Lemma 1): *"Let $f(x)=\arctan(e^x)$ and suppose that $h_1<h_2<h_3$ are real numbers. The curve $\{(f(t+h_2)-f(t+h_1),f(t+h_3)-f(t+h_2)) : t\in \mathbb R\}$ is the graph of a strictly concave function."*
  - Line 258: displayed expression for $\frac{d^2y}{dx^2}$ stated to be strictly negative for all $t \in \mathbb{R}$.
- **Mathematical note**:
  1. Because $f'(x) = \frac{e^x}{1 + e^{2x}}$ and $f''(x) = \frac{e^x (1 - e^{2x})}{(1 + e^{2x})^2}$, $f(x) = \arctan(e^x)$ has an inflection point at $x = 0$: it is strictly convex on $(-\infty, 0]$ and strictly concave on $[0, \infty)$, rather than strictly convex on all of $\mathbb{R}$ as stated in Theorem 4 (`main.tex:232`).
  2. In the derivative calculation (`main.tex:258`), the factor $1 - e^{2t + h_1 + h_2}$ from
     $$\frac{dx}{dt} = f'(t + h_2) - f'(t + h_1) = \frac{(e^{h_2} - e^{h_1}) e^t (1 - e^{2t + h_1 + h_2})}{(1 + e^{2(t + h_1)})(1 + e^{2(t + h_2)})}$$
     is omitted, so $x(t)$ reverses direction at $t_* = -\frac{h_1 + h_2}{2}$. Concretely, for *every* triple of real numbers $h_1 < h_2 < h_3$, evaluating at $t_1 = -h_2$ and $t_2 = -h_1$ using $f(u) + f(-u) = \frac{\pi}{2}$ gives
     $$x(t_1) = f(0) - f(h_1 - h_2) = f(h_2 - h_1) - f(0) = x(t_2),$$
     whereas $y(t_2) < y(t_1)$ strictly; thus the parametric curve over $t \in \mathbb{R}$ is not the graph of any function $\varphi : \mathbb{R} \to \mathbb{R}$.
- **Lean 4 counterexamples & amended statements**:
  - `Papers.arxiv_2406_06206.not_strictConvexOn_univ_arctan_exp` (`Papers/arxiv_2406_06206/ArctanExpConcavity.lean:161`) and `Papers.arxiv_2406_06206.not_exists_graph_arctan_exp_shift_diff_univ` (`ArctanExpConcavity.lean:178`).
  - `Papers.arxiv_2406_06206.strictConvexOn_Iic_arctan_exp` (`ArctanExpConcavity.lean:132`), `Papers.arxiv_2406_06206.exists_strictConcaveOn_arctan_exp_shift_diff_Iic` (`ArctanExpConcavity.lean:325`), and `Papers.arxiv_2406_06206.exists_strictConcaveOn_arctan_exp_shift_diff_Iic_neg` (`ArctanExpConcavity.lean:436`) establish strict convexity of $f$ on $(-\infty, 0]$ and strict concavity of the shift-difference graph on $t \in (-\infty, -(h_1 + h_2)/2]$ (and $(-\infty, -h_3]$).
  - Splitting $X$ and $Y$ at an order median so at least half of $X \times Y$ has differences of one sign and reflecting positive differences via $f(u) = \frac{\pi}{2} - f(-u)$ yields Theorem 3 unconditionally for all finite sets $X, Y \subseteq \mathbb{R}$ (`Papers.arxiv_2406_06206.card_four_nsmul_sub_three_nsmul_arctan_exp_ge`, `Papers/arxiv_2406_06206/ArctanExpExpander.lean:328`).

## Source & Attribution

- **Title**: *A Lower Bound for the Number of Pinned Angles Determined by a Cartesian Product Set*
- **Author(s)**: Oliver Roche-Newton
- **Copyright**: Copyright © 2025 Oliver Roche-Newton (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.06206 (`arXiv:2406.06206v1`, `main.tex`); DOI: https://doi.org/10.1007/s00493-025-00135-5; *Combinatorica*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes every definition, construction, intermediate lemma, and theorem of Oliver Roche-Newton's `arXiv:2406.06206v1` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with **zero** custom or megatheorem axioms:

- For every finite subset $B \subset \mathbb{R}$ with $|B| \ge 2$, the planar Cartesian product $B \times B \subset \mathbb{R}^2$ contains a centre $q \in B \times B$ determining at least $2^{-42} |B|^{2 + 1/14}$ distinct unoriented Euclidean pinned angles (hence $|\mathcal{A}(B \times B)| \ge 2^{-42} |B|^{2 + 1/14}$), proved both in logarithm-free form via an exact Cauchy–Schwarz rank-energy cancellation in the three-shift convex expander squeezing argument and in explicit logarithmic-denominator form.
- All foundational incidence-geometric and additive-combinatorial ingredients cited or proved in the paper — Szemerédi–Trotter $t$-rich line bounds, bipartite Beck's theorem and Beck's two-extremes dichotomy, the baseline linear bound $|\mathcal{A}(P)| \gg |P|$ together with its Figure 1 symmetric-tangent $O(n)$ sharpness configuration, the Hanson–Roche-Newton–Senger three-shift convex expander, the unconditional $|4f(X - Y) - 3f(X - Y)| \ge \min(|X|, |Y|)^{5/2} / 2048$ bound for $f(x) = \arctan(e^x)$, and the Plünnecke–Ruzsa $4T - 3T$ step — are proved unconditionally under standard Lean axioms.

## Module Architecture

### Reusable `PaperLib` Foundations

1. **`PaperLib/Combinatorics/PlanarIncidence/RichLines.lean`** (658 lines):
   Spanned pair lines (`AffineSubspace.planarPairLines`), point pencils (`AffineSubspace.planarPencilLines`), $t$-rich spanned lines (`AffineSubspace.planarRichPairLines`), the $O(|S|^2 / t^3 + |S| / t)$ rich-line upper bound deduced from `PaperLib.Combinatorics.PlanarIncidence.SzemerediTrotter`, collinearity-incidence equivalences, and guarded non-vertical slope bijections.
2. **`PaperLib/Combinatorics/PlanarIncidence/Beck.lean`** (564 lines):
   Bipartite Beck's theorem for pencils (`AffineSubspace.exists_card_planarPencilLines_ge_bipartiteBeck`) and guarded non-vertical slopes (`AffineSubspace.exists_card_slopes_ge_bipartiteBeck`) with explicit constant `bipartiteBeckConst = 1 / 2 ^ 19`, Beck's two-extremes dichotomy (`AffineSubspace.exists_line_or_planarPencilLines_ge_beck`), and parabola/collinear witnesses.
3. **`PaperLib/Combinatorics/Additive/ConvexSqueezing.lean`** (715 lines):
   Fixed-width convex/concave secant monotonicity (`StrictConvexOn.sub_lt_sub_of_lt`, `StrictConcaveOn.sub_lt_sub_of_lt`), sorted minimum-gap equivalence, Cauchy–Schwarz rank-energy cancellation (`Finset.sub_one_pow_three_le_sixteen_mul_sum_rank`), and the Hanson–Roche-Newton–Senger three-shift convex expander (`Finset.card_threeShift_expander_ge_nat`, `Finset.card_threeShift_expander_ge_real`, `Finset.card_threeShift_expander_ge_div_log_cube`).
4. **`PaperLib/Combinatorics/Additive/ConvexExpander.lean`** (587 lines):
   Two-set difference convex expander (`Finset.card_four_nsmul_sub_three_nsmul_image_sub_ge`), global $e^x + e^{2x}$ shift-difference curvature witness, and quadratic $f(x) = x^2$ sharpness counterexample.

### Paper Modules (`Papers/arxiv_2406_06206/`, `namespace Papers.arxiv_2406_06206`)

| Module | Lines | Mathematical Content |
|:--- | ---: |:--- |
| `Papers/arxiv_2406_06206/Defs.lean` | 625 | `pinnedAngleSet`, `angleSet`, collinearity characterization $\mathcal{A}(S) \subseteq \{0, \pi\}$, `euclideanPair`, `euclideanProd`, collinear subset bound $|T| \le \max(|A|, |B|)$, and order-separated halving of finite subsets of $\mathbb{R}$ |
| `Papers/arxiv_2406_06206/AngleBridges.lean` | 670 | Right-half-plane `arctan` angle formula, logarithmic difference bridge $X = \log(B_2 - b)$, $Y = \log(B_2 - a)$, pencil-to-angle and off-line collinearity angle bounds, and triangle/collinear witnesses |
| `Papers/arxiv_2406_06206/ArctanExpConcavity.lean` | 460 | Analytic theory and half-line convexity/concavity of $x \mapsto \arctan(e^x)$, global convexity and full-line curve counterexamples, and repaired strict concavity on $(-\infty, -(h_1 + h_2)/2]$ |
| `Papers/arxiv_2406_06206/ArctanExpExpander.lean` | 433 | Three-shift convex expander bounds in log-free and guarded `2 ≤ #A` logarithmic forms, and unconditional $|4f(X - Y) - 3f(X - Y)|$ bounds for $f(x) = \arctan(e^x)$ over all finite $X, Y \subseteq \mathbb{R}$ |
| `Papers/arxiv_2406_06206/LinearAndBeck.lean` | 647 | Baseline linear bound $|\mathcal{A}(P)| \gg |P|$ (Eq. (1)), collinear $O(1)$ sharpness, Figure 1 `symmetricTangentSet` non-collinear $O(n)$ sharpness, and Theorem 2 |
| `Papers/arxiv_2406_06206/MainTheorem.lean` | 498 | Plünnecke–Ruzsa $4T - 3T$ inequality, quadratic slope bound (Eq. (5)), two-sided pinned-angle comparison (Eq. (6)), Theorem 1, $|B| \le 1$ counterexamples, and $3 \times 3$ grid witness |
| `Papers/arxiv_2406_06206.lean` | 113 | Top-level umbrella exporting all six paper modules |

## Source-to-Lean Correspondence (`arXiv:2406.06206v1`)

| Compiled source item (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2406_06206`) | Module |
|:--- |:--- |:--- |
| Angle sets $\mathcal{A}(p, q, r)$, $\mathcal{A}(P)$ (`lines 58–61`) | `pinnedAngleSet`, `angleSet`, `collinear_coe_iff_angleSet_subset_zero_pi` | `Defs.lean` |
| Eq. (1) (`lines 63–72`) | `exists_card_pinnedAngleSet_ge_linear_of_not_collinear`, `card_angleSet_ge_linear_of_not_collinear` | `LinearAndBeck.lean` |
| Collinear sharpness (`lines 63–72`) | `exists_collinear_finset_card_eq_and_card_angleSet_le_two` | `LinearAndBeck.lean` |
| Figure 1 (`lines 73–110`) | `symmetricTangentSet`, `card_symmetricTangentSet`, `not_collinear_symmetricTangentSet`, `card_angleSet_symmetricTangentSet_le` | `LinearAndBeck.lean` |
| Theorem 1 (`lines 129–138`, `339–373`) | `exists_mem_euclideanProd_card_pinnedAngleSet_ge`, `card_angleSet_euclideanProd_ge`, `exists_const_card_angleSet_and_pinnedAngleSet_euclideanProd_ge`, `exists_mem_euclideanProd_card_pinnedAngleSet_ge_div_log_rpow` | `MainTheorem.lean` |
| Eq. (2) (`lines 155–162`) | `AffineSubspace.planarRichPairLines`, `AffineSubspace.card_planarRichPairLines_le` | `RichLines.lean` |
| Theorem 2 (`lines 146–217`) | `AffineSubspace.exists_card_planarPencilLines_ge_bipartiteBeck`, `AffineSubspace.exists_card_slopes_ge_bipartiteBeck`, `exists_card_directions_ge_bipartiteBeck`, `exists_const_bipartiteBeck_directions` | `Beck.lean`, `LinearAndBeck.lean` |
| Theorem 3 (`lines 220–226`, `269–310`) | `card_four_nsmul_sub_three_nsmul_arctan_exp_ge`, `card_four_nsmul_sub_three_nsmul_arctan_exp_ge_div_log_cube` | `ArctanExpExpander.lean` |
| Theorem 4 (`lines 231–243`) | `Finset.card_threeShift_expander_ge_real`, `Finset.card_threeShift_expander_ge_div_log_cube`, `card_threeShift_mainExpander_log_free`, `card_threeShift_mainExpander_div_log_cube` | `ConvexSqueezing.lean`, `ArctanExpExpander.lean` |
| Lemma 1 (`lines 247–266`) | `exists_strictConcaveOn_arctan_exp_shift_diff_Iic`, `exists_strictConcaveOn_arctan_exp_shift_diff_Iic_neg`, `not_strictConvexOn_univ_arctan_exp`, `not_exists_graph_arctan_exp_shift_diff_univ` | `ArctanExpConcavity.lean` |
| Order-separated halving (`lines 341–346`) | `exists_disjoint_subsets_card_eq_div_two_lt` | `Defs.lean` |
| Eq. (5) (`lines 347–350`) | `exists_mem_card_div_sub_ge_of_order_separated` | `MainTheorem.lean` |
| Arctan angle formula (`lines 351–354`) | `angle_euclideanPair_eq_abs_arctan_sub_arctan` | `AngleBridges.lean` |
| Eq. (6) (`lines 355–361`) | `card_pinnedAngleSet_insert_bounds`, `card_sub_arctan_div_le_pinnedAngleSet` | `AngleBridges.lean`, `MainTheorem.lean` |
| Logarithmic bridge (`lines 362–366`) | `image_arctan_div_eq_image_arctan_exp_sub` | `AngleBridges.lean` |
| Plünnecke step (`lines 367–372`) | `card_four_nsmul_sub_three_nsmul_mul_pow_six_le` | `MainTheorem.lean` |
