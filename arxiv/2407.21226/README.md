# Formalization of *Polyhedral geometry of refined $q,t$-Catalan numbers* (`arXiv:2407.21226v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### Formalization notes and Statement Discrepancies (`arXiv:2407.21226v1`)

During formalization of Matthias Beck, Mitsuki Hanada, Max Hlavacek, John Lentfer,
Andrés R. Vindas-Meléndez, and Katie Waddle, *"Polyhedral geometry of refined $q,t$-Catalan
numbers"*, `arXiv:2407.21226v1` (`paper_v1.tex`), the following
discrepancies between the compiled preprint text and the underlying mathematics were observed and
repaired.

### 1. Theorem 5.2 numerator global `-1` sign (`paper_v1.tex` lines 1689–1708)

- **Printed statement**: In Theorem 5.2 (`paper_v1.tex` lines 1689–1708), the
  generating series
  `G(x, y, q, t) = \sum_{k, m \ge 0} C_{(k, k+m, k+m, k+m)}(q, t) x^k y^m` is stated as
  `M / ((1 - x q^6)(1 - x t^6)(1 - x q^3 t)(1 - x q t^3)(1 - x q^2 t^2)(1 - y q^3)(1 - y t^3)(1 - y q t))`
  where the displayed polynomial `M` ends with `... - 1`, so `M(0, 0, q, t) = -1`.
- **Note**: Evaluating the left-hand side at `(k, m) = (0, 0)` gives the constant term
  `C_{(0, 0, 0, 0)}(q, t) = 1` (since the unique `(0, 0, 0, 0)`-Dyck path is the trivial path of
  area `0` and bounce `0`), whereas the displayed `M` has constant term `-1`. More generally,
  adding the twelve subcase generating functions in Section 5 (`paper_v1.tex` lines 1827–1945)
  with `z_1 = z_2 = z_3 = 1` produces `-M` rather than `M`, so every coefficient of `M` has the
  opposite sign (e.g., at `(k, m) = (1, 1)` and `q = t = 1`, `[x^1 y^1](D \cdot G) = -22` while
  `[x^1 y^1] M = +22`).
- **Repair & compiling witnesses**: `HookGeneratingFunction.lean` proves
  `Papers.arxiv_2407_21226.thm_kaaa_mul_denom` and `thm_kaaa_eq` using `hookNumerator := -hookDisplayedM`,
  and records compiling counterexamples in `erratum_thm52_constant_term_witness` (`(k, m) = (0, 0)`)
  and `erratum_thm52_positive_witness` (`(k, m) = (1, 1)` with `k > 0, m > 0`).

### 2. Section 3 cone $C_2$ inequality and intersection denominator (`paper_v1.tex` lines 788, 963)

- **Printed statements**:
  1. Subsection 3.2 (`paper_v1.tex` line 788) writes the defining inequalities of $C_2$ as
     `r_2 + k_2 - r_3 \ge 2 k_2` and `r_2 \le k_2`.
  2. Subsection 3.4 (`paper_v1.tex` line 963) writes the subtracted intersection series
     `F_{1 \cap 2}` in the sum `F_1 + F_2 + F_3 - \dots` with `(1 - x_1 t)` in the denominator
     instead of `(1 - x_1 t^2)`.
- **Discrepancy & repair**:
  1. For `C_2` (where `r_2 \le k_2`, so `\min(r_2, k_2) = r_2`), the bounce inequality defining
     the second linear region is `r_2 + k_2 - r_3 \ge 2 r_2`, not `2 k_2`. At the positive
     `(1, 2, 1)`-Dyck path `(k_1, k_2, k_3, r_2, r_3) = (1, 2, 1, 0, 0) \in C_2 \cap \mathbb{Z}^5`,
     `r_2 + k_2 - r_3 = 2 \ge 2 r_2 = 0` holds while `2 \ge 2 k_2 = 4` fails.
  2. Four lines earlier (`paper_v1.tex` line 959), `F_{1 \cap 2}` is correctly given as
     `1 / ((1 - x_1 t^2)(1 - x_3)(1 - x_1 x_2 q t))`, matching the `[x_1^1 x_2^0 x_3^0]`
     coefficient `t^2 \ne t` from `bounce(1, 0, 0, 0) = 2`.
- **Compiling witnesses**: `ThreePart.lean` verifies both points in
  `erratum_sec3_coneC2_ineq_witness` and `erratum_sec3_line963_intersection_denom_witness`.

### 3. Section 4 piecewise bounce formula (`paper_v1.tex` lines 1007–1018)

- **Printed statement**: In the eight-branch piecewise display of `\mathrm{bounce}(D)` for
  `(k, k, k, k)`-Dyck paths (`paper_v1.tex` lines 1004–1019):
  1. Branches 3, 4, and 8 (lines 1007, 1008, 1017) print the domain condition `b < 2k - 2`
     rather than `b < 2k - 2a` (in contrast to lines 1011, 1012, 1014, 1093, 1290, and 1299).
  2. Branch 5 (Part 2, Case 3; line 1011) prints `3a + b + c / 3` without ceiling brackets
     `\lceil c / 3 \rceil`.
  3. Branch 7 (Part 3, Case 2; lines 1014–1016) prints
     `2a + \frac{b + 1}{2} + k + \frac{3a + \frac{3(b+1)}{2} + c - 3k - 1}{2}` without ceiling
     brackets on the final fraction.
- **Repair & compiling witnesses**: `FourEqualBounce.lean` defines `bounceFourEqual` with
  `b < 2k - 2a` and integer ceilings in branches 5 and 7, proves exact equality
  `(D.bounce : ℤ) = bounceFourEqual k (D.eastRun 0) (D.eastRun 1) (D.eastRun 2)` from
  `KDyckPath.bounce` (`kDyckPath_bounce_fourEqual_eq`), and exhibits positive `(k, k, k, k)`-Dyck
  paths witnessing each discrepancy in `erratum_sec4_bound_omits_a_witness` (`k = 2`,
  `(a, b, c) = (0, 2, 0)`), `erratum_sec4_case23_missing_ceil_witness` (`k = 1`,
  `(a, b, c) = (0, 0, 1)`), and `erratum_sec4_case32_missing_ceil_witness` (`k = 2`,
  `(a, b, c) = (1, 1, 2)`).

### 4. Section 4 intermediate parallelepiped displays in $C_{3.1}$ and $C_{2.2}$ (`paper_v1.tex` lines 1424, 1519)

- **Printed statements**:
  1. In Part 3, Case 1 (`paper_v1.tex` lines 1424–1428), the preprint writes
     `\Pi(C_{3.1}) \cap \mathbb{Z}^4 = \{(0, 0, -1, 1), (1, 0, 0, 2)\}` and numerator
     `z_2^{-1} z_3 + y z_3^2` for `\sigma_{C_{3.1}}` (before discarding the even-`b` term on line
     1434).
  2. In Part 2, Case 2 (`paper_v1.tex` lines 1518–1519), the preprint writes the numerator of
     `\sigma_{C_{2.2}}` as `y^2 z_1 z_3^3 + y^2 z_1 z_3^4 + y^2 z_1 z_2 z_3 + y^2 z_1 z_2 z_3^2`
     (corresponding to `(2, 1, 0, 3), (2, 1, 0, 4), (2, 1, 1, 1), (2, 1, 1, 2)`), whereas
     `(2, 1, 1, 1) \notin C_{2.2}` (`2 \cdot 1 = 2 < 6 \cdot 2 - 6 \cdot 1 - 3 \cdot 1 = 3`) and
     the actual fourth parallelepiped point in `\Pi(C_{2.2}) \cap \mathbb{Z}^4` is `(2, 1, 1, 3)`
     (`y^2 z_1 z_2 z_3^3`).
- **Discrepancy & repair**: Neither display typo affects the downstream odd-`b` / even-`b` series
  `H_{3.1}`, `H_{2.2}`, or Theorem 4.1 because those specific terms have the parity discarded in
  the next step. For `C_{3.1}`, `(1, 0, 0, 2) \notin C_{3.1}` (since
  `2 \cdot 2 = 4 < 6 \cdot 1 - 0 - 3 + 2 = 5`), and the actual second lattice point of
  `\Pi(C_{3.1})` is `(1, 0, 0, 3)` (numerator `z_2^{-1} z_3 + y z_3^3`). For `C_{2.2}`, the four
  parallelepiped points are `{(2, 1, 0, 3), (2, 1, 0, 4), (2, 1, 1, 2), (2, 1, 1, 3)}`, giving
  numerator `y^2 z_1 z_3^3 + y^2 z_1 z_3^4 + y^2 z_1 z_2 z_3^2 + y^2 z_1 z_2 z_3^3`.
- **Compiling witnesses**: Verified in `FourEqualCones.lean` via `parLatticePoints_fourCone31`,
  `parLatticePoints_fourCone22`, `erratum_sec4_cone31_par_witness`, and
  `erratum_sec4_cone22_par_witness`.

## Source & Attribution

- **Title**: *Polyhedral geometry of refined $q,t$-Catalan numbers*
- **Author(s)**: Matthias Beck, Mitsuki Hanada, Max Hlavacek, John Lentfer,
  Andrés R. Vindas-Meléndez, Katie Waddle
- **Copyright**: Copyright © 2024 Matthias Beck, Mitsuki Hanada, Max Hlavacek, John Lentfer,
  Andrés R. Vindas-Meléndez, Katie Waddle (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.21226 (`arXiv:2407.21226v1`, `paper_v1.tex`);
  *Journal of Combinatorics* 17 (2026), no. 2, 179–221.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion
  [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the
  source preprint. No endorsement by or affiliation with the original authors or copyright
  holders is implied.

## Scope & Conditional Hypotheses

All results in Sections 2–6 of `arXiv:2407.21226v1` (`paper_v1.tex`,
with `namespace Papers.arxiv_2407_21226`) are formalized on shared combinatorial and polyhedral
carriers:

- Classical Dyck paths, `area`, `bounce`, and $C_n(q, t)$ (`Combinatorics.GridDyckPath`,
  `Combinatorics.qtCatalan`, `Combinatorics.qtCatalanPoly` in
  `PaperLib.Combinatorics.QtCatalan.Defs`),
- Refined $\vec{k}$-Dyck paths, red ranks, Xin–Zhang rank-tableau `bounce`, `refinedQtCatalan`,
  and partition-indexed `partitionQtCatalan` (`Combinatorics.KDyckPath` in
  `PaperLib.Combinatorics.QtCatalan.KDyckPath`),
- Half-open simplicial cones, fundamental parallelepipeds, tiling decompositions, and multivariate
  integer-point generating series (`Convex.HalfOpenSimplicialCone`, `Convex.weightedIntPointSeries`,
  and `Convex.intPointTransform` in
  `PaperLib.Geometry.Convex.IntegerPointTransform.{Defs,Tiling,GeneratingFunction}`).

**Conditional hypotheses and scope notes**:

- Corollary 2.4 (`sum_gridDyckPath_area_bounce_symm` in `Background.lean`) takes the
  Garsia–Haglund $q,t$-Catalan polynomial symmetry
  `MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (qtCatalanPoly n) = qtCatalanPoly n` as an
  explicit hypothesis so that every declaration in the formalization depends solely on standard
  Lean axioms.
- Conjecture 5.1 (Beck–Hanada–Hlavacek–Lentfer–Vindas-Meléndez–Waddle) and Xin–Zhang's
  near-rectangular conjecture are formalized as `Prop` definitions
  `Combinatorics.BeckHookStepSymmetryConjecture` and
  `Combinatorics.XinZhangNearRectangularConjecture` in
  `PaperLib.Combinatorics.QtCatalan.Conjectures`. The conditional statements in Remark 6.3
  (`beckHookStepSymmetryConjecture_snoc_poly_symm` and `beckHookStepSymmetryConjecture_snoc_symm`)
  take `BeckHookStepSymmetryConjecture` as an explicit hypothesis, and `HookGeneratingFunction`
  settles Conjecture 5.1 unconditionally in dimension $4$ for $k \le a$
  (`refinedQtCatalan_kaaa_symm_of_le`).
- Section 6.3 briefly recalls the Schiffmann-algebra generalized $q,t$-Catalan polynomial
  $C_{\mathbf{b}}(q, t)$ of Gorsky–Hawkes–Schilling–Rainbolt / Blasiak et al. by way of external
  motivation; the paper's own calculation there ($C_{(1, 2, 1)}(q, t)$) is formalized in
  `FurtherDirections.lean` (`refinedQtCatalan_121`).
- **Formalization notes**: `HookGeneratingFunction.lean` proves the amended Theorem 5.2
  (`thm_kaaa_eq`) with numerator `-hookDisplayedM` rather than the negated polynomial displayed in
  Theorem 5.2 of `paper_v1.tex`, and Sections 3–5 record compiling counterexamples for seven
  display discrepancies in `## Formalization Notes`.

## Module Map

- `Papers/arxiv-2407.21226.lean` — Root module importing and exporting all nine paper modules.
- `Papers/arxiv-2407.21226/Background.lean` — Section 2: Corollary 2.4 symmetry
  (`sum_gridDyckPath_area_bounce_symm`), $C_3(q, t)$ (`qtCatalan_three_eq`, Figure 1), forgetful
  map `toGridDyckPathOfSum`, Remark 2.6 non-recoverability
  (`exists_pos_kDyckPath_ne_same_gridDyckPath`) and Figure 2 evaluations, all-ones bijection
  `kDyckPathOnesEquivGridDyckPath` (`refinedQtCatalan_ones_eq_qtCatalan`), and Lemma 2.10
  three-part bounce formula (`bounceThreePart`, `kDyckPath_bounce_threePart_eq`).
- `Papers/arxiv-2407.21226/ThreePart.lean` — Section 3: 5D cone `threePartValidSet` and
  `threePartSigmaEquiv`; simplicial cones `coneC1`, `coneC2`, `coneC3`, `coneC12` and integer-point
  transforms; disjoint tiling `C_3 ∩ ℤ^5 = A ⊔ B`; subcase series `seriesF1`, `seriesF2`,
  `seriesF3A`, `seriesF3B`, `seriesF3`, `seriesF12`; Theorem 3.1 (`thm_k1k2k3_mul_denom`,
  `thm_k1k2k3_eq`); and $q,t$-symmetry for 2-part vectors (`refinedQtCatalan_twoPart_symm`),
  3-part vectors (`refinedQtCatalan_threePart_symm`), and partitions of length $2$ and $3$.
- `Papers/arxiv-2407.21226/FourEqualBounce.lean` — Section 4: $(k, a, b, c)$ parameterization
  `fourEqualValidSet`, `ofFourEqual`, `kDyckPathFourEqualEquiv`, `fourEqualSigmaEquiv`, area
  (`kDyckPath_area_fourEqual_eq`), Niu's 8-branch bounce formula (`bounceFourEqual`), and proof of
  `kDyckPath_bounce_fourEqual_eq` from `KDyckPath.bounce`.
- `Papers/arxiv-2407.21226/FourEqualCones.lean` — Section 4: generators `fourGen₁`–`fourGen₈`,
  half-open cones `fourCone11A`–`fourCone33` (and `fourCone31NegOne` for the $b = -1$ slice of
  $C_{3.1}$), fundamental parallelepipeds, unweighted transforms $\sigma_C$, and the disjoint
  eight-branch partition `fourBranchFamily`.
- `Papers/arxiv-2407.21226/FourEqualGeneratingFunction.lean` — Section 4: eight subcase
  generating functions `fourGenPart11`–`fourGenPart33`, specialization $y_1 = y_2 = y_3 = 1$,
  Theorem 4.1 (`thm_kkkk_mul_denom`, `thm_kkkk_eq`), and $q,t$-symmetry of
  $C_{(k, k, k, k)}(q, t)$ and $C_{(k^4)}(q, t)$.
- `Papers/arxiv-2407.21226/HookBounce.lean` — Section 5: $(k, m, a, b, c)$ parameterization
  `hookFourValidSet`, `kDyckPathHookFourEquiv`, `hookFourValidSetEquiv`, area formula
  (`kDyckPath_area_hookFour_eq`), 12-branch bounce formula (`bounceHookFour`), and proof of
  `kDyckPath_bounce_hookFour_eq`.
- `Papers/arxiv-2407.21226/HookCones.lean` — Section 5: generators `hookV1`–`hookV12`, 12
  subcase domains `hookPart11Set`–`hookPart52Set`, and 17 simplicial cones
  `hookCone11`–`hookCone52E` triangulating Parts 1–5.
- `Papers/arxiv-2407.21226/HookGeneratingFunction.lean` — Section 5: 12 subcase generating
  functions `hookGenPart11`–`hookGenPart52`, specialization $z_1 = z_2 = z_3 = 1$, repaired
  Theorem 5.2 (`thm_kaaa_mul_denom`, `thm_kaaa_eq`), sign-formalization note witnesses, and $q,t$-symmetry
  of $C_{(k, a, a, a)}(q, t)$ for $k \le a$ (`refinedQtCatalan_hookFour_symm`,
  `refinedQtCatalan_kaaa_symm_of_le`).
- `Papers/arxiv-2407.21226/FurtherDirections.lean` — Section 6: Figures 7–10 symmetry,
  asymmetry, and cancellation examples for $\lambda = (3, 1, 1, 1)$ and $(2, 1, 1, 1)$;
  Proposition 6.1 (`area_and_bounce_extend_valid_kDyckPath`), Corollary 6.2
  (`kDyckPathChangeLastEquiv`, `refinedQtCatalan_snoc_eq`), Remark 6.3 specializations (including
  conditional `(k, a, ..., a, l)` symmetry), and Subsection 6.3 evaluation `refinedQtCatalan_121`.
- `## Formalization Notes` — Source statement and display discrepancies backed by
  compiling Lean witnesses.
