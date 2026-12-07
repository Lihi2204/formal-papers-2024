# Maximal Number of Skew Lines on Fermat Surfaces (`arXiv:2403.15666v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All notes below pertain strictly to the compiled text of Sally Andria, Jacqueline Rojas, and Wállace Mangueira, *Maximal number of Skew lines on Fermat Surfaces*, `arXiv:2403.15666v2` (`main.tex`, lines 1–1475). None of these typographical discrepancies affect the main classification theorem (Theorem 4.7), which holds exactly as stated.

---

### 1. Difference-Index Orientation in Proposition 1.2(a) (`s = 1`) and Downstream `C⁰` Tables

- **Compiled source location (`arXiv:2403.15666v2`)**:
  - Section 1, Proposition 1.2 (item `(a)` for `s = 1`, `main.tex` line 241), where the incidence condition under equation `(1.0.1)` (`main.tex` lines 156–168) is written as $L^0_{a,b} \cap L^1_{k,i} \ne \emptyset \iff b - a \equiv_d k$.
  - Downstream uses of $\varphi_{d,-}(k,i) = r_d(i - k)$ for $L^0 \cap L^1$ disjointness in Section 2, Corollary 2.6(a) (`main.tex` lines 386–387), Example 2.8 (`main.tex` lines 408–421), Section 4, Example 4.2 (`main.tex` lines 718–732), and Section 4, Example 4.3 for $d = 11$ (`main.tex` lines 791–804).
- **Mathematical explanation**:
  In equation `(1.0.1)` (Section 1), the lines $L^0_{a,b}$ and $L^1_{k,i}$ are defined by
  $$
  L^0_{a,b} : \begin{cases} y = \eta^b x,\\ w = \eta^a z, \end{cases}
  \qquad
  L^1_{k,i} : \begin{cases} x = \eta^{k+i} z,\\ y = \eta^i w. \end{cases}
  $$
  Substituting $x = \eta^{k+i} z$ and $w = \eta^a z$ into the two expressions for $y$ gives $\eta^{b+k+i} z = y = \eta^{i+a} z$ (with $z \ne 0$ on any common point), which holds for a primitive $d$-th root of unity $\eta$ if and only if $b + k \equiv a \pmod d$, i.e.
  $$
  a - b \equiv k \pmod d,
  $$
  rather than $b - a \equiv k \pmod d$.
  - Consequently, in Corollary 2.6(a), $\mathrm{C}^0 \cup \mathrm{C}^1$ is skew if and only if $\mathrm{C}^1 \cap \mathcal{L}^1_k = \emptyset$ for every $k \equiv a - b \pmod d$ with $L^0_{a,b} \in \mathrm{C}^0$ (`phiRevMinusMap`), rather than $k \in \varphi_{d,-}(\mathrm{C}^0) = \{r_d(b - a) \mid L^0_{a,b} \in \mathrm{C}^0\}$.
  - In Example 2.8 (`d = 5`), Example 4.2 (`d = 7`), and Example 4.3 (`d = 11`), the $\mathrm{C}^0$ tables list $r_d(b - a) = \varphi_{d,-}(a,b)$ and choose $\mathrm{C}^1$ avoiding those columns; under `(1.0.1)`, $L^0_{2,0}$ meets $L^1_{2,0}$ in Example 2.8 ($2 - 0 \equiv 2 \pmod 5$), $L^0_{6,1}$ meets $L^1_{5,5}$ in Example 4.2 ($6 - 1 \equiv 5 \pmod 7$), and $L^0_{1,4}$ meets $L^1_{8,0}$ in Example 4.3 ($1 - 4 \equiv 8 \pmod{11}$). (As minor typographical slips in the prose of Examples 2.8 and 4.2, lines 420 and 731 also write $\mathrm{C}^1 \cap \mathcal{L}^2_k = \emptyset$ where $\mathrm{C}^1 \cap \mathcal{L}^1_k = \emptyset$ is meant.)
  - By contrast, in Example 4.3 for $d = 9$ ($\varphi_{9,-}(\mathrm{C}^0) = \{0, 3, 6\}$) and in Proposition 4.4 ($d = 4k + 1$, $\varphi_{d,-}(\mathrm{C}^0) = \{0, 2k - 1, 2k + 2\}$), the set of differences is invariant under negation modulo $d$, so those two families are skew verbatim as printed.
- **Lean counterexamples (on genuine projective Fermat surfaces)**:
  - `Papers.arxiv_2403_15666.fermatLine0_inter_fermatLine1_eq_empty_of_sub_modEq_three` and `Papers.arxiv_2403_15666.exists_fermatLine0_inter_fermatLine1_eq_empty_of_sub_modEq_three` (`LineIntersections.lean`): on $\mathrm{F}_3$ with $(a,b,k,i) = (0,1,1,0)$, $(b : \mathbb{Z}) - a \equiv k \pmod 3$ holds while $L^0_{0,1} \cap L^1_{1,0} = \emptyset$.
  - `Papers.arxiv_2403_15666.not_isSkewFamily_union_of_inter_phiMinusMap_eq_empty_three` and `Papers.arxiv_2403_15666.exists_not_isSkewFamily_union_of_inter_phiMinusMap_eq_empty_three` (`SkewCharacterizations.lean`): on $\mathrm{F}_3$, $\mathrm{C}^0 = \{L^0_{0,1}\}$ and $\mathrm{C}^1 = \{L^1_{2,0}\}$ satisfy $\mathrm{C}^1 \cap \mathcal{L}^1_k = \emptyset$ for all $k \in \varphi_{3,-}(\mathrm{C}^0) = \{1\}$, yet $L^0_{0,1} \cap L^1_{2,0} \ne \emptyset$.
  - `Papers.arxiv_2403_15666.not_isSkewFamily_exampled5Printed` / `Papers.arxiv_2403_15666.exists_not_isSkewFamily_exampled5Printed` (`SkewCharacterizations.lean`), `Papers.arxiv_2403_15666.not_isSkewFamily_exampled7Printed` / `Papers.arxiv_2403_15666.exists_not_isSkewFamily_exampled7Printed` (`GeneralDegrees.lean`), and `Papers.arxiv_2403_15666.not_isSkewFamily_exampled11Printed` / `Papers.arxiv_2403_15666.exists_not_isSkewFamily_exampled11Printed` (`GeneralDegrees.lean`).
- **Amended Lean statements**:
  - `Papers.arxiv_2403_15666.nonempty_inter_fermatLine0_fermatLine1_iff` and `Papers.arxiv_2403_15666.nonempty_inter_fermatLine0_fermatLine1_iff_phiRevMinusMap` (`LineIntersections.lean`).
  - `Papers.arxiv_2403_15666.isSkewFamily_union_fermatFamily0_fermatFamily1_iff` and `Papers.arxiv_2403_15666.isSkewFamily_union_fermatFamily0_fermatFamily1_iff_disjoint_image` (`SkewCharacterizations.lean`).
  - Transposing $(a,b) \mapsto (b,a)$ in $\mathrm{C}^0$ preserves $\varphi_{d,+}(a,b) = r_d(a + b)$ and turns $r_d(a - b)$ into the intended table values, yielding $13$, $21$, and $33$ skew lines in `Papers.arxiv_2403_15666.isSkewFamilyIn_exampled5Repaired` (`SkewCharacterizations.lean`), `Papers.arxiv_2403_15666.isSkewFamilyIn_exampled7Repaired`, and `Papers.arxiv_2403_15666.isSkewFamilyIn_exampled11Repaired` (`GeneralDegrees.lean`).

---

### 2. Displayed Index Formulas for `C⁰` and `C¹` in Proposition 4.5 (`d = 4k + 3`, `k ≥ 3`)

- **Compiled source location (`arXiv:2403.15666v2`)**:
  - Section 4, Proposition 4.5 (`main.tex` lines 1208–1233), for $d = 2n + 1$ with $n = 2k + 1$ ($d = 4k + 3$) and $k \ge 3$.
- **Mathematical explanation**:
  In the displayed formulas of Proposition 4.5:
  1. The first stratum $\big\{L^0_{2k+1+i, 0}\big\}_{i=0}^{k+1}$ of $\mathrm{C}^0$ (`main.tex` line 1210) holds the second index fixed at $0$ instead of varying as $i$, so its $k + 2 \ge 5$ distinct lines all pass through $[1 : 1 : 0 : 0]$ (for example, $L^0_{2k+1, 0}$ and $L^0_{2k+2, 0}$ are distinct and intersect by Proposition 1.2(a)). In addition, the indices $(a,b)$ in $\mathrm{C}^0$ follow the $(b - a)$-convention from Item 1 above.
  2. The displayed formula for $\mathrm{C}^1$ (`main.tex` lines 1215–1223) repeats verbatim the six-stratum formula from Proposition 4.4 (`d = 4k + 1`), which contains $(k - 1) + 1 + k + k + 1 + k = 4k + 1 < 4k + 3$ lines rather than $d = 4k + 3$ lines.
- **Lean counterexamples (on genuine projective Fermat surfaces `F_{4k+3}` for all `k ≥ 3`)**:
  - `Papers.arxiv_2403_15666.not_isSkewFamily_oddOddNPrintedFamily` and `Papers.arxiv_2403_15666.exists_not_isSkewFamily_oddOddNPrintedFamily` (`GeneralDegrees.lean`): for every $k \ge 3$ and primitive $(4k + 3)$-th root of unity $\eta$, the printed union `oddOddNPrintedFamily k η` is not skew because $L^0_{2k+1, 0}$ and $L^0_{2k+2, 0}$ are distinct lines in `oddOddNPrintedC0 k η` with non-empty intersection.
  - `Papers.arxiv_2403_15666.ncard_oddOddNPrintedC1_eq` and `Papers.arxiv_2403_15666.ncard_oddOddNPrintedC1_lt` (`GeneralDegrees.lean`): `(oddOddNPrintedC1 k η).ncard = 4 * k + 1 < 4 * k + 3`.
- **Amended Lean statements**:
  - Keeping the printed third-family set $\mathrm{C}^2$ (`oddOddNC2 k η`, `main.tex` lines 1224–1230, with $v = -1$) unchanged and pairing it with the four-stratum families
    $$
    \mathrm{C}^0_{\mathrm{rep}} =
    \big\{L^0_{i,\,2k+1+i}\big\}_{i=0}^{k+1}
    \cup \big\{L^0_{3k+1+i,\,3k+3+i}\big\}_{i=0}^{k+1}
    \cup \big\{L^0_{2k-1+i,\,2+i}\big\}_{i=0}^{k+1}
    \cup \big\{L^0_{k+2+i,\,k+4+i}\big\}_{0 \le i \le k - 4},
    $$
    $$
    \mathrm{C}^1_{\mathrm{rep}} =
    \big\{L^1_{2k+4,\,i}\big\}_{i=0}^{k}
    \cup \big\{L^1_{2,\,k+1+i}\big\}_{i=0}^{k}
    \cup \big\{L^1_{2k+3,\,2k+2+i}\big\}_{i=0}^{k}
    \cup \big\{L^1_{2,\,3k+3+i}\big\}_{i=0}^{k-1}
    $$
    (`oddOddNRepairedC0 k η` and `oddOddNRepairedC1 k η`, where the fourth stratum of $\mathrm{C}^0_{\mathrm{rep}}$ is indexed by $i + 4 \le k$ so that it is empty at $k = 3$ and has $k - 3$ lines for $k \ge 4$) produces $3(4k + 3)$ pairwise disjoint lines on $\mathrm{F}_{4k+3}$ for every $k \ge 3$, proved in `Papers.arxiv_2403_15666.isSkewFamilyIn_oddOddNRepairedFamily`, `Papers.arxiv_2403_15666.ncard_oddOddNRepairedFamily`, and `Papers.arxiv_2403_15666.fermatMaxSkew_four_mul_add_three` (`GeneralDegrees.lean`).

## Source & Attribution

- **Title**: Maximal number of Skew lines on Fermat Surfaces
- **Authors**: Sally Andria, Jacqueline Rojas, and Wállace Mangueira
- **Copyright**: Copyright © 2024 Sally Andria, Jacqueline Rojas, and Wállace Mangueira (retained under the Creative Commons Attribution 4.0 International License)
- **Source**: [https://arxiv.org/abs/2403.15666v2](https://arxiv.org/abs/2403.15666v2) (`arXiv:2403.15666v2`, 2024-03-22)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is licensed without warranties of any kind, as set forth in Section 5 (Disclaimer of Warranties and Limitation of Liability) of the CC BY 4.0 legal code ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv-2403.15666.lean` and `Papers/arxiv-2403.15666/`, together with `README.md`, constitute an AI-generated formalization adapted from `arXiv:2403.15666v1` in which the mathematical definitions, lemmas, propositions, examples, corollaries, and theorems are translated and machine-checked in Lean 4 (including statement repairs documented in `## Formalization Notes`). No endorsement by, or affiliation with, the original authors or copyright holders is implied.

---

## Mathematical Scope

This directory provides a `sorry`-free formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the entire compiled text of `arXiv:2403.15666v2`. No external `megatheorem` axioms or unproven conjecture hypotheses are used.

For each integer degree $d \ge 3$, the complex projective Fermat surface
$$
\mathrm{F}_d = Z(x^d - y^d - z^d + w^d) \subseteq \mathbb{P}_{\mathbb{C}}^3
$$
is formalized directly as the projective zero locus `fermatSurface d : Set (ℙ ℂ (Fin 4 → ℂ))` of the smooth homogeneous polynomial `fermatSurfacePoly d : MvPolynomial (Fin 4) ℂ` (`isSmoothHypersurfaceForm_fermatSurfacePoly`). Projective lines are modeled genuinely as rank-$2$ linear projectivizations (`IsProjectiveLine`), the line locus $\Phi(\mathrm{F}_d)$ is `fermatLines d`, and the maximal skew-line invariant $\mathfrak{s}(\mathrm{F}_d)$ is `fermatMaxSkew d`.

The formalization establishes:
1. **Line classification (Proposition 1.1)**: For every $d \ge 3$, primitive $d$-th root of unity $\eta \in \mathbb{C}$, and $v \in \mathbb{C}$ with $v^d = -1$, $\Phi(\mathrm{F}_d)$ decomposes as the disjoint union $\mathcal{L}^0 \sqcup \mathcal{L}^1 \sqcup \mathcal{L}^2$ of three $d^2$-line families (`fermatLines_eq_union`), so $\#\Phi(\mathrm{F}_d) = 3d^2$ (`ncard_fermatLines`).
2. **Intersection criteria and modular index fibrations (Proposition 1.2, Proposition 2.2, Corollary 2.1, Corollary 2.3, Corollary 2.4, Corollary 2.6, Remarks 2.7, Example 2.8, Remarks 2.9)**: Pairwise incidence equivalences among all explicit lines $L^s_{k,i}$, row/column bijections and $d$-line skew fibers of $\psi_d(k,i) = r_d(k + 2i)$ and $\varphi_{d,\pm}$, single-family and paired-family skew cardinalities $\mathfrak{s}(\mathcal{L}^s) = d$ and $\mathfrak{s}(\mathcal{L}^s \cup \mathcal{L}^{s'}) = 2d$, general bounds $2d \le \mathfrak{s}(\mathrm{F}_d) \le 3d$, and an explicit $13$-line skew family on $\mathrm{F}_5$.
3. **Exceptional degrees $d = 3$ and $d = 5$ (Proposition 3.1, Lemma 3.3, Lemma 3.4, Lemma 3.5, Theorem 3.6)**: Exact values $\mathfrak{s}(\mathrm{F}_3) = 6$ (`fermatMaxSkew_three`) and $\mathfrak{s}(\mathrm{F}_5) = 13$ (`fermatMaxSkew_five`).
4. **General degrees $d \ge 4$, $d \ne 5$, and main classification (Proposition 4.1, Example 4.2, Example 4.3, Proposition 4.4, Proposition 4.5, Theorem 4.7)**: Explicit $3d$-line skew families on $\mathrm{F}_d$ for all even $d \ge 4$ and all odd $d \ge 7$ ($d = 7, 9, 11$, $d = 4k + 1$ for $k \ge 3$, and $d = 4k + 3$ for $k \ge 3$), proving the main theorem (`fermatMaxSkew_eq_three_mul`, `fermatMaxSkew_eq`):
   $$
   \mathfrak{s}(\mathrm{F}_d) =
   \begin{cases}
   6 & \text{if } d = 3,\\
   13 & \text{if } d = 5,\\
   3d & \text{if } d \ge 4 \text{ and } d \ne 5.
   \end{cases}
   $$

See `## Formalization Notes` for two statement discrepancies in `arXiv:2403.15666v2` (the sign orientation $a - b \equiv k \pmod d$ vs. $b - a \equiv k \pmod d$ in Proposition 1.2(a) for $s = 1$, and the displayed index formulas for $\mathrm{C}^0$ and $\mathrm{C}^1$ in Proposition 4.5), each accompanied by compiling Lean counterexamples and amended statements.

---

## Module Structure & Source Mapping

| Module | Source Sections & Items (`arXiv:2403.15666v2`) | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2403_15666/Defs.lean` | Section 1 eq. (1.0.1); Section 2 definitions & Proposition 2.2 carriers | `IsProjectiveLine`, `fermatSurfacePoly`, `isSmoothHypersurfaceForm_fermatSurfacePoly`, `fermatSurface`, `fermatLines`, `fermatLine0`, `fermatLine1`, `fermatLine2`, `fermatFamily`, `fermatColumn`, `IsSkewFamily`, `IsSkewFamilyIn`, `fermatMaxSkew`, `psiMap`, `phiPlusMap`, `phiMinusMap`, `phiRevMinusMap`, `diagFamily12`, `diagFamily0Plus`, `diagFamily0Minus`, `linePairs` |
| `Papers/arxiv_2403_15666/LineClassification.lean` | Section 1, Proposition 1.1 | `fermatFamily0_eq_setOf_inter_refLineXY`, `fermatFamily1_union_fermatFamily2_eq_setOf_disjoint_refLineXY`, `pairwiseDisjoint_fermatFamily`, `fermatLines_eq_union`, `finite_fermatLines`, `ncard_fermatLines` |
| `Papers/arxiv_2403_15666/LineIntersections.lean` | Section 1, Proposition 1.2; Section 2, Proposition 2.2 | `nonempty_inter_fermatLine0_fermatLine0_iff`, `nonempty_inter_fermatLine0_fermatLine1_iff`, `fermatLine0_inter_fermatLine1_eq_empty_of_sub_modEq_three`, `nonempty_inter_fermatLine0_fermatLine2_iff`, `nonempty_inter_fermatLine1_fermatLine1_iff`, `nonempty_inter_fermatLine2_fermatLine2_iff`, `nonempty_inter_fermatLine1_fermatLine2_iff`, `disjoint_fermatLine1_fermatLine2_of_even`, `bijective_psiMap_snd_of_odd`, `isSkewFamilyIn_diagFamily0Plus`, `isSkewFamilyIn_diagFamily0Minus`, `isSkewFamilyIn_diagFamily12` |
| `Papers/arxiv_2403_15666/SkewCharacterizations.lean` | Section 2, Corollary 2.1, Corollary 2.3, Corollary 2.4, Corollary 2.6, Remarks 2.7, Example 2.8, Remarks 2.9 | `fermatFamily2_eq_neg_one_of_odd`, `maxSkewCard_fermatFamily`, `fermatMaxSkew_le_three_mul`, `two_mul_le_fermatMaxSkew_and_le_three_mul`, `isSkewFamily_of_subset_fermatFamily0_iff_exists_perm`, `isSkewFamily_of_subset_fermatFamily_iff_exists_strictMono`, `isSkewFamily_union_fermatFamily0_fermatFamily1_iff`, `isSkewFamily_union_fermatFamily0_fermatFamily2_iff`, `isSkewFamily_union_fermatFamily1_fermatFamily2_neg_one_iff`, `isSkewFamilyIn_exampled5Repaired`, `thirteen_le_fermatMaxSkew_five` |
| `Papers/arxiv_2403_15666/DegreesThreeAndFive.lean` | Section 3: Proposition 3.1, Corollary 3.2, Lemma 3.3, Lemma 3.4, Lemma 3.5, Theorem 3.6 | `exists_inter_fermatFamily_eq_empty_of_ncard_eq_three`, `fermatMaxSkew_three`, `three_le_card_image_phiPlusMap_or_phiMinusMap_five`, `three_le_card_image_psiMap_of_card_image_fst_le_three_five`, `three_le_card_image_fst_of_isSkewFamilyIn_five`, `fermatMaxSkew_five` |
| `Papers/arxiv_2403_15666/GeneralDegrees.lean` | Section 4: Proposition 4.1, Example 4.2, Example 4.3, Proposition 4.4, Proposition 4.5, Corollary 4.6 | `fermatMaxSkew_eq_three_mul_of_even`, `isSkewFamilyIn_exampled7Repaired`, `fermatMaxSkew_seven`, `isSkewFamilyIn_exampled9`, `fermatMaxSkew_nine`, `isSkewFamilyIn_exampled11Repaired`, `fermatMaxSkew_eleven`, `isSkewFamilyIn_oddEvenNFamily`, `fermatMaxSkew_four_mul_add_one`, `isSkewFamilyIn_oddOddNRepairedFamily`, `fermatMaxSkew_four_mul_add_three`, `fermatMaxSkew_eq_three_mul_of_odd`, `fermatMaxSkew_eq_three_mul_of_four_le` |
| `Papers/arxiv_2403_15666/MainTheorem.lean` | Section 4, Theorem 4.7 | `fermatMaxSkew_eq_three_mul`, `fermatMaxSkew_eq`, `exists_isSkewFamilyIn_fermatLines_ncard_eq_fermatMaxSkew`, `fermatMaxSkew_classification_summary` |
| `Papers/arxiv-2403.15666.lean` | Umbrella re-exporting all modules | Public re-export of all declarations above |
