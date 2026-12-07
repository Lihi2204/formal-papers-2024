# Equable Parallelograms on the Eisenstein Lattice (`arXiv:2401.08827v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
Christian Aebi and Grant Cairns, *Equable Parallelograms on the Eisenstein Lattice*
(`arXiv:2401.08827v1`).

## Formalization Notes

The items below document statement, proof-parameterization, and numerical table discrepancies
identified while formalizing Christian Aebi and Grant Cairns, *Equable Parallelograms on the
Eisenstein Lattice* (`arXiv:2401.08827v1`, `main.tex`). Each item
includes a compiling Lean counterexample and a sharp amended theorem in namespace
`Papers.arxiv_2401_08827`.

---

### 1. Swapped Signs of $\sigma(a,b)$ in Closed-Form Expressions for $\psi_1, \psi_2$ (Section 5, lines 584–585)

- **Source location**: `main.tex` (`arXiv:2401.08827v1`), Section 5, lines 584–585.
- **Note**: After defining $\psi_i(a,b) := \pi \circ \phi_i(s,t,r)$ in Equation (18)
  (line 553), the manuscript states $\psi_1(a,b) = (\min(a',b), \max(a',b))$ and
  $\psi_2(a,b) = (\min(a'',b), \max(a'',b))$ with
  $$a' = \frac{3ab^2 + \sigma(a,b)\,b\sqrt{9a^2b^2 - 12(a+b)^2}}{2} - a - 2b, \qquad
    a'' = \frac{3ab^2 - \sigma(a,b)\,b\sqrt{9a^2b^2 - 12(a+b)^2}}{2} - a - 2b.$$
  From Equations (14) and (15) (`main.tex` lines 425 and 428),
  $3ab + \sigma(a,b)\sqrt{\Delta} = 12s^2$ (which gives $a'' = 6bs^2 - a - 2b$ for $\phi_2$, hence
  $\psi_2$) while $3ab - \sigma(a,b)\sqrt{\Delta} = 36t^2$ (which gives $a' = 18bt^2 - a - 2b$ for
  $\phi_1$, hence $\psi_1$). Thus the signs in front of $\sigma(a,b)$ in lines 584–585 are swapped.
- **Lean counterexample**: `Papers.arxiv_2401_08827.erratum1_psi_formula_discrepancy`
  (`Papers/arxiv_2401_08827/Tree.lean`) evaluates at $(a, b) = (4, 14) \in \mathcal{T}$
  (corresponding to $(s, t, r) = (1, 3, 7)$ with $\sigma(4, 14) = -1$ and $\sqrt{\Delta} = 156$),
  proving $\psi_1(4, 14) = (14, 2236)$ and $\psi_2(4, 14) = (14, 52)$, whereas the literal formulas
  evaluate to $(14, 52) \ne \psi_1(4, 14)$ and $(14, 2236) \ne \psi_2(4, 14)$.
- **Formalized statement**: `Papers.arxiv_2401_08827.psi₁_eq_min_max` and
  `Papers.arxiv_2401_08827.psi₂_eq_min_max` (`Papers/arxiv_2401_08827/Tree.lean`) prove the exact
  closed-form formulas with $-\sigma(a,b)$ in $a'$ and $+\sigma(a,b)$ in $a''$.

---

### 2. Lattice Parameterization in Proof of Theorem 6 (Section 8, line 1128)

- **Source location**: `main.tex` (`arXiv:2401.08827v1`), Section 8, proof of Theorem 6, line 1128.
- **Note**: To study an ELEP with a vertical diagonal lying on the positive $y$-axis
  starting at $O = 0$, the proof sets $A = x + y\omega$, $B = z\omega$, $C = -x + (z-y)\omega$,
  $O = 0$ with $x, z \in \mathbb{N}$ and $y \in \mathbb{Z}$. However, since
  $\omega = -\frac{1}{2} + \frac{\sqrt{3}}{2}i$, the point $B = z\omega$ has real part $-z/2 \ne 0$
  for every $z \in \mathbb{N}$ ($z \ge 1$), so $OB$ is not vertical (purely imaginary elements of
  $\mathbb{Z}[\omega]$ have the form $m(1 + 2\omega) = m\sqrt{3}i$).
- **Lean counterexample**: `Papers.arxiv_2401_08827.paperParamDiagVec_re_ne_zero`
  (`Papers/arxiv_2401_08827/VerticalDiagonal.lean`) proves
  `(planeToComplexL2.symm (EisensteinInt.toComplex ⟨0, z⟩)) 0 ≠ 0` for all $z > 0$, and
  `Papers.arxiv_2401_08827.verticalDiagRhombus` (`isParallelogram_verticalDiagRhombus`,
  `hasVerticalDiag_verticalDiagRhombus`) exhibits a genuine non-equable Eisenstein lattice
  parallelogram $(0, 4 + 2\omega, 2 + 4\omega, -2 + 2\omega)$ having vertical diagonal
  $2 + 4\omega = 2\sqrt{3}i$.
- **Formalized statement**: `Papers.arxiv_2401_08827.not_hasVerticalDiag_of_isELEP` and
  `Papers.arxiv_2401_08827.not_exists_isELEP_hasVerticalDiag`
  (`Papers/arxiv_2401_08827/VerticalDiagonal.lean`) prove Theorem 6 directly from
  Remark 3, Theorem 4, and Corollary 1 for
  every ELEP without assuming $B = z\omega$.

---

### 3. Numerical Entries for $b$ and $x$ in Table 2, Row $n = 9$ (Section 9, line 1191)

- **Source location**: `main.tex` (`arXiv:2401.08827v1`), Section 9, Example 2, Table 2, line 1191.
- **Note**: For $n = 9$, Table 2 records $(u_9, m_9) = (83739041, 102558961)$
  and $(s_9, t_9) = (4801, 8721)$, but lists $b = 2486793150$ and $x = 2030458102$. From the
  defining relations $b_n = 1 + 3u_n$ and $x_n = 3 + 3u_n$ (`main.tex` lines 1158 and 1162), the
  exact values are $b_9 = 251217124$ and $x_9 = 251217126$ (note also $2486793150 \equiv 0 \pmod{3}$
  whereas $b_n \equiv 1 \pmod{3}$).
- **Lean counterexample**: `Papers.arxiv_2401_08827.erratum3_table_vs_row9`
  (`Papers/arxiv_2401_08827/VerticalSides.lean`) proves `(uVert2 8, mVert2 8) = (83739041, 102558961)`,
  `(1 + 3 * uVert2 8).natAbs = 251217124 ≠ 2486793150`, and
  `3 + 3 * uVert2 8 = 251217126 ≠ 2030458102`.
- **Formalized statement**: `Papers.arxiv_2401_08827.table_vs_rows_1_to_8` and
  `Papers.arxiv_2401_08827.erratum3_table_vs_row9` (`Papers/arxiv_2401_08827/VerticalSides.lean`)
  establish the exact entries for all rows $n = 1, \dots, 9$.

---

### 4. Numerical Entry for $x$ in Table 4, Row $n = 1$ (Section 9, line 1473)

- **Source location**: `main.tex` (`arXiv:2401.08827v1`), Section 9, Example 3, Table 4, line 1473.
- **Note**: For $n = 1$, Table 4 records $(w_1, y_1) = (5, 59)$ and $b_1 = 62$,
  but lists $x = 18$. From the defining formula $x_n = 6w_n + 3$ (`main.tex` line 1424), $w_1 = 5$
  gives $x_1 = 6 \cdot 5 + 3 = 33$ (whereas $18$ is even and violates $x_1^2 + 3y_1^2 = 3b_1^2$, as
  $18^2 + 3 \cdot 59^2 = 10767 \ne 11532 = 3 \cdot 62^2$).
- **Lean counterexample**: `Papers.arxiv_2401_08827.erratum4_table_vs2_row1`
  (`Papers/arxiv_2401_08827/VerticalSides.lean`) proves `(wVert4B 0, yVert4B 0) = (5, 59)`,
  `(12 * wVert4B 0 + 2).natAbs = 62`, `6 * wVert4B 0 + 3 = 33 ≠ 18`, and
  `(vertSide4BELEP 0 3) 0 = -33 ≠ -18`.
- **Formalized statement**: `Papers.arxiv_2401_08827.table_vs2_rows_2_to_6` and
  `Papers.arxiv_2401_08827.erratum4_table_vs2_row1` (`Papers/arxiv_2401_08827/VerticalSides.lean`)
  establish the exact entries for all rows $n = 1, \dots, 6$.

---

### 5. Omission of the Root ELEP in the $4\sqrt{3}$ Case of Theorem 7 (Section 9, lines 1494–1497)

- **Source location**: `main.tex` (`arXiv:2401.08827v1`), Section 9, Theorem 7, lines 1494–1497.
- **Note**: Theorem 7 states that up to Euclidean transformations, the only
  ELEPs having a side of length $2\sqrt{3}$ or $4\sqrt{3}$ are those of Example 2
  and Example 3, respectively. However, the root ELEP (`rootELEP`, Figure 1,
  with side lengths $2\sqrt{3}$ and $4\sqrt{3}$, i.e., $(a, b) = (2, 4)$) has a
  side of length $4\sqrt{3}$ and belongs to Example 2 ($n = 1$, where the $2\sqrt{3}$
  side is vertical and the $4\sqrt{3}$ side is slanted), rather than either sequence of
  Example 3 (whose side lengths are $(4\sqrt{3}, (12w_n + 2)\sqrt{3})$ with
  $12w_n + 2 \ge 14$).
- **Lean counterexample**: `Papers.arxiv_2401_08827.erratum5_rootELEP_has_side_four_not_in_verts4`
  (`Papers/arxiv_2401_08827/VerticalSides.lean`) proves `IsELEP rootELEP ∧ HasSideLengths rootELEP 4 2`
  while showing `¬ IsCongruent rootELEP (vertSide4AELEP k)` and
  `¬ IsCongruent rootELEP (vertSide4BELEP k)` for every `k : ℕ`.
- **Formalized statement**:
  `Papers.arxiv_2401_08827.exists_isCongruent_vertSide4ELEP_or_rootELEP_of_hasSideLengths_four`
  (`Papers/arxiv_2401_08827/VerticalSides.lean`) proves that every ELEP with a side of length
  $4\sqrt{3}$ is planar congruent either to `rootELEP` or to a member of one of the two
  Example 3 sequences (`vertSide4AELEP k` or `vertSide4BELEP k`), while
  `Papers.arxiv_2401_08827.hasVerticalSide_isELEP_classification` proves the vertical-side
  classification in full.

## Source & Attribution

- **Title**: *Equable Parallelograms on the Eisenstein Lattice*
- **Author(s)**: Christian Aebi, Grant Cairns
- **Copyright**: Copyright © 2024 Christian Aebi, Grant Cairns (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.08827 (`arXiv:2401.08827v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Every formalizable compiled definition, lemma, proposition, theorem, corollary,
  remark, example, numerical table, and diagram across Sections 1–9 of `arXiv:2401.08827v1`
  (`main.tex`) is formalized in `Papers/arxiv_2401_08827/` inside
  namespace `Papers.arxiv_2401_08827`, built atop reusable arithmetic and planar polygon
  foundations in `PaperLib`.
- **Formalization notes**: Five statement, proof-parameterization, and numerical table discrepancies in
  `arXiv:2401.08827v1` are documented with compiling Lean counterexamples and sharp repaired
  theorems in `## Formalization Notes`.

## Shared Mathematical Foundations (`PaperLib`)

- [`PaperLib/NumberTheory/Eisenstein/Basic.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/Cyclotomic/Eisenstein/Basic.lean):
  Complex embedding $\mathbb{Z}[\omega] \hookrightarrow \mathbb{C}$, norm-Euclidean division,
  unique factorization, unit group $\{\pm 1, \pm \omega, \pm(1+\omega)\}$, $\frac{\sqrt{3}}{4}\mathbb{Z}$
  signed polygonal area quantization, inert/ramified/split prime classification, and constructive
  norm-peeling factorization.
- [`PaperLib/NumberTheory/Eisenstein/Realizability.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/Cyclotomic/Eisenstein/Realizability.lean):
  $\mathbb{N}\sqrt{3}$ side-length rigidity for equable Eisenstein lattice polygons (via
  Besicovitch's theorem) and the Aebi–Cairns triangle realizability criterion (Theorem 3).
- [`PaperLib/NumberTheory/Rosenberger/Basic.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/Diophantine/Rosenberger/Basic.lean):
  Rosenberger's classification of solvable generalized Markov equations $ax^2 + by^2 + cz^2 = dxyz$
  and the Abdelalim–Dyani parameterization of $x^2 + 3y^2 = z^2$ (Lemma 3).
- [`PaperLib/NumberTheory/Rosenberger/R2Tree.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/Diophantine/Rosenberger/R2Tree.lean):
  The $R_2$ surface $s^2 + 3t^2 + 2u^2 = 6stu$, Vieta involutions $\phi_1, \phi_2, \phi_3$, height
  descent, and the $R_2$ solution tree.

## Paper Modules (`Papers/arxiv_2401_08827/`)

| Source Section / Item | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Planar parallelograms & equability | [`Parallelogram.lean`](Papers/arxiv_2401_08827/Parallelogram.lean) | `IsParallelogram`, `IsEquable`, `isParallelogram_of_vectors`, `IsParallelogram.isEquable_iff_areaForm` |
| Sec. 1 Def. 1 & Sec. 6 Def. 2 (invariants) | [`Invariants.lean`](Papers/arxiv_2401_08827/Invariants.lean) | `IsELEP`, `HasSideLengths`, `IsDihedralRelabel`, `IsCongruent`, `shortDiagLength`, `longDiagLength`, `sideHeight`, `diagAltitude`, `shortHeight`, `longHeight`, `shortAltitude`, `longAltitude` |
| Sec. 1 (Thm. 2, Fig. 1), Secs. 5, 7–9 | [`Defs.lean`](Papers/arxiv_2401_08827/Defs.lean) | `mathcalS`, `mathcalT`, `mathcalTParam`, `rootELEP`, `isELEP_rootELEP`, `hasSideLengths_rootELEP`, `HasHorizontalDiag`, `HasVerticalDiag`, `HasVerticalSide` |
| Sec. 1 Corollaries & Sec. 2 (Lemmas 1–2, Eq. (2), Thm. 3, Thm. 1, Cor. 1) | [`Existence.lean`](Papers/arxiv_2401_08827/Existence.lean) | `exists_nat_edgeLength_eq_mul_sqrt_three_of_isEquable`, `three_dvd_add_and_diag_sq_of_isELEP`, `padicValNat_three_diag_sq_mod_two_ne`, `exists_isELEP_hasSideLengths_iff`, `mem_mathcalT_iff_exists_isELEP`, `no_eisenstein_rhombus`, `irrational_sin_angle_of_isELEP`, `not_inner_eq_zero_of_isELEP`, `not_angle_pi_div_six_of_isELEP`, `not_hasHorizontalSide_of_isELEP`, `isCongruent_of_isELEP_of_hasSideLengths` |
| Sec. 3 (Thm. 2, Lemma 3, Rem. 2) & Sec. 4 (Eqs. (13)–(15), Lemma 4, Rem. 3) | [`Classification.lean`](Papers/arxiv_2401_08827/Classification.lean) | `mathcalT_eq_mathcalTParam`, `existsUnique_st_of_mem_mathcalT`, `not_three_dvd_s_of_mem_mathcalT`, `a_eq_of_st`, `b_eq_of_st`, `sigma`, `twelve_mul_s_sq_eq`, `thirtySix_mul_t_sq_eq`, `lemma_sigma`, `exists_int_coords_edgeVec_of_isELEP` |
| Sec. 5 (Lemma 5, Eqs. (17)–(21), Figs. 2–3, Note 1) | [`Tree.lean`](Papers/arxiv_2401_08827/Tree.lean) | `phi₁`, `phi₂`, `phi₃`, `lemma_fix`, `pi`, `pi_surjective`, `exists_fiber_of_mem_mathcalT`, `elepTree`, `elepTree_isTree`, `elepTree_degree_root`, `elepTree_degree_of_ne_root`, `varphi₁`, `varphi₂`, `psi₁`, `psi₂`, `varphi₁_eq_min_max`, `varphi₂_eq_min_max`, `psi₁_eq_min_max`, `psi₂_eq_min_max`, `erratum1_psi_formula_discrepancy`, `Sigma`, `phi₁Mat`, `phi₂Mat`, `figure_tree_branches` |
| Sec. 6 (Lemma 6, Rem. 4, Thm. 4, Rem. 5, Eq. (22)) | [`HeightsAltitudes.lean`](Papers/arxiv_2401_08827/HeightsAltitudes.lean) | `longHeight_eq_of_isELEP`, `shortHeight_eq_of_isELEP`, `longAltitude_eq_of_isELEP`, `shortAltitude_eq_of_isELEP`, `int_shortHeight_imp_rootELEP`, `int_longHeight_imp_dvd`, `longDiagLength_sq_eq_of_st`, `shortDiagLength_sq_eq_of_st`, `isInt_diag_of_six_t_sq`, `not_isInt_diag_of_two_s_sq`, `altitudes_bounds_of_isELEP` |
| Sec. 7 (Ex. 1, Lemma 7, Table 1, Thm. 5, Cor. 2, Rem. 6) | [`HorizontalDiagonal.lean`](Papers/arxiv_2401_08827/HorizontalDiagonal.lean) | `uHor`, `qHor`, `lemma_xrec_a`, `lemma_xrec_b`, `exists_uHor_qHor_of_pell`, `horDiagELEP`, `isELEP_horDiagELEP`, `hasHorizontalDiag_horDiagELEP`, `table_hd_rows`, `exists_isCongruent_horDiagELEP_of_hasHorizontalDiag`, `not_exists_isELEP_horizontal_longDiag`, `rootELEP_attains_altitude_bounds` |
| Sec. 8 (Thm. 6, Note 2) | [`VerticalDiagonal.lean`](Papers/arxiv_2401_08827/VerticalDiagonal.lean) | `not_hasVerticalDiag_of_isELEP`, `not_exists_isELEP_hasVerticalDiag`, `paperParamDiagVec_re_ne_zero`, `verticalDiagRhombus` |
| Sec. 9 (Ex. 2, Table 2, Ex. 3, Tables 3–4, Thm. 7, Formalization notes 3–5) | [`VerticalSides.lean`](Papers/arxiv_2401_08827/VerticalSides.lean) | `uVert2`, `mVert2`, `exists_uVert2_mVert2_of_eq`, `vertSide2ELEP`, `table_vs_rows_1_to_8`, `erratum3_table_vs_row9`, `wVert4A`, `yVert4A`, `wVert4B`, `yVert4B`, `exists_vert4Seq_of_notPell`, `vertSide4AELEP`, `vertSide4BELEP`, `table_vs1_rows_1_to_6`, `table_vs2_rows_2_to_6`, `erratum4_table_vs2_row1`, `exists_isCongruent_vertSide2ELEP_of_hasSideLengths_two`, `exists_isCongruent_vertSide4ELEP_or_rootELEP_of_hasSideLengths_four`, `erratum5_rootELEP_has_side_four_not_in_verts4`, `hasVerticalSide_isELEP_classification` |
