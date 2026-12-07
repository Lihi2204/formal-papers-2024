# Anti-Rota-Baxter Operators on Witt and Virasoro Algebras (`arXiv:2411.14731v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Majidkhan Azizov, *"Anti-Rota-Baxter operators on Witt and Virasoro algebras"* (`arXiv:2411.14731v1`, 2024), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record statement discrepancies identified while formalizing the compiled LaTeX source `main.tex` of Majidkhan Azizov, *"Anti-Rota-Baxter operators on Witt and Virasoro algebras"* (`arXiv:2411.14731v1`, submitted 2024-11-22). Every item below refers to compiled source statements in `arXiv:2411.14731v1` and is accompanied by compiling Lean 4 counterexample or witness declarations in `namespace Papers.arxiv_2411_14731` under standard Lean axioms.

---

### 1. Witt Algebra: Proposition 2.14 and Theorem 2.15

- **Source location**: `main.tex`, lines 458–485 (Proposition 2.14) and lines 489–521 (Theorem 2.15), in `arXiv:2411.14731v1`.
- **Note**:
  1. **Empty periodic branch (Proposition 2.14 & Theorem 2.15 (III))**: Proposition 2.14 assumes $k \neq 0$, $f(0) \neq 0$, $-\frac{k}{2} \notin \mathcal{J}$, and $\{0\} \subsetneq \mathcal{J}$ for a solution $f : \mathbb{Z} \to \mathbb{C}$ of the degree-$k$ anti-Rota-Baxter functional equation Eq. (2.3), and concludes $\mathcal{J} = l\mathbb{Z}$ with $f(m) = \frac{k - 2m}{m + k}\delta_{m,l\mathbb{Z}} f(0)$ (`l ≠ 0`, `l ∤ k`). Unlike ordinary Rota-Baxter operators on the Witt algebra (Gao–Liu–Bai–Jing, *J. Geom. Phys.* **108** (2016), 1–20, Theorem 2.14), the anti-Rota-Baxter functional equation has no periodic solutions with $l \neq 0$: substituting $m = l$ and $n = 2l$ into Eq. (2.3) and using $l, 2l, 3l \in \mathcal{J}$ yields
     $$72\,l^4 f(0)^2 = 0,$$
     contradicting $l \neq 0$ and $f(0) \neq 0$. Correspondingly, both the formula written in Theorem 2.15 (III),
     $$R_k^{l,\gamma}(L_m) = \frac{k - 2m}{m + 2k}\gamma\,\delta_{m+k,l\mathbb{Z}} L_{m+k},$$
     and its shifted-index variant with denominator $m + k$ fail the anti-Rota-Baxter identity `[R(L_1), R(L_3)] = -R([R(L_1), L_3] + [L_1, R(L_3)])` at $k = 1, l = 2, \gamma = 1$.
  2. **Omitted $\mathcal{J} = \{0\}$ family**: In the case $k \neq 0$, $f(0) \neq 0$, and $-\frac{k}{2} \notin \mathcal{J}$, the remaining possibility $\mathcal{J} = \{0\}$ gives the one-parameter family $f(m) = \gamma\,\delta_{m,0}$, i.e.,
     $$R_k^{0,\gamma}(L_m) = \gamma\,\delta_{m+k,0} L_0 \qquad (\gamma \in \mathbb{C}^\ast),$$
     which satisfies the anti-Rota-Baxter identity for every $k \in \mathbb{Z} \setminus \{0\}$ (`[R(L_m), R(L_n)] = 0` since the image is $\mathbb{C} L_0$, and $[R(L_m), L_n] + [L_m, R(L_n)] \in \mathrm{span}\{L_{n}, L_{m}\}$ maps to $0$ unless $n = -k$ or $m = -k$, where the two brackets cancel).
- **Lean declarations (`Witt.lean`)**:
  - `witt_prop4`: proves Proposition 4 verbatim under its stated hypotheses.
  - `witt_prop4_hypotheses_false`: proves that the hypotheses of Proposition 4 are mutually inconsistent.
  - `witt_thm2_14_III_counterexample` and `witt_thm2_14_III_alt_counterexample`: prove `¬ IsAntiRotaBaxterOp (wittOpTypeIIIStated 1 2 1)` and `¬ IsAntiRotaBaxterOp (wittOpTypeIIIAlt 1 2 1)`.
  - `wittOpTypeZero`, `wittAntiRBFunctionalEq_classification`, and `isHomogeneousWittOp_and_antiRB_iff`: formalize the repaired classification consisting of `wittOpTypeI`, `wittOpTypeZero`, and (for even $k \neq 0$) `wittOpTypeII`.

---

### 2. Virasoro Algebra: Sign in Family (IV) and Omitted $\mathcal{J} = \{0\}$ Family in Theorem 2.18

- **Source location**: `main.tex`, lines 755–798 (Theorem 2.18), in `arXiv:2411.14731v1`.
- **Note**:
  1. **Sign in family (IV)**: Theorem 2.18 (IV) writes
     $$R_k^\mu(L_m) = \frac{k^2 - 1}{24}\mu\,\delta_{m,0} L_{m+k}, \qquad R_k^\mu(C) = \mu L_k \qquad (\mu \in \mathbb{C}^\ast).$$
     Evaluating the anti-Rota-Baxter identity on $(x, y) = (L_{-2}, C)$ for $k = 2, \mu = 1$ gives $[R(L_{-2}), R(C)] = [0, L_2] = 0$, whereas
     $$-R([R(L_{-2}), C] + [L_{-2}, R(C)]) = -R([L_{-2}, L_2]) = -R\!\left(-4 L_0 - \tfrac{1}{2} C\right) = \left(4 \cdot \tfrac{1}{8} + \tfrac{1}{2}\right) L_2 = L_2 \neq 0.$$
     With the opposite sign $R_k^\mu(L_m) = -\frac{k^2 - 1}{24}\mu\,\delta_{m,0} L_{m+k}$, the two terms $-4 \cdot (-\frac{1}{8}) L_2$ and $-\frac{1}{2} L_2$ cancel for all $k \neq 0$.
  2. **Omitted $\mathcal{J} = \{0\}$ family**: When $\mu = 0$ and $k \neq 0$, lifting the $\mathcal{J} = \{0\}$ Witt family $f(m) = \gamma\,\delta_{m,0}$ ($\gamma \neq 0$) with an arbitrary central term $\theta \in \mathbb{C}$ yields
     $$R_k^{0,\gamma,\theta}(L_m) = \delta_{m+k,0}(\gamma L_0 + \theta C), \qquad R_k^{0,\gamma,\theta}(C) = 0,$$
     which is a homogeneous degree-$k$ anti-Rota-Baxter operator on $V$ not covered by families (I)–(IV) when $\gamma \neq 0$ (for odd $k$, and when $\beta = 0$ is excluded in (III) for even $k$).
- **Lean declarations (`Virasoro.lean`)**:
  - `virOpTypeIVStated` and `virasoro_thm3_6_IV_counterexample`: prove `¬ IsAntiRotaBaxterOp (virOpTypeIVStated 2 1)`.
  - `virOpTypeZero` and `virasoro_thm3_6_omitted_zero_family`: prove that `virOpTypeZero 1 1 0` is a homogeneous degree-$1$ anti-Rota-Baxter operator distinct from every operator in families (I), (II), and (IV).
  - `virOpTypeIV`, `virasoro_thm3_6_repaired`, and `isHomogeneousVirasoroOp_and_antiRB_iff`: formalize the repaired nonzero-degree and all-degree classifications on `virasoroSubalgebra`.

---

### 3. $\mathfrak{sl}_2(\mathbb{C})$: Strong Anti-Rota-Baxter Condition Across All Ten Matrix Families

- **Source location**: `main.tex`, lines 1006–1027 (second part of the Section 3 classification theorem), in `arXiv:2411.14731v1`.
- **Note**: After listing the ten matrix families $M_1, \dots, M_{10}$ of anti-Rota-Baxter operators on $\mathfrak{sl}_2(\mathbb{C})$, lines 1006–1027 list four families ($M_1, M_2, M_5, M_6$) as strong anti-Rota-Baxter operators (`[[R(x), R(y)], z] + [[R(y), R(z)], x] + [[R(z), R(x)], y] = 0`). Direct verification on $\mathfrak{sl}_2(\mathbb{C})$ shows that **every** anti-Rota-Baxter operator on $\mathfrak{sl}_2(\mathbb{C})$ — and hence every operator in all ten families $M_1, \dots, M_{10}$ — satisfies `IsStrongAntiRotaBaxterOp`.
- **Lean declarations (`Sl2.lean`)**:
  - `isStrongAntiRotaBaxterOp_of_isAntiRotaBaxterOp_sl2`, `isStrongAntiRotaBaxterOp_iff_isAntiRotaBaxterOp_sl2`, and `sl2_all_ten_families_strong`: prove that `IsStrongAntiRotaBaxterOp R ↔ IsAntiRotaBaxterOp R` for every linear endomorphism $R$ of `SpecialLinear.sl (Fin 2) ℂ`.
  - `IsClaimedStrongSl2Mat` and `sl2_strong_counterexamples`: exhibit concrete operators in each of the six remaining families $M_3, M_4, M_7, M_8, M_9, M_{10}$ that satisfy `IsStrongAntiRotaBaxterOp` while lying outside $\{M_1, M_2, M_5, M_6\}$.

---

### 4. $\mathfrak{sl}_2(\mathbb{C})$: Determinant Polynomial for Family $M_9$ in First Remark of Section 3

- **Source location**: `main.tex`, lines 1255–1275 (first remark of Section 3), in `arXiv:2411.14731v1`.
- **Note**: For the ninth matrix family
  $$M_9(g, b, c, d, h) = \begin{pmatrix} g & b & c \\ d & g & h \\ -2h & -2c & \frac{bd - g^2 - 4ch}{2g} \end{pmatrix} \qquad (g \neq 0),$$
  line 1273 writes the invertibility condition as
  $$b^2 d^2 + 8 c^2 d g - 2 b d g^2 + g^4 - 4 b c d h - 12 c g^2 h + 8 b g h^2 \neq 0.$$
  Expanding $-2g \det(M_9(g, b, c, d, h))$ gives the polynomial
  $$b^2 d^2 + 4 c^2 d g - 2 b d g^2 + g^4 - 4 b c d h - 4 c g^2 h + 4 b g h^2.$$
  At $(g, b, c, d, h) = (1, 0, 1, 0, \tfrac{1}{12})$, the written polynomial vanishes ($1 - 12 \cdot \tfrac{1}{12} = 0$) whereas $\det M_9 = -\frac{1}{3} \neq 0$; conversely, at $(g, b, c, d, h) = (1, 0, 1, 0, \tfrac{1}{4})$, the written polynomial equals $-2 \neq 0$ whereas $\det M_9 = 0$.
- **Lean declarations (`Sl2.lean`)**:
  - `sl2Mat9DetPoly`, `sl2Mat9_mul_det`, `sl2Mat9_det`, and `sl2_rem3_2_repaired`: prove the exact determinant identity and complete invertibility characterization across all anti-Rota-Baxter operators on $\mathfrak{sl}_2(\mathbb{C})$.
  - `sl2Mat9PaperPoly` and `sl2_rem3_2_counterexamples`: verify both separating witnesses `(1, 0, 1, 0, 1/12)` and `(1, 0, 1, 0, 1/4)`.

---

### 5. $\mathfrak{sl}_2(\mathbb{C})$: Domain Guard $a' \neq 0$ for the Inverse Matrix in Second Remark of Section 3

- **Source location**: `main.tex`, lines 1277–1297 (second remark of Section 3), in `arXiv:2411.14731v1`.
- **Note**: For an invertible anti-derivation $A = A(a_{11}, a_{12}, a_{13}, a_{21}, a_{23})$ on $\mathfrak{sl}_2(\mathbb{C})$, lines 1287–1295 write $A^{-1}$ in the $M_9$ parameterization with $(3, 3)$ entry $\frac{b' d' - a'^2 - 4 c' h'}{2 a' \det(A)}$, where $a' = -2(a_{11}^2 - a_{13} a_{23})$. That expression requires $a' \neq 0$; when $\det(A) \neq 0$ and $a' = 0$ — for example at $(a_{11}, a_{12}, a_{13}, a_{21}, a_{23}) = (0, 1, 0, 0, 1)$, where $\det(A) = -2 \neq 0$ and $a' = 0$ — the adjugate $(3, 3)$ entry is $a_{11}^2 - a_{12} a_{21} = 0$, and $A^{-1}$ belongs to family $M_7$ rather than $M_9$.
- **Lean declarations (`Sl2.lean`)**:
  - `sl2AntiDerivAdjugate` and `rowMatrixOfEnd_symm_antiDeriv`: prove the unconditional inverse formula `rowMatrixOfEnd φ.symm.toLinearMap = (det A)⁻¹ • sl2AntiDerivAdjugate ...` for every invertible anti-derivation `φ`.
  - `sl2AntiDerivInv_eq_sl2Mat9`: proves agreement with the $M_9$ formula whenever `det A ≠ 0` and `a' ≠ 0`.
  - `sl2_rem3_3_zero_aPrime_witness`: verifies the invertible anti-derivation at `(0, 1, 0, 0, 1)` with `det A = -2`, `a' = 0`, and inverse matrix equal to `sl2Mat7 0 (-1/2) 1 0`.

## Source & Attribution

- **Title**: *Anti-Rota-Baxter operators on Witt and Virasoro algebras*
- **Author(s)**: Majidkhan Azizov
- **Copyright**: Copyright © 2024 Majidkhan Azizov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.14731 (`arXiv:2411.14731v1`); arXiv math.RA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint (`arXiv:2411.14731v1`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Canonical Carriers

All definitions, intermediate lemmas, propositions, theorems, corollaries, and remarks in the compiled LaTeX source (`main.tex`, `arXiv:2411.14731v1`) are formalized inside `namespace Papers.arxiv_2411_14731` under standard Lean axioms, with zero additional axioms or external assumptions.

The formalization is stated directly on shared upstream Lie-algebraic carriers:

- **Anti-Rota-Baxter and strong anti-Rota-Baxter operators** (`Defs.lean`): `IsAntiRotaBaxterOp` and `IsStrongAntiRotaBaxterOp` on an arbitrary Lie algebra `L` over a commutative ring `F`:
  $$[R(x), R(y)] = -R([R(x), y] + [x, R(y)]), \qquad [[R(x), R(y)], z] + [[R(y), R(z)], x] + [[R(z), R(x)], y] = 0.$$
- **Algebraic Witt Lie algebra** (`Defs.lean`, `Witt.lean`): `wittSubalgebra : LieSubalgebra ℂ (FormalWitt ℂ)` inside `FormalWitt ℂ` (`PaperLib.RingTheory.LaurentSeries.Virasoro`), spanned by the canonical generators `wittGen n` corresponding to `FormalWitt.gen ℂ n` ($n \in \mathbb{Z}$) with $[L_m, L_n] = (m - n) L_{m+n}$, basis `wittBasis`, $\mathbb{Z}$-grading `wittGrade`, and homogeneous degree-$k$ operators `IsHomogeneousWittOp` / `wittHomogOp`.
- **Algebraic Virasoro Lie algebra** (`Defs.lean`, `Virasoro.lean`): `virasoroSubalgebra : LieSubalgebra ℂ (VirasoroLieAlgebra ℂ)` inside the Gelfand–Fuks central extension `VirasoroLieAlgebra ℂ` (`PaperLib.RingTheory.LaurentSeries.Virasoro`, `TauCeti.Algebra.Lie.Extension.Basic`), with mode generators `virGen m` ($m \in \mathbb{Z}$), central element `virCenter` ($-2 \cdot \mathrm{centralElement}$) satisfying
  $$[L_m, L_n] = (m - n) L_{m+n} + \frac{m^3 - m}{12}\delta_{m+n,0} C, \qquad [L_m, C] = 0,$$
  basis `virBasis`, $\mathbb{Z}$-grading `virGrade`, and homogeneous degree-$k$ operators `IsHomogeneousVirasoroOp` / `virHomogOp`.
- **Special linear Lie algebra $\mathfrak{sl}_2(\mathbb{C})$** (`Defs.lean`, `Sl2.lean`): `LieAlgebra.SpecialLinear.sl (Fin 2) ℂ` (`Mathlib.Algebra.Lie.Classical`, `TauCeti.Algebra.Lie.Sl2.Basic`) with basis `sl2Basis` ($\{e_1, e_2, e_3\}$ satisfying $[e_1, e_2] = e_3$, $[e_1, e_3] = 2e_1$, $[e_2, e_3] = -2e_2$), row-matrix correspondence `rowMatrixOfEnd` / `endOfRowMatrix`, and anti-derivations `LieAlgebra.IsDeltaDerivation (-1 : ℂ)` (`PaperLib.Algebra.Lie.DeltaDerivation.Basic`).

## Module Structure & Main Results

- `Papers/arxiv-2411.14731.lean`: top-level umbrella module re-exporting all four submodules.
- `Papers/arxiv-2411.14731/Defs.lean`: operator definitions, algebraic Witt and Virasoro Lie subalgebras inside `FormalWitt ℂ` and `VirasoroLieAlgebra ℂ`, $\mathbb{Z}$-gradings, homogeneous operator representations, and the $\mathfrak{sl}_2(\mathbb{C})$ basis/matrix interface.
- `Papers/arxiv-2411.14731/Witt.lean` (Section 2.1):
  - Equivalence between `IsAntiRotaBaxterOp (wittHomogOp k f)` and the scalar functional equation `wittAntiRBFunctionalEq k f` (`isAntiRotaBaxterOp_wittHomogOp_iff`).
  - Degree-$0$ classification (`witt_zero_neg_mem_iff`, `witt_prop1`, `witt_homogOp_degree_zero_iff`).
  - Nonzero-degree structural lemmas on the zero and active loci $\mathcal{I}, \mathcal{J}, \mathcal{J}_m, \mathcal{I}_m$ (`witt_prop2`, `witt_lemma2_5`, `witt_prop2_6`, `witt_cor2_7`, `witt_prop2_8`, `witt_cor2_9`, `witt_prop2_10`, `witt_cor2_11`, `witt_prop3`, `witt_prop4`).
  - Complete repaired classification of homogeneous anti-Rota-Baxter operators of every degree $k \in \mathbb{Z}$ on `wittSubalgebra` (`wittAntiRBFunctionalEq_classification`, `isHomogeneousWittOp_and_antiRB_iff`), plus disproof witnesses for the empty periodic branch in Proposition 2.14 / Theorem 2.15 (`witt_prop4_hypotheses_false`, `witt_thm2_14_III_counterexample`, `witt_thm2_14_III_alt_counterexample`).
- `Papers/arxiv-2411.14731/Virasoro.lean` (Section 2.2):
  - Degree-$0$ classification (`virOpDegZero`, `virasoro_thm3_3`).
  - Nonzero-degree scalar functional equations (`virAntiRBFunctionalEq`, `isAntiRotaBaxterOp_virHomogOp_iff`).
  - Amended Theorem 2.18 and unified degree-$k$ classification (`virasoro_thm3_6_repaired`, `isHomogeneousVirasoroOp_and_antiRB_iff`), together with witnesses for the sign in Type IV and the $\mathcal{J} = \{0\}$ family (`virasoro_thm3_6_IV_counterexample`, `virasoro_thm3_6_omitted_zero_family`).
- `Papers/arxiv-2411.14731/Sl2.lean` (Section 3):
  - Equivalence between `IsAntiRotaBaxterOp (endOfRowMatrix M)` and the nine-equation system `Sl2MatrixEquations M` (`isAntiRotaBaxterOp_endOfRowMatrix_iff`).
  - Soundness and completeness of the ten matrix families `sl2Mat1`–`sl2Mat10` (`sl2_antiRB_classification`).
  - Proof that every anti-Rota-Baxter operator on $\mathfrak{sl}_2(\mathbb{C})$ (all ten families) is strong (`isStrongAntiRotaBaxterOp_iff_isAntiRotaBaxterOp_sl2`, `sl2_all_ten_families_strong`, `sl2_strong_counterexamples`).
  - Determinant formulas and repaired invertibility characterization (`sl2_rem3_2_repaired`, `sl2_rem3_2_counterexamples`).
  - Characterization of anti-derivations on $\mathfrak{sl}_2(\mathbb{C})$ and their inverses (`isAntiRotaBaxterOp_symm_of_isDeltaDerivation_neg_one`, `isDeltaDerivation_neg_one_iff_matrix`, `sl2AntiDerivMatrix_det`, `rowMatrixOfEnd_symm_antiDeriv`, `sl2AntiDerivInv_eq_sl2Mat9`, `sl2_rem3_3_zero_aPrime_witness`).
