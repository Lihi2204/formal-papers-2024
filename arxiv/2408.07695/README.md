# `arxiv-2408.07695`: Generalized Quandle Polynomials and Their Applications to Stuquandles, Stuck Links, and RNA Folding

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ekaterina Bondarenko, Jose Ceniceros, Mohamed Elhamdadi, and Brooke Jones,
*Generalized Quandle Polynomials and Their Applications to Stuquandles, Stuck Links, and RNA
Folding* (`arXiv:2408.07695`).

## Scope

Every compiled definition, proposition, lemma, and example in `main.tex`
(Sections 2–7) is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with no external megatheorems. Two minor discrepancies in Example 7.2 (swapped
coordinates in non-constant coloring tuples and a missing square on $s_2$ in the monomial of
$2 \in \mathbb{Z}_3$) are formally disproved and repaired, with the separation conclusion
$\phi_{Sstqp}(K_1, X) \neq \phi_{Sstqp}(K_2, X)$ proved for the repaired invariants; see
[Formalization Notes](#formalization-notes).

## Canonical Carriers & Conventions

- **Quandles and subquandles**: Built directly on `Quandle` (`Mathlib.Algebra.Quandle`),
  `ShelfHom` / `ShelfEquiv` (`PaperLib.Algebra.Quandle.Basic`), `Subquandle`
  (`PaperLib.Algebra.Quandle.Subrack`), and `Quandle.Alexander`
  (`PaperLib.Algebra.Quandle.Constructions`). The paper's right-action quandle operation
  $x \ast y$ (and inverse $x \overline{\ast} y$) corresponds to Mathlib's left-action notation
  `y ◃ x` (and `y ◃⁻¹ x`).
- **Polynomials and formal exponentials**: `MvPolynomial (Fin 2) ℤ` for $qp_Q(s,t)$ and
  $qp_{S \subset Q}(s,t)$; `MvPolynomial (Fin 5 × Bool) ℤ` for $stqp(X)$ and $Sstqp(S \subset X)$;
  `Multiset` and `AddMonoidAlgebra ℤ (MvPolynomial _ ℤ)` for $\Phi_{qp}, \phi_{qp}, \Phi_{Sstqp},
  \phi_{Sstqp}$ (`u^{P}` represented as `AddMonoidAlgebra.single P 1`).
- **Alexander ring**: $\Lambda = \mathbb{Z}[t^{\pm 1}, v]$ modeled as
  `Polynomial (LaurentPolynomial ℤ)`.

## Module Map

- [`Papers/arxiv_2408_07695.lean`](Papers/arxiv_2408_07695/): Public umbrella module importing all
  six modules below.
- [`Stuquandle.lean`](Papers/arxiv_2408_07695/Stuquandle.lean): Section 4 algebraic structures — oriented singquandles
  (`Singquandle`, Def. 4.2), oriented stuquandles (`Stuquandle`, Def. 4.3), substuquandles
  (`Substuquandle`, Def. 4.4), homomorphisms and isomorphisms (`StuquandleHom`, `StuquandleEquiv`,
  Def. 4.5), image substuquandles (`StuquandleHom.range`, Lemma 4.6), generalized affine oriented
  stuquandles (`AffineStuquandle`, `ZModAffineStuquandle`, Example 4.7), and Alexander oriented
  stuquandles (`AlexanderStuquandle`, Example 4.8).
- [`Polynomial.lean`](Papers/arxiv_2408_07695/Polynomial.lean): Sections 5–6 — quandle and subquandle polynomials and
  invariants (`quandlePoly`, `subquandlePoly`, `subquandlePolyMultiset`, `subquandlePolyForm`,
  Defs. 5.1–5.3), the 10-variable stuquandle polynomial (`stuquandlePoly`, Def. 6.1), isomorphism
  invariance (`stuquandlePoly_eq_of_equiv`, Prop. 6.2), the substuquandle polynomial
  (`substuquandlePoly`, Def. 6.3), the $\mathbb{Z}_4$ distinguishing calculations (`example64X1`,
  `example64X2`, `example64_not_isomorphic`, `example65Sub`, Examples 6.4–6.5), and the
  substuquandle polynomial invariants (`substuquandlePolyMultiset`, `substuquandlePolyForm`,
  Def. 6.6) with isomorphism invariance and counting-invariant enhancement theorems.
- [`StuckDiagram.lean`](Papers/arxiv_2408_07695/StuckDiagram.lean): Sections 2 and 4 — oriented stuck link diagrams
  (`StuckCrossing`, `StuckLinkDiagram`), coloring rules (Figure 9), stuquandle word algebra
  (`StuquandleWord`), free stuquandles (`FreeStuquandle`), and fundamental stuquandles
  (`FundamentalStuquandle`, Def. 4.9) with the universal bijection
  `FundamentalStuquandle.homEquivColoring` and image-closure theorem
  `FundamentalStuquandle.range_eq_closure`.
- [`StuckReidemeister.lean`](Papers/arxiv_2408_07695/StuckReidemeister.lean): Sections 2, 3, 4, and 6 — the ten generating
  oriented stuck Reidemeister moves (`StuckReidemeisterStep`, `StuckLinkEquiv`, Figure 3),
  invariance of `FundamentalStuquandle`, `countingInvariant`, `substuquandlePolyMultiset`, and
  `substuquandlePolyForm`, oriented RNA arc diagrams with self-closure and transformation $T$
  (`RNAArcDiagram`, `RNAArcDiagram.toStuckLinkDiagram`, Example 3.1), and the stuck trefoil
  presentation (`stuckTrefoilDiagram`, `stuckTrefoil_fundamental_relations`, Example 4.10).
- [`ExamplesStuckLinks.lean`](Papers/arxiv_2408_07695/ExamplesStuckLinks.lean): Section 7 stuck link applications —
  Example 7.1 separating $0_1^{k+}$ and $2_1^{k-}$ over $\mathbb{Z}_4$
  (`not_stuckLinkEquiv_stuckInfinity_stuckTrefoil`) and Example 7.2 separating $K_1$ and $K_2$
  over $\mathbb{Z}_3$ (`not_stuckLinkEquiv_example72K1_K2`) along with formal disproofs and
  repairs for the Example 7.2 discrepancies in `## Formalization Notes`.
- [`ExamplesRNAFolding.lean`](Papers/arxiv_2408_07695/ExamplesRNAFolding.lean): Section 7 RNA folding application —
  Example 7.3 separating two RNA folding arc diagrams over $\mathbb{Z}_4$ whose stuck links both
  have counting invariant $4$ (`example73_not_equiv_arcDiagrams`).

## Formalization Notes

Mathematical discrepancies identified in the compiled LaTeX source (`main.tex`, `arXiv:2408.07695`) of Ekaterina Bondarenko, Jose Ceniceros, Mohamed Elhamdadi, and Brooke Jones, *Generalized Quandle Polynomials and Their Applications to Stuquandles, Stuck Links, and RNA Folding*. All disproofs and amended theorems are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Example 7.2: Non-constant coloring tuples of $K_1$ and $K_2$ (`main.tex:997-1000`, Tables 3–4 at `main.tex:1055-1056,1067-1068`)

- **Compiled claim**: With the three-element stuquandle $X = \mathbb{Z}_3$ ($x \ast y = x$, $R_1(x, y) = 2y^2$, $R_2(x, y) = 2x^2$, $R_3(x, y) = 2x + 2x^2$, $R_4(x, y) = 2y + 2y^2$) and diagrams $K_1$ (Figure 13) and $K_2$ (Figure 14) with arcs labeled $(a, b, c, d)$, the paper lists the colorings as
  $\{(0,0,0,0), (0,1,0,1), (1,0,1,0), (1,1,1,1)\}$ for $K_1$ and
  $\{(0,0,0,0), (0,2,0,2), (2,0,2,0), (2,2,2,2)\}$ for $K_2$.
- **Note**: Following the orientations and thick-bar positions in Figures 13 and 14 together with the crossing rules in Figure 9, the crossing relations for $K_1$ are $d = R_3(a, b) = 2a + 2a^2$, $c = R_4(a, b) = 2b + 2b^2$, $b = R_3(c, d) = 2c + 2c^2$, and $a = R_4(c, d) = 2d + 2d^2$, which force $c = b$ and $d = a$ with $a, b \in \{0, 1\}$. Likewise, the crossing relations for $K_2$ are $d = R_1(b, a) = 2a^2$, $c = R_2(b, a) = 2b^2$, $b = R_1(d, c) = 2c^2$, and $a = R_2(d, c) = 2d^2$, which force $c = b$ and $d = a$ with $a, b \in \{0, 2\}$. Consequently, the non-constant coloring tuples swap the third and fourth coordinates: $(0,1,1,0)$ and $(1,0,0,1)$ for $K_1$, and $(0,2,2,0)$ and $(2,0,0,2)$ for $K_2$. The counting invariants ($4$ each) and the image substuquandles of all four colorings are unchanged.
- **Disproofs**:
  - `Papers.arxiv_2408_07695.example72K1_printed_0101_not_coloring`
  - `Papers.arxiv_2408_07695.example72K1_printed_1010_not_coloring`
  - `Papers.arxiv_2408_07695.example72K2_printed_0202_not_coloring`
  - `Papers.arxiv_2408_07695.example72K2_printed_2020_not_coloring`
- **Amended characterizations**:
  - `Papers.arxiv_2408_07695.example72K1_isColoring_example72X_iff`
  - `Papers.arxiv_2408_07695.example72K2_isColoring_example72X_iff`

### 2. Example 7.2: Exponent of $s_2$ in the monomial of $2 \in \mathbb{Z}_3$ (`main.tex:1055-1057,1067-1069,1076,1080`)

- **Compiled claim**: In Tables 3 and 4 (`main.tex:1055-1057,1067-1069`) and the display formulas for $\phi_{Sstqp}(K_1, X)$ and $\phi_{Sstqp}(K_2, X)$ (`main.tex:1076,1080`), the monomial contribution of $2 \in \mathbb{Z}_3$ is written as $s_1^3 t_1^3 s_2 t_2 s_3^3 t_3^2 t_4^2 t_5$ (with $s_2^1$).
- **Note**: As recorded in the paper's own $r^2(x)$ table (`main.tex:1017`), $r^2(2) = \lvert\{y \in \mathbb{Z}_3 : R_1(2, y) = 2\}\rvert = \lvert\{1, 2\}\rvert = 2$, so the exact monomial term of $2 \in X$ is $s_1^3 t_1^3 s_2^2 t_2 s_3^3 t_3^2 t_4^2 t_5$ (with $s_2^2$). Replacing $s_2$ by $s_2^2$ repairs both $\phi_{Sstqp}(K_1, X)$ and $\phi_{Sstqp}(K_2, X)$, and the separation conclusion $\phi_{Sstqp}(K_1, X) \neq \phi_{Sstqp}(K_2, X)$ remains valid.
- **Disproofs**:
  - `Papers.arxiv_2408_07695.stuquandlePolyTerm_example72X_two_ne_printed`
  - `Papers.arxiv_2408_07695.substuquandlePolyForm_example72K1_ne_printed`
  - `Papers.arxiv_2408_07695.substuquandlePolyForm_example72K2_ne_printed`
- **Amended theorems and downstream separation**:
  - `Papers.arxiv_2408_07695.stuquandlePolyTerm_example72X_two`
  - `Papers.arxiv_2408_07695.substuquandlePolyForm_example72K1_example72X`
  - `Papers.arxiv_2408_07695.substuquandlePolyForm_example72K2_example72X`
  - `Papers.arxiv_2408_07695.substuquandlePolyForm_example72K1_ne_K2`
  - `Papers.arxiv_2408_07695.not_stuckLinkEquiv_example72K1_K2`

## Source & Attribution

- **Title**: *Generalized Quandle Polynomials and Their Applications to Stuquandles, Stuck Links, and RNA Folding*
- **Author(s)**: Ekaterina Bondarenko, Jose Ceniceros, Mohamed Elhamdadi, Brooke Jones
- **Copyright**: Copyright © 2024 Ekaterina Bondarenko, Jose Ceniceros, Mohamed Elhamdadi, Brooke Jones (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.07695 (`arXiv:2408.07695v1`); arXiv math.GT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
