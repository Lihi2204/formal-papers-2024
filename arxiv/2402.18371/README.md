# Intersecting the Twin Dragon with Rational Lines (`arXiv:2402.18371v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Intersecting the Twin dragon with rational lines* (arXiv metadata title: *Intersection the twin dragon with rational lines*)
- **Author(s)**: Shigeki Akiyama, Paul Großkopf, Benoît Loridant, Wolfgang Steiner
- **Copyright**: Copyright © 2024 Shigeki Akiyama, Paul Großkopf, Benoît Loridant, Wolfgang Steiner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.18371 (`arXiv:2402.18371v1`); arXiv math.MG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, remarks, and theorems in Sections 1–3 of `arXiv:2402.18371v1` (`twindragon.tex`, lines 1–461). Every declaration in `Papers/arxiv_2402_18371/` is placed inside `namespace Papers.arxiv_2402_18371` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Module Structure

- [`Papers/arxiv_2402_18371.lean`](Papers/arxiv_2402_18371/): umbrella module re-exporting all six formalization modules.
- [`Papers/arxiv_2402_18371/Basic.lean`](Papers/arxiv_2402_18371/Basic.lean): canonical number system $(\alpha, \{0, 1\})$ for $\alpha = -1 + i$, Gaussian integers $\mathbb{Z}[i] = \mathbb{Z}[\alpha]$, the Knuth Twin Dragon $\mathcal{K}$, base-$(-4)$ digit set $\mathcal{D}$, Lemma 2.1, planar lines $\Delta_{p,q,r}$, self-similarity $\alpha \mathcal{K} = \mathcal{K} \cup (\mathcal{K} + 1)$, exact horizontal extrema $[-13/15, 7/15]$, boundary dimension constants $\lambda$ and $\mathfrak{s} = \log \lambda / \log \sqrt{2}$, and minimal polynomial / non-integrality of $\lambda^4 / 4$.
- [`Papers/arxiv_2402_18371/Boundary.lean`](Papers/arxiv_2402_18371/Boundary.lean): base-$\alpha$ coding, Gaussian integer plane tiling by $\mathcal{K}$, classification of the six neighbor offsets, Figure 1 boundary Büchi automata $\mathcal{G}'$ (base $\alpha$) and $\mathcal{G}$ (base $-4$), co-determinism, Perron–Frobenius irreducibility and eigenvalues $\lambda$ and $\lambda^4$, and exact topological boundary $\partial \mathcal{K}$.
- [`Papers/arxiv_2402_18371/RationalLines.lean`](Papers/arxiv_2402_18371/RationalLines.lean): Hausdorff dimensions $\dim_H(\mathcal{K}) = 2$ and $\dim_H(\partial \mathcal{K}) = \mathfrak{s}$, Lemma 2.3, Theorem 2.4, Remark 2.6, and Theorem 2.5 (`\label{t:Hd}`, showing $\dim_H(\partial \mathcal{K} \cap \Delta_{p,q,r}) \neq \mathfrak{s} - 1$ for all $p, q, r \in \mathbb{Z}$).
- [`Papers/arxiv_2402_18371/VerticalLines.lean`](Papers/arxiv_2402_18371/VerticalLines.lean): Theorem 3.1 characterizing $\partial \mathcal{K} \cap \Delta_{1,0,r}$ and $\mathcal{K} \cap \Delta_{1,0,r}$ for $r = \sum_{k=1}^\infty 2 a_k (-4)^{-k}$ with $a_1 a_2 \cdots \in \{0,1\}^\omega$ not ending in $(01)^\omega$.
- [`Papers/arxiv_2402_18371/AxisDiagonalLines.lean`](Papers/arxiv_2402_18371/AxisDiagonalLines.lean): Theorem 3.2 establishing the four similarity identities for $-8/15 < r < 2/15$ and the closed segment and boundary characterizations for $\Delta_{0,1,r/2}$, $\Delta_{1,1,-r}$, and $\Delta_{1,-1,r/2}$.
- [`Papers/arxiv_2402_18371/AxisSpecificLines.lean`](Papers/arxiv_2402_18371/AxisSpecificLines.lean): specific vertical line $\Delta_{1,0,-1/4}$, Theorem 3.3 and the 2-state boundary automaton of Figure `\label{f:5}` for $\Delta_{1,0,-1/5}$, and Theorem 3.4 ($\dim_H(\mathcal{K} \cap \Delta_{1,0,-1/5}) = 1$ and $\dim_H(\partial \mathcal{K} \cap \Delta_{1,0,-1/5}) = \log 3 / \log 4 > \mathfrak{s} - 1$).

## Shared Library Modules

- [`PaperLib/Computability/Automata/BuchiAutomaton.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Computability/Automata/BuchiAutomaton.lean): nondeterministic Büchi automata (`NBA`) extensions—disjoint-sum unions, synchronous products, block automata, co-determinism, adjacency matrix powers, and communicating-class tails.
- [`PaperLib/Dynamics/IteratedFunctionSystem/HomogeneousGraphDirected/Basic.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Dynamics/IteratedFunctionSystem/HomogeneousGraphDirected/Basic.lean), [`MauldinWilliams.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Dynamics/IteratedFunctionSystem/HomogeneousGraphDirected/MauldinWilliams.lean), and [`Witnesses.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Dynamics/IteratedFunctionSystem/HomogeneousGraphDirected/Witnesses.lean): homogeneous contracting similarity systems (`Dynamics.IsContractingSimilarity`, `Dynamics.wordMap`, `Dynamics.homCodingMap`), bounded walk-hit multiplicity criteria over $\mathbb{Z}[i]$ and $\mathbb{Z}$, and the Mauldin–Williams dimension formula.

## Formalization Notes

All numbered theorem and lemma statements in `twindragon.tex` (`arXiv:2402.18371v1`, Sections 1–3) hold verbatim and are formalized without modification. The three items below record minor typographical slips in surrounding prose and proof displays encountered during formalization, each accompanied by a compiling witness on the canonical carriers:

1. **Quadratic sign for $\alpha = -1 + i$ (`twindragon.tex:79`)**:
   - **Source text**: Section 2 (`twindragon.tex:79`) writes that "$\alpha = -1 + i$ is the root of the polynomial $x^2 - 2x - 2$".
   - **Formalization note**: For $\alpha = -1 + i$, $\alpha^2 = -2i$, so $\alpha^2 + 2\alpha + 2 = 0$, whereas $\alpha^2 - 2\alpha - 2 = -4i \neq 0$. [`Papers/arxiv_2402_18371/Basic.lean`](Papers/arxiv_2402_18371/Basic.lean) proves both `twinDragonBase_quad_eq` ($X^2 + 2X + 2$) and the non-vanishing witness `twinDragonBase_sub_quad_ne_zero`.

2. **Sign in proof display for $\alpha \Delta_{1,1,-r}$ (`twindragon.tex:331`)**:
   - **Source text**: The proof of Theorem 3.2 (`twindragon.tex:331`) writes $\alpha \, \Delta_{1,1,-r} = \Delta_{1,0,-r}$, whereas the theorem statement (`twindragon.tex:308`) and subsequent display (`twindragon.tex:347`) use $\Delta_{1,0,r}$.
   - **Formalization note**: Multiplying $z = x + iy \in \Delta_{1,1,-r}$ ($x + y = -r$) by $\alpha = -1 + i$ gives $\alpha z = (-x - y) + (x - y)i = r + (x - y)i \in \Delta_{1,0,r}$, which is distinct from $\Delta_{1,0,-r}$ whenever $r \neq 0$ (in particular for $r = -1/2 = \mathrm{vertLineParam}(10^\omega)$). [`Papers/arxiv_2402_18371/AxisDiagonalLines.lean`](Papers/arxiv_2402_18371/AxisDiagonalLines.lean) proves both `twinDragonBase_smul_antiDiag_line` ($\alpha \Delta_{1,1,-r} = \Delta_{1,0,r}$) and `twinDragonBase_smul_antiDiag_line_ne` ($\alpha \Delta_{1,1,-r} \neq \Delta_{1,0,-r}$ for $r \neq 0$) alongside `smul_twinDragon_inter_planarLine_antiDiag`.

3. **Tail digit set for $\mathcal{K} \cap \Delta_{1,0,-1/4+1/16}$ (`twindragon.tex:403`)**:
   - **Source text**: Before Theorem 3.3, `twindragon.tex:403` remarks that points in $\mathcal{K} \cap \Delta_{1,0,-1/4+1/16}$ have imaginary part with a base-$(-4)$ expansion starting with two digits in $\{-2, 0, 1, 3\}$ and ending with digits in $\{-1, 0, 1, 2\}$.
   - **Formalization note**: The four digits in $\mathcal{D}$ (`twindragon.tex:99`) with real part $0$ are $\{-2i, -i, 0, i\}$, whose imaginary parts form $\{-2, -1, 0, 1\}$. [`Papers/arxiv_2402_18371/AxisSpecificLines.lean`](Papers/arxiv_2402_18371/AxisSpecificLines.lean) proves the exact characterization `twinDragon_inter_planarLine_neg_three_sixteenths` (with first two digits in $\{-2, 0, 1, 3\}$ and tail digits in $\{-2, -1, 0, 1\}$) together with the counterexample `exists_mem_twinDragon_inter_neg_three_sixteenths_not_tail_Icc` ($b_1 = 1 - 2i$, $b_2 = 1 + 3i$, $b_3 = -2i$, $b_k = 0$ for $k \ge 4$, giving $z = -\frac{3}{16} + \frac{23}{32}i \in \mathcal{K} \cap \Delta_{1,0,-1/4+1/16}$ whose imaginary part $\frac{23}{32} = \frac{138}{192}$ exceeds the upper bound $\frac{137}{192}$ (exact supremum $\frac{57}{80}$) over $d_1, d_2 \in \{-2, 0, 1, 3\}$ and $d_k \in \{-1, 0, 1, 2\}$).
