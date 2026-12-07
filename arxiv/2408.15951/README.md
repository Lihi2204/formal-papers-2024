# Formalization of `arXiv:2408.15951v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *"General position problems in strong and lexicographic products of graphs"* by Pakanun Dokyeesun, Sandi Klavžar, Dorota Kuziak, and Jing Tian (`main.tex`, compiled up to `\end{document}` at line 708).

## Source & Attribution

- **Title**: *General position problems in strong and lexicographic products of graphs*
- **Author(s)**: Pakanun Dokyeesun, Sandi Klavžar, Dorota Kuziak, Jing Tian
- **Copyright**: Copyright © 2024 Pakanun Dokyeesun, Sandi Klavžar, Dorota Kuziak, Jing Tian (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.15951v1 (`arXiv:2408.15951v1`, submitted 2024-08-28); DOI: https://doi.org/10.1007/s40314-025-03547-7; Computational and Applied Mathematics (2026) 45:97
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the accompanying [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled definitions, intermediate lemmas, propositions, theorems, corollaries, and sharpness constructions in Sections 1–5 of `main.tex` are formalized in `namespace Papers.arxiv_2408_15951` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers, with zero `sorry`s and solely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Two statement discrepancies in the source manuscript are documented with formal counterexamples and verified repairs in [Formalization Notes](#formalization-notes):
1. **Proposition 3.2 (`main.tex:176-179`)**: the printed statement writes $\omega(G_{\mathrm{tt}}^-)$ (`cliqueNum`) instead of $\alpha(G_{\mathrm{tt}}^-)$ (`indepNum`); disproved on $K_{1,3}$ (`prop_outer_diam_2_literal_false`) and proved in its repaired form (`prop_outer_diam_2_repaired`, `prop_outer_diam_2_no_trueTwin`).
2. **Section 4.2 $C_{2k+1}^+$ remark after Theorem 4.6 (`main.tex:350-364`)**: while $\mathrm{gp}_{\mathrm{d}}(C_5^+) = 3$ holds, $\mathrm{gp}_{\mathrm{d}}(C_n^+) = 1 \neq 3$ for all $n \ge 6$ (`dualGeneralPositionNumber_cyclePlusPendant_of_six_le`, concrete $C_7^+$ witness `dualGeneralPositionNumber_cyclePlusPendant_seven`). Pairwise incomparability of all three upper bounds of Theorem 4.6 is proved in full via `(C_5^+, C_5^+)`, `(P_3, C_7^+)`, and `(C_7^+, P_3)` (`strongDualBounds_pairwise_incomparable`).

The uncompiled `\iffalse ... \fi` block (`main.tex:209-213`) on Hamming graphs is excluded as inactive LaTeX source.

## Module Structure

All eight modules live in [`Papers/arxiv_2408_15951/`](Papers/arxiv_2408_15951/):

- [`Defs.lean`](Papers/arxiv_2408_15951/Defs.lean): Shared constructions (`trueTwinReduced`, `twoCompl`, `deleteIsolated`, `strongResolvingBoundary`, `strongResolvingBoundaryNum`, `strongResolvingNonIsoGraph`, `tfBoundary`, `strongResolvingTFGraph`), `cliqueNum_lexProd`, and `cliqueNum_disjointUnion_*`.
- [`OuterGeneralPosition.lean`](Papers/arxiv_2408_15951/OuterGeneralPosition.lean): Theorem 2.1 characterizations (`thm_all_*`) and Equation (1), Lemma 3.1 isometric inheritance, Proposition 3.2 diameter-2 reduction (counterexample + repair), Proposition 3.3 `(k - 1)`-independence bound, and sharpness families `SimpleGraph.uniformSubdividedStar` ($K_{1,s}^r$) and `cliqueAttachedPaths` ($K_n^t$).
- [`StrongOuter.lean`](Papers/arxiv_2408_15951/StrongOuter.lean): Strong product simplicial vertices and $\mathrm{gp}_{\mathrm{t}}$ (Lemma 4.1, Corollary 4.2), MMD characterization (Lemma 4.3), Theorem 4.4 (`thm_strong_bounds`, block-graph equality, $C_5 \boxtimes C_5 = 5$), and Proposition 4.5 (`prop_strong_trees`).
- [`CyclePlusPendant.lean`](Papers/arxiv_2408_15951/CyclePlusPendant.lean): $C_n^+$ construction, simplicial number, $\mathrm{gp}_{\mathrm{d}}(C_5^+) = 3$, and exact evaluation $\mathrm{gp}_{\mathrm{d}}(C_n^+) = 1$ for $n \ge 6$.
- [`StrongDual.lean`](Papers/arxiv_2408_15951/StrongDual.lean): Theorem 4.6 (`thm_strong_dual_bounds`), pairwise incomparability of all three upper bounds (`strongDualBounds_pairwise_incomparable`), and Theorem 4.7 (`thm_strong_dual_complete`, block-graph sharpness).
- [`LexStrongResolving.lean`](Papers/arxiv_2408_15951/LexStrongResolving.lean): `twoCompl` / join identities (Proposition 5.3) and all four `strongResolvingNonIsoGraph (G.lexProd H)` isomorphisms (Proposition 5.4).
- [`LexOuter.lean`](Papers/arxiv_2408_15951/LexOuter.lean): Lexicographic `simplicialVerts` and $\mathrm{gp}_{\mathrm{t}}$ (Lemma 5.1, Corollary 5.2), plus all exact outer general position theorems (Theorems 5.5–5.8).
- [`LexDual.lean`](Papers/arxiv_2408_15951/LexDual.lean): Proper convex sets of lexicographic products are cliques (Anand–Changat–Klavžar–Peterin 2012), and Theorem 5.9 (`dualGeneralPositionNumber_lexProd_eq_zero`, `dualGeneralPositionNumber_lexProd_top`).

## Formalization Notes

Source paper: Pakanun Dokyeesun, Sandi Klavžar, Dorota Kuziak, and Jing Tian, *"General position problems in strong and lexicographic products of graphs"*, `arXiv:2408.15951v1`, DOI `10.1007/s40314-025-03547-7` (`main.tex`).

### 1. Proposition 3.2 (`main.tex:176-179`): $\omega(G_{\mathrm{tt}}^-)$ vs. $\alpha(G_{\mathrm{tt}}^-)$

- **Statement discrepancy**: Proposition 3.2 (`main.tex:178`) asserts that if $\mathrm{diam}(G) = 2$, then $\mathrm{gp}_{\mathrm{o}}(G) = \omega(G_{\mathrm{tt}}^-)$, whereas the accompanying proof (`main.tex:183`) correctly derives $\omega(G_{\mathrm{SR}}) = \omega(\overline{G_{\mathrm{tt}}^-}) = \alpha(G_{\mathrm{tt}}^-)$.
- **Counterexample (`Papers.arxiv_2408_15951.prop_outer_diam_2_literal_false`, in `OuterGeneralPosition.lean`)**: For the claw graph $G = K_{1,3}$ (`starGraph (0 : Fin 4)`), $G$ is finite, connected, has $\mathrm{diam}(G) = 2$, and has no true twins ($G_{\mathrm{tt}}^- = G$), yet $\mathrm{gp}_{\mathrm{o}}(K_{1,3}) = 3 \neq 2 = \omega((K_{1,3})_{\mathrm{tt}}^-)$.
- **Repair (`prop_outer_diam_2_repaired`, `prop_outer_diam_2_no_trueTwin`)**: Replacing `cliqueNum` with `indepNum` gives $\mathrm{gp}_{\mathrm{o}}(G) = \alpha(G_{\mathrm{tt}}^-)$ for every finite connected graph of diameter $2$, matching the twin-free corollary $\mathrm{gp}_{\mathrm{o}}(G) = \alpha(G)$ (`main.tex:178-179`) and all downstream applications (Proposition 4.5, $C_5 \boxtimes C_5$).

### 2. Section 4.2 $C_{2k+1}^+$ Remark After Theorem 4.6 (`main.tex:350-364`): $\mathrm{gp}_{\mathrm{d}}(C_{2k+1}^+) = 3$ vs. $1$ for $k \ge 3$

- **Statement discrepancy**: To illustrate pairwise incomparability of the three upper bounds in Theorem 4.6, Section 4.2 (`main.tex:356`) asserts $\mathrm{gp}_{\mathrm{d}}(C_{2k+1}^+) = 3$ for all $k \ge 2$, where $C_n^+$ is obtained from $C_n$ by attaching a pendant vertex to one cycle vertex.
- **Boundary verification and counterexample (`CyclePlusPendant.lean`)**:
  - For $k = 2$ ($C_5^+$), the value $\mathrm{gp}_{\mathrm{d}}(C_5^+) = 3$ holds (`Papers.arxiv_2408_15951.dualGeneralPositionNumber_cyclePlusPendant_five`, achieved by the pendant and the two antipodal cycle vertices).
  - For every $n \ge 6$ — in particular every odd $C_{2k+1}^+$ with $k \ge 3$ — any nonempty intersection of a dual general position set with the isometric cycle $C_n$ creates a shortest $3$-path along $C_n$ whose midpoint lies in the set and whose endpoints lie in its complement, contradicting convexity of the complement. Hence $\mathrm{gp}_{\mathrm{d}}(C_n^+) = 1 \neq 3$ (`Papers.arxiv_2408_15951.dualGeneralPositionNumber_cyclePlusPendant_of_six_le`, `dualGeneralPositionNumber_cyclePlusPendant_odd_of_three_le`, and the concrete $C_7^+$ witness `dualGeneralPositionNumber_cyclePlusPendant_seven`).
- **Repaired pairwise-incomparability witnesses (`StrongDual.lean`)**: Pairwise incomparability of the three upper bounds $b_1(G, H) = s(G)n(H) + s(H)n(G) - s(G)s(H)$, $b_2(G, H) = n(G)\mathrm{gp}_{\mathrm{d}}(H)$, and $b_3(G, H) = n(H)\mathrm{gp}_{\mathrm{d}}(G)$ holds unconditionally and is proved in `Papers.arxiv_2408_15951.strongDualBounds_pairwise_incomparable` using $(C_5^+, C_5^+)$ ($b_1 = 11 < 18 = b_2 = b_3$), $(P_3, C_7^+)$ ($b_2 = 3 < b_3 = 16 < b_1 = 17$), and $(C_7^+, P_3)$ ($b_3 = 3 < b_2 = 16 < b_1 = 17$).

### 3. Formalization Notes on Proofs and Uncompiled TeX

- **Theorem 5.9(i) proof (`main.tex:554`)**: The informal proof deduces from non-simpliciality of $h$ the existence of a vertex $h'$ with $d_H(h, h') = 2$, which need not hold when $h$ is a universal vertex with non-adjacent neighbors (e.g., the hub of the wheel $W_4$). The theorem statement $\mathrm{gp}_{\mathrm{d}}(G \circ H) = 0$ remains true as stated and is proved in `LexDual.lean` via the cited Theorem 2.1 of Anand–Changat–Klavžar–Peterin (2012) (`isClique_of_isConvexSet_ne_univ_lexProd`), which only requires $H$ to be non-complete ($S(H) = \emptyset \implies H \neq K_n$).
- **Commented TeX (`main.tex:209-213`)**: The `\iffalse ... \fi` block regarding Hamming graphs is excluded by TeX compilation and omitted from formalization.
