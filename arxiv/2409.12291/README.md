# The Operator of Relative Complementation (`arXiv:2409.12291`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Ivan Chajda and Helmut Länger, *"The operator of relative complementation"* (`arXiv:2409.12291`, `main.tex`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Formalization notes on statement discrepancies observed while formalizing Ivan Chajda and Helmut Länger, *"The operator of relative complementation"* (`arXiv:2409.12291`, `main.tex`).

1. **Corollary 3.2 (`main.tex` line 258)**:
   The text states that $(c^{ab}, \le)$ is an antichain in a modular interval $[a, b]$ "According to Proposition 3.1 (iii)". Proposition 3.1 (iii) states that $(c^{ab}, \le)$ is order-convex, whereas the antichain characterization is Proposition 3.1 (ii) (absence of an $\mathbf{N}_5$ sublattice containing $a$ and $b$). The formalization proves the antichain property directly from modularity in `isAntichain_relComplElem_of_isModularLattice` (`OperatorProperties.lean`).

2. **Example 4.5 (`main.tex` line 535)**:
   The 11-element lattice $\mathbf{L}_2$ depicted in Fig. 5 is introduced as "the non-modular relatively complemented lattice $\mathbf{L}_2 = (L, \vee, \wedge)$". While $\mathbf{L}_2$ is complemented (`ex5Lattice_complemented`) and its modular upper interval $[e, 1]$ is relatively complemented (`ex5Lattice_Icc_e_one_isRelativelyComplemented`), $\mathbf{L}_2$ itself is not relatively complemented: the interval $[0, i] = \{0, e, i\}$ is a three-element chain in which $e$ has no relative complement (`ex5Lattice_not_isRelativelyComplemented` in `Counterexamples.lean`).

3. **Remark 4.6 order condition (`main.tex` line 606)**:
   The introductory sentence of Remark 4.6 states the hypothesis $a < b < c$, whereas Figs. 6–7, lines 645 and 684 ("relative complement of $c$ in $[a, b]$"), and line 686 ($x < z < y$) all use $a < c < b$. Both `remark46_fig6_sufficient` and `remark46_fig7_sufficient` (`Counterexamples.lean`) formalize the intended order $a < c < b$.

4. **Remark 4.6 claim on Example 2.4 (`main.tex` line 686)**:
   The closing paragraph of Remark 4.6 asserts that for $x < z < y$ in the 10-element lattice $\mathbf{L} = \mathbf{N}_5 \times \mathbf{2}$ of Example 2.4 (Fig. 1), any two distinct complements of $z$ induce two distinct elements of $\overline{z}_{xy}$ and $\widehat{z}_{xy}$, and that $\mathbf{L}$ contains no sublattice of the form depicted in Fig. 6 or Fig. 7. While $\mathbf{L}$ indeed contains no sublattice isomorphic to Fig. 6 or Fig. 7 (`ex1Lattice_no_fig6Sublattice`, `ex1Lattice_no_fig7Sublattice`), distinct complements of $z$ can induce the same relative complement: for $x = b < z = g < y = 1$, $g^+ = \{a, c\}$ with $a \ne c$, yet $(a \vee b) \wedge 1 = d = (c \vee b) \wedge 1$ and $(a \wedge 1) \vee b = d = (c \wedge 1) \vee b$ (`ex1Lattice_distinct_compl_same_induced_b1`, matching Example 2.4 line 198), and similarly for $x = 0 < z = b < y = g$, both $f, h \in b^+$ induce $e$ (`ex1Lattice_distinct_compl_same_induced_0g`).

## Source & Attribution

- **Title**: *The operator of relative complementation*
- **Author(s)**: Ivan Chajda, Helmut Länger
- **Copyright**: Copyright © 2024 Ivan Chajda, Helmut Länger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.12291 (`arXiv:2409.12291v1`); arXiv math.RA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, propositions, lemmas, theorems, corollaries, concrete lattice examples (Figs. 1–7), and remarks of `arXiv:2409.12291` inside `namespace Papers.arxiv_2409_12291` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 1 (Introduction)**: Global complementation sets $x^+$, $A^+$, relative complementation sets $x^{ab}$, $A^{ab}$ on closed intervals $[a, b]$ of arbitrary lattices, and relative complementation of lattices (`IsRelativelyComplemented`).
- **Section 2 (Complemented lattices)**: Upper and lower induced sets $\overline{x}_{ab} = (x^+ \vee \{a\}) \wedge \{b\}$ and $\widehat{x}_{ab} = (x^+ \wedge \{b\}) \vee \{a\}$, equality and inclusion $\overline{x}_{ab} = \widehat{x}_{ab} \subseteq x^{ab}$ in modular complemented lattices (Lemma 2.1), the general characterization $(u \vee x) \wedge y \in z^{xy}$ when $(u \vee x) \wedge y = (u \wedge y) \vee x$ (Proposition 2.2 and Remark 2.3), and the 10-element non-modular complemented lattice $\mathbf{N}_5 \times \mathbf{2}$ (Example 2.4, Fig. 1).
- **Section 3 (Properties of the operator $^{ab}$)**: The antitone Galois connection $(^{ab}, {}^{ab})$ on $[a, b]$, the complete lattice and complete ortholattice structure on $\mathrm{Cl}([a, b])$ for $a < b$, Dedekind's $\mathbf{N}_5$ antichain characterization and order-convexity of $c^{ab}$ (Proposition 3.1), modular interval antichain corollaries (Corollary 3.2), existence of fixed points of $x \mapsto (x^{ab})^{ab}$ on finite intervals (Proposition 3.3), and order-theoretic implications between $x^{ab}$, $\le_1$, and $=_1$ (Theorem 3.4).
- **Section 4 (Modular relatively complemented lattices)**: Equality $\overline{c}_{ab} = \widehat{c}_{ab} = c^{ab}$ in modular complemented lattices, characterization of involutivity $(x^{ab})^{ab} = \{x\}$ on modular intervals (Theorem 4.1), verification on the subspace lattice of $\mathbb{F}_2^3$ (Example 4.2, Fig. 2), closure of the involutive and induced-complement property under Boolean algebras, height-two modular lattices $\mathbf{M}_n$ ($n \ge 3$), and arbitrary direct products (Theorem 4.3, Fig. 3), $\mathbf{L}_1 = \mathbf{2} \times \mathbf{M}_3$ (Example 4.4, Fig. 4), the 11-element non-modular counterexample $\mathbf{L}_2$ (Example 4.5, Fig. 5), and sufficient sublattice conditions for distinct complements to induce the same relative complement (Remark 4.6, Figs. 6–7).

Four minor statement discrepancies in `arXiv:2409.12291` are documented with formal counterexamples and repairs in `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2409_12291.lean`](Papers/arxiv_2409_12291/): Top-level module re-exporting the formalization.
- [`Defs.lean`](Papers/arxiv_2409_12291/Defs.lean): Core definitions (`complElem`, `complSet`, `relComplElem`, `relComplSet`, `IsRelativelyComplemented`, `upperInduced`, `lowerInduced`, `ClosedIntervalSet`, `setLeOne`, `setEqOne`) and membership/order API.
- [`Complemented.lean`](Papers/arxiv_2409_12291/Complemented.lean): Section 2 Lemma 2.1, Proposition 2.2, Remark 2.3, and Example 2.4 (Fig. 1).
- [`OperatorProperties.lean`](Papers/arxiv_2409_12291/OperatorProperties.lean): Section 3 Galois connection, complete ortholattice $\mathrm{Cl}([a, b])$, Proposition 3.1, Corollary 3.2, Proposition 3.3, and Theorem 3.4.
- [`ModularRelCompl.lean`](Papers/arxiv_2409_12291/ModularRelCompl.lean): Section 4 Theorem 4.1, Example 4.2 (Fig. 2), Theorem 4.3 (Fig. 3), and Example 4.4 (Fig. 4).
- [`Counterexamples.lean`](Papers/arxiv_2409_12291/Counterexamples.lean): Section 4 Example 4.5 (Fig. 5) and Remark 4.6 (Figs. 6–7 and `Ex1Lattice` verification).
